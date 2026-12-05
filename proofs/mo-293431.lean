import OMAStatements.S_mo_293431
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

open OMA.S_mo_293431
open MvPowerSeries Finsupp

private noncomputable def exponent (N : ℕ) (i : Fin (N + 1)) : Fin 2 →₀ ℕ :=
  single 0 i.val + single 1 (N + 1 - i.val)

private theorem exponent_le (N : ℕ) (i j : Fin (N + 1))
    (h : exponent N i ≤ exponent N j) : i = j := by
  have h₀ := Finsupp.le_def.mp h 0
  have h₁ := Finsupp.le_def.mp h 1
  simp [exponent] at h₀ h₁
  apply Fin.ext
  omega

private noncomputable def generator (N : ℕ) (i : Fin (N + 1)) : CoeffRing ℚ 1 :=
  monomial (exponent N i) 1

private noncomputable def exampleIdeal (N : ℕ) : Ideal (CoeffRing ℚ 1) :=
  Ideal.span (Set.range (generator N))

private theorem exampleIdeal_large (N C : ℕ)
    (h : HasAtMost (exampleIdeal N) C) : N + 1 ≤ C := by
  classical
  obtain ⟨s, hs, hcard⟩ := h
  let L : CoeffRing ℚ 1 →ₗ[ℚ] (Fin (N + 1) → ℚ) :=
    LinearMap.pi fun i => coeff (exponent N i)
  have hmul (x : CoeffRing ℚ 1) (hx : x ∈ exampleIdeal N) :
      ∀ r : CoeffRing ℚ 1, L (r * x) = constantCoeff r • L x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro r
      ext i
      change coeff (exponent N i) (r * monomial (exponent N j) 1) =
        constantCoeff r * coeff (exponent N i) (monomial (exponent N j) 1)
      by_cases hij : i = j
      · subst j
        simp [coeff_mul_monomial, coeff_zero_eq_constantCoeff_apply]
      · have hle : ¬ exponent N j ≤ exponent N i := fun h => hij (exponent_le N j i h).symm
        have hne : exponent N i ≠ exponent N j := fun h => hij (exponent_le N i j h.le)
        simp [coeff_mul_monomial, hle, coeff_monomial_ne hne]
    | zero => simp
    | add x y hx hy ihx ihy =>
      intro r
      rw [mul_add, L.map_add, L.map_add, ihx, ihy, smul_add]
    | smul a x hx ih =>
      intro r
      change L (r * (a * x)) = constantCoeff r • L (a * x)
      rw [← mul_assoc, ih (r * a), ih a, map_mul, mul_smul]
  let V := Submodule.span ℚ (↑(s.image L) : Set (Fin (N + 1) → ℚ))
  have hmem (x : CoeffRing ℚ 1) (hx : x ∈ Ideal.span (s : Set (CoeffRing ℚ 1))) :
      L x ∈ V := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y hx hy ihx ihy => exact L.map_add x y ▸ V.add_mem ihx ihy
    | smul r x hx ih =>
      change L (r * x) ∈ V
      rw [hmul x (hs ▸ hx)]
      exact V.smul_mem _ ih
  have htop : V = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ (Fin (N + 1))).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hgen : L (generator N j) = Pi.basisFun ℚ (Fin (N + 1)) j := by
      ext i
      change coeff (exponent N i) (monomial (exponent N j) 1) = _
      rw [Pi.basisFun_apply]
      by_cases hij : i = j
      · subst i
        simp
      · have hne : exponent N i ≠ exponent N j := fun h => hij (exponent_le N i j h.le)
        simp [coeff_monomial_ne hne, Ne.symm hij]
    rw [← hgen]
    apply hmem
    rw [hs]
    exact Ideal.subset_span ⟨j, rfl⟩
  have hrank := finrank_span_finset_le_card (R := ℚ) (s.image L)
  change Module.finrank ℚ V ≤ _ at hrank
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
  exact hrank.trans (Finset.card_image_le.trans hcard)

private noncomputable def forgetX (n : ℕ) :
    SeriesRing ℚ n →+* CoeffRing ℚ n :=
  (killCompl (coeffVars n)).toRingHom

private theorem forgetX_X (n : ℕ) :
    forgetX n (MvPowerSeries.X none) = 0 :=
  killCompl_X_eq_zero (e := coeffVars n) (by rintro ⟨i, hi⟩; cases hi)

private theorem forgetX_include (n : ℕ) (a : CoeffRing ℚ n) :
    forgetX n (includeCoeffs ℚ n a) = a :=
  killCompl_rename_app (e := coeffVars n) a

private theorem polynomial_X_embedding (n : ℕ) :
    hasCoeffEmbedding (Polynomial.X : Polynomial (CoeffRing ℚ n)) := by
  intro a b hab
  have hkill : Ideal.span ({asSeries (Polynomial.X : Polynomial (CoeffRing ℚ n))} :
      Set (SeriesRing ℚ n)) ≤ RingHom.ker (forgetX n) := by
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    change forgetX n (asSeries (Polynomial.X : Polynomial (CoeffRing ℚ n))) = 0
    simpa [asSeries] using forgetX_X n
  have hd := Ideal.Quotient.eq.mp hab
  have he := hkill hd
  change forgetX n (includeCoeffs ℚ n a - includeCoeffs ℚ n b) = 0 at he
  rwa [map_sub, forgetX_include, forgetX_include, sub_eq_zero] at he

private theorem specializes_to_zero (N : ℕ) (i : Fin (N + 1)) :
    killCompl (keptVars 1) (includeCoeffs ℚ 1 (generator N i)) = 0 := by
  classical
  change killCompl (keptVars 1) (rename (coeffVars 1) (monomial (exponent N i) 1)) = 0
  rw [rename_monomial]
  apply killCompl_monomial_eq_zero
  rintro ⟨x, hx⟩
  have hnot : (some (1 : Fin 2)) ∉ Set.range (keptVars 1) := by
    rintro ⟨(_ | j), hj⟩
    · cases hj
    · have hj0 : j = 0 := Subsingleton.elim _ _
      subst j
      have hval := congrArg (Option.map (fun k : Fin 2 => k.val)) hj
      change some 0 = some 1 at hval
      cases hval
  have hzero := congrArg (fun d : Option (Fin 2) →₀ ℕ => d (some 1)) hx
  rw [embDomain_of_notMem_range (keptVars 1) x (some 1) hnot] at hzero
  change 0 = mapDomain (coeffVars 1) (exponent N i) ((coeffVars 1) 1) at hzero
  rw [mapDomain_apply (coeffVars 1).injective] at hzero
  simp [exponent] at hzero
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293431.main) := by
  classical
  intro h
  let (n : ℕ) : IsDomain (CoeffRing ℚ n) := NoZeroDivisors.to_isDomain _
  let I₂ : Ideal (SeriesRing ℚ 0) := Ideal.span {MvPowerSeries.X none}
  have h₂ : I₂.comap (includeCoeffs ℚ 0) = Ideal.span ({0} : Set (CoeffRing ℚ 0)) := by
    rw [Ideal.span_singleton_zero]
    apply le_antisymm _ bot_le
    intro a ha
    change includeCoeffs ℚ 0 a ∈ Ideal.span ({MvPowerSeries.X none} : Set (SeriesRing ℚ 0)) at ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨b, hb⟩ := ha
    have he := congrArg (forgetX 0) hb
    rw [forgetX_include, map_mul, forgetX_X, zero_mul] at he
    simpa using he
  have hX₂ : asSeries (Polynomial.X : Polynomial (CoeffRing ℚ 0)) ∈ I₂ := by
    rw [asSeries, Polynomial.eval₂_X]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨C, _, hC⟩ := (h ℚ Polynomial.X I₂ Polynomial.monic_X Polynomial.irreducible_X
    (polynomial_X_embedding 0) hX₂ ⟨0, h₂⟩).2
  let J := exampleIdeal C
  let I₁ : Ideal (SeriesRing ℚ 1) := Ideal.span {MvPowerSeries.X none} ⊔
    J.map (includeCoeffs ℚ 1)
  have hx₁ : asSeries (Polynomial.X : Polynomial (CoeffRing ℚ 1)) ∈ I₁ := by
    apply (show Ideal.span _ ≤ I₁ from le_sup_left)
    rw [asSeries, Polynomial.eval₂_X]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hmap : I₁.map (forgetX 1) = J := by
    rw [show I₁ = _ from rfl, Ideal.map_sup, Ideal.map_span, Set.image_singleton, forgetX_X,
      Ideal.span_singleton_zero, bot_sup_eq, Ideal.map_map]
    have hcomp : (forgetX 1).comp (includeCoeffs ℚ 1) = RingHom.id _ :=
      RingHom.ext (forgetX_include 1)
    rw [hcomp, Ideal.map_id]
  have hcontract : I₁.comap (includeCoeffs ℚ 1) = J := by
    apply le_antisymm
    · intro a ha
      have hh := Ideal.mem_map_of_mem (forgetX 1) (show includeCoeffs ℚ 1 a ∈ I₁ from ha)
      rwa [hmap, forgetX_include] at hh
    · intro a ha
      exact (le_sup_right : J.map (includeCoeffs ℚ 1) ≤ I₁) (Ideal.mem_map_of_mem (includeCoeffs ℚ 1) ha)
  have hspec : I₁.map (killCompl (keptVars 1)).toRingHom = I₂ := by
    rw [show I₁ = _ from rfl, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    change Ideal.span {killCompl (keptVars 1) (MvPowerSeries.X none)} ⊔ _ = I₂
    have hX := killCompl_X (R := ℚ) (e := keptVars 1) none
    change killCompl (keptVars 1) (MvPowerSeries.X none) = MvPowerSeries.X none at hX
    rw [hX, ← show I₂ = _ from rfl, sup_eq_left, Ideal.map_map, Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change killCompl (keptVars 1) (includeCoeffs ℚ 1 (generator C i)) ∈ I₂
    rw [specializes_to_zero]
    exact I₂.zero_mem
  have hmono : IsMonomial (I₁.comap (includeCoeffs ℚ 1)) := by
    rw [hcontract]
    refine ⟨Set.range (exponent C), ?_⟩
    change Ideal.span (Set.range (generator C)) = _
    rw [← Set.range_comp']
    rfl
  obtain ⟨s, hs, hcard⟩ := hC 1 (by omega) Polynomial.X I₁ Polynomial.monic_X
    Polynomial.irreducible_X (polynomial_X_embedding 1) hx₁
    (Polynomial.map_X _) hspec hmono (by intro hfalse; cases hfalse)
  have hj : HasAtMost J C := by
    refine ⟨s.image (forgetX 1), ?_, Finset.card_image_le.trans hcard⟩
    rw [Finset.coe_image, ← Ideal.map_span, hs, hmap]
  have := exampleIdeal_large C C hj
  omega
