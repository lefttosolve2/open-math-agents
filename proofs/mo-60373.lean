import OMAStatements.S_mo_60373
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

open scoped BigOperators
open MvPolynomial OMA.S_mo_60373

private lemma charZero_of_alg (L : Type*) [Field L] [Algebra ℂ L] : CharZero L :=
  ⟨fun a b h => Nat.cast_injective (R := ℂ)
    ((algebraMap ℂ L).injective (by simpa only [map_natCast] using h))⟩

private lemma finrank_three_step {K V W₁ W₂ W₃ : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W₁] [Module K W₁] [Module.Finite K W₁]
    [AddCommGroup W₂] [Module K W₂] [Module.Finite K W₂]
    [AddCommGroup W₃] [Module K W₃] [Module.Finite K W₃]
    (ψ₁ : V →ₗ[K] W₁) (ψ₂ : LinearMap.ker ψ₁ →ₗ[K] W₂)
    (ψ₃ : LinearMap.ker ψ₂ →ₗ[K] W₃) (h₃ : Function.Injective ψ₃) :
    Module.finrank K V ≤
      Module.finrank K W₁ + Module.finrank K W₂ + Module.finrank K W₃ := by
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ₁
  have h1' : Module.finrank K (LinearMap.range ψ₁) ≤ Module.finrank K W₁ :=
    Submodule.finrank_le _
  have h2 := LinearMap.finrank_range_add_finrank_ker ψ₂
  have h2' : Module.finrank K (LinearMap.range ψ₂) ≤ Module.finrank K W₂ :=
    Submodule.finrank_le _
  have h3' : Module.finrank K (LinearMap.ker ψ₂) ≤ Module.finrank K W₃ :=
    LinearMap.finrank_le_finrank_of_injective h₃
  omega

private lemma sub_C_eval_zero_mem_originIdeal {n : ℕ} (g : MvPolynomial (Fin n) ℂ) :
    g - C (eval 0 g) ∈ originIdeal n := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp [(originIdeal n).zero_mem]
  | add p q hp hq =>
    have h : p + q - C (eval 0 (p + q)) = (p - C (eval 0 p)) + (q - C (eval 0 q)) := by
      simp only [map_add]
      ring
    rw [h]
    exact (originIdeal n).add_mem hp hq
  | mul_X p j hp =>
    have h : p * X j - C (eval 0 (p * X j)) = p * X j := by
      simp
    rw [h]
    exact Ideal.mul_mem_left _ p (Ideal.subset_span ⟨j, rfl⟩)

private lemma eval_zero_eq_zero_of_artin {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}
    (hA : IsFiniteDimLocalArtinAtOrigin f) (i : Fin n) :
    eval 0 (f i) = 0 := by
  rcases hA with ⟨_, _, hL, hmax⟩
  let I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range f)
  have _ : IsLocalRing (MvPolynomial (Fin n) ℂ ⧸ I) := hL
  by_contra hc
  have hmem : Ideal.Quotient.mk I (f i - C (eval 0 (f i))) ∈
      Ideal.map (Ideal.Quotient.mk I) (originIdeal n) :=
    Ideal.mem_map_of_mem _ (sub_C_eval_zero_mem_originIdeal (f i))
  rw [hmax] at hmem
  have hfi : Ideal.Quotient.mk I (f i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  rw [map_sub, hfi, zero_sub] at hmem
  have hcmem : Ideal.Quotient.mk I (C (eval 0 (f i))) ∈
      IsLocalRing.maximalIdeal (MvPolynomial (Fin n) ℂ ⧸ I) := by
    simpa using (IsLocalRing.maximalIdeal (MvPolynomial (Fin n) ℂ ⧸ I)).neg_mem hmem
  have hunit : IsUnit (Ideal.Quotient.mk I (C (eval 0 (f i)))) :=
    IsUnit.of_mul_eq_one (Ideal.Quotient.mk I (C (eval 0 (f i))⁻¹))
      (by rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one])
  exact (IsLocalRing.maximalIdeal.isMaximal (MvPolynomial (Fin n) ℂ ⧸ I)).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hcmem hunit)

private lemma deg_pos_of_ne_zero {n : ℕ} {w : Fin n → ℕ} (hw : ∀ j, 0 < w j)
    {g : MvPolynomial (Fin n) ℂ} {a : ℕ} (hg : g.IsWeightedHomogeneous w a)
    (hg0 : eval 0 g = 0) (hne : g ≠ 0) : 0 < a := by
  by_contra ha
  have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
  rw [ha0] at hg
  apply hne
  ext m
  rw [coeff_zero]
  by_cases hm : m = 0
  · subst hm
    have hev : eval 0 g = coeff 0 g := by
      rw [eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
          by_contra hall
          apply hb
          ext j
          exact Classical.not_not.mp fun h => hall ⟨j, h⟩
        have hprod : (∏ i : Fin n, (0 : ℂ) ^ b i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
        simp [hprod]
      · intro h0
        simp [notMem_support_iff.mp h0]
    exact hev.symm.trans hg0
  · by_contra hcm
    have hw0 : Finsupp.weight w m = 0 := hg hcm
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hall
      apply hm
      ext j
      exact Classical.not_not.mp fun h => hall ⟨j, h⟩
    have hle : m j * w j ≤ Finsupp.weight w m := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      have hjm : j ∈ m.support := Finsupp.mem_support_iff.mpr hj
      exact Finset.single_le_sum (f := fun i => m i * w i) (fun _ _ => Nat.zero_le _) hjm
    have hpos : 0 < m j * w j := Nat.mul_pos (Nat.pos_of_ne_zero hj) (hw j)
    omega

private lemma weightedComp_mul_of_lt {n : ℕ} (w : Fin n → ℕ)
    {h q : MvPolynomial (Fin n) ℂ} {k a : ℕ}
    (hq : q.IsWeightedHomogeneous w a) (hka : k < a) :
    weightedHomogeneousComponent w k (h * q) = 0 := by
  classical
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_zero]
  split_ifs with hwm
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hc : coeff uv.2 q = 0
    · simp [hc]
    · have hw2 : Finsupp.weight w uv.2 = a := hq hc
      have hsum : Finsupp.weight w m = Finsupp.weight w uv.1 + Finsupp.weight w uv.2 := by
        rw [← huv, map_add]
      omega
  · rfl

private lemma weightedComp_mul_of_le {n : ℕ} (w : Fin n → ℕ)
    {h q : MvPolynomial (Fin n) ℂ} {k a : ℕ}
    (hq : q.IsWeightedHomogeneous w a) (hak : a ≤ k) :
    weightedHomogeneousComponent w k (h * q) =
      weightedHomogeneousComponent w (k - a) h * q := by
  classical
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  by_cases hwm : Finsupp.weight w m = k
  · rw [if_pos hwm]
    refine Finset.sum_congr rfl fun uv huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_weightedHomogeneousComponent]
    by_cases hc : coeff uv.2 q = 0
    · simp [hc]
    · have hw2 : Finsupp.weight w uv.2 = a := hq hc
      have hsum : Finsupp.weight w m = Finsupp.weight w uv.1 + Finsupp.weight w uv.2 := by
        rw [← huv, map_add]
      have hw1 : Finsupp.weight w uv.1 = k - a := by omega
      rw [if_pos hw1]
  · rw [if_neg hwm]
    symm
    refine Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_weightedHomogeneousComponent]
    by_cases hc : coeff uv.2 q = 0
    · simp [hc]
    · have hw2 : Finsupp.weight w uv.2 = a := hq hc
      have hsum : Finsupp.weight w m = Finsupp.weight w uv.1 + Finsupp.weight w uv.2 := by
        rw [← huv, map_add]
      have hw1 : Finsupp.weight w uv.1 ≠ k - a := by omega
      simp [hw1]

private lemma sum_weightedComp_finset {n : ℕ} (w : Fin n → ℕ)
    (g : MvPolynomial (Fin n) ℂ) :
    ∑ d ∈ g.support.image (Finsupp.weight w), weightedHomogeneousComponent w d g = g := by
  classical
  ext m
  rw [coeff_sum]
  by_cases hm : m ∈ g.support
  · have hmem : Finsupp.weight w m ∈ g.support.image (Finsupp.weight w) :=
      Finset.mem_image_of_mem _ hm
    rw [Finset.sum_eq_single (Finsupp.weight w m)]
    · simp [coeff_weightedHomogeneousComponent]
    · intro d _ hd
      rw [coeff_weightedHomogeneousComponent, if_neg (Ne.symm hd)]
    · intro hnot
      exact absurd hmem hnot
  · rw [notMem_support_iff.mp hm]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [coeff_weightedHomogeneousComponent]
    split_ifs
    · exact notMem_support_iff.mp hm
    · rfl

private lemma mem_span_range_iff_sum {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → R) (q : R) :
    q ∈ Ideal.span (Set.range f) ↔ ∃ h : Fin n → R, q = ∑ i : Fin n, h i * f i := by
  constructor
  · intro hq
    refine Submodule.span_induction (p := fun q _ => ∃ h : Fin n → R, q = ∑ i, h i * f i)
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨i₀, rfl⟩
      classical
      refine ⟨fun i => if i = i₀ then 1 else 0, ?_⟩
      simp
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨hx, rfl⟩ ⟨hy, rfl⟩
      exact ⟨hx + hy, by simp [add_mul, Finset.sum_add_distrib]⟩
    · rintro a x _ ⟨hx, rfl⟩
      exact ⟨fun i => a * hx i, by simp [Finset.mul_sum, mul_assoc]⟩
  · rintro ⟨h, rfl⟩
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ (h i) (Ideal.subset_span ⟨i, rfl⟩)

private lemma integral_over_adjoin {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}
    (hQ : IsQuasihomogeneous f) (hA : IsFiniteDimLocalArtinAtOrigin f) :
    Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range f)) (MvPolynomial (Fin n) ℂ) := by
  classical
  rcases hQ with ⟨w, hw, deg, hdeg⟩
  have hf0 : ∀ i, eval 0 (f i) = 0 := eval_zero_eq_zero_of_artin hA
  let R := MvPolynomial (Fin n) ℂ
  let I : Ideal R := Ideal.span (Set.range f)
  have hfin : Module.Finite ℂ (R ⧸ I) := hA.1
  rcases Module.Finite.fg_top (R := ℂ) (M := R ⧸ I) with ⟨S₀, hS₀⟩
  have hsurj : ∀ q : R ⧸ I, ∃ r : R, Ideal.Quotient.mk I r = q := Ideal.Quotient.mk_surjective
  choose liftFn hliftFn using hsurj
  let S₁ : Finset R := S₀.image liftFn
  let E : Finset R := S₁.biUnion fun g =>
    (g.support.image (Finsupp.weight w)).image (fun d => weightedHomogeneousComponent w d g)
  let A : Subalgebra ℂ R := Algebra.adjoin ℂ (Set.range f)
  let M : Submodule A R := Submodule.span A (E : Set R)
  have hE_hom : ∀ u ∈ E, ∃ d, u.IsWeightedHomogeneous w d := by
    intro u hu
    simp only [E, Finset.mem_biUnion, Finset.mem_image] at hu
    rcases hu with ⟨g, _, d, _, rfl⟩
    exact ⟨d, weightedHomogeneousComponent_isWeightedHomogeneous d g⟩
  have hCspan_le : ∀ v ∈ Submodule.span ℂ (E : Set R), v ∈ M := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => v ∈ M) ?_ ?_ ?_ ?_ hv
    · intro x hx
      exact Submodule.subset_span hx
    · exact M.zero_mem
    · intro x y _ _ hx hy
      exact M.add_mem hx hy
    · intro c x _ hx
      have hsmul : (algebraMap ℂ A c) • x = c • x := IsScalarTower.algebraMap_smul A c x
      rw [← hsmul]
      exact M.smul_mem (algebraMap ℂ A c) hx
  have hCspan_comp : ∀ k : ℕ, ∀ v ∈ Submodule.span ℂ (E : Set R),
      weightedHomogeneousComponent w k v ∈ M := by
    intro k v hv
    apply hCspan_le
    refine Submodule.span_induction
      (p := fun v _ => weightedHomogeneousComponent w k v ∈ Submodule.span ℂ (E : Set R))
      ?_ ?_ ?_ ?_ hv
    · intro u hu
      rcases hE_hom u hu with ⟨d, hd⟩
      by_cases hdk : d = k
      · subst hdk
        rw [hd.weightedHomogeneousComponent_same]
        exact Submodule.subset_span hu
      · have h0 : weightedHomogeneousComponent w k u = 0 := by
          ext m
          rw [coeff_weightedHomogeneousComponent, coeff_zero]
          split_ifs with hwm
          · by_contra hcu
            exact hdk ((hd hcu).symm.trans hwm)
          · rfl
        rw [h0]
        exact Submodule.zero_mem _
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  have hdecomp : ∀ g : R, ∃ e ∈ Submodule.span ℂ (E : Set R), g - e ∈ I := by
    intro g
    have hmem : Ideal.Quotient.mk I g ∈ Submodule.span ℂ (S₀ : Set (R ⧸ I)) := by
      rw [hS₀]
      trivial
    have hS₁_in_E : ∀ r ∈ S₁, r ∈ Submodule.span ℂ (E : Set R) := by
      intro r hr
      rw [← sum_weightedComp_finset w r]
      refine Submodule.sum_mem _ fun d hd => Submodule.subset_span ?_
      exact Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image_of_mem _ hd⟩)
    have hq : ∀ q ∈ Submodule.span ℂ (S₀ : Set (R ⧸ I)),
        ∃ e ∈ Submodule.span ℂ (E : Set R), Ideal.Quotient.mk I e = q := by
      intro q hq
      refine Submodule.span_induction
        (p := fun q _ => ∃ e ∈ Submodule.span ℂ (E : Set R), Ideal.Quotient.mk I e = q)
        ?_ ?_ ?_ ?_ hq
      · intro s hs
        exact ⟨liftFn s, hS₁_in_E _ (Finset.mem_image_of_mem _ hs), hliftFn s⟩
      · exact ⟨0, Submodule.zero_mem _, map_zero _⟩
      · rintro x y _ _ ⟨ex, hex, rfl⟩ ⟨ey, hey, rfl⟩
        exact ⟨ex + ey, Submodule.add_mem _ hex hey, map_add _ _ _⟩
      · rintro c x _ ⟨ex, hex, rfl⟩
        refine ⟨c • ex, Submodule.smul_mem _ c hex, ?_⟩
        exact map_smul (Ideal.Quotient.mkₐ ℂ I) c ex
    rcases hq _ hmem with ⟨e, he, heq⟩
    refine ⟨e, he, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, heq, sub_self]
  have hhom_mem : ∀ k : ℕ, ∀ g : R, g.IsWeightedHomogeneous w k → g ∈ M := by
    intro k
    refine Nat.strongRecOn k fun k ih g hg => ?_
    rcases hdecomp g with ⟨e, he, hge⟩
    rcases (mem_span_range_iff_sum f (g - e)).mp hge with ⟨h, hh⟩
    have hgeq : g = e + ∑ i : Fin n, h i * f i := eq_add_of_sub_eq' hh
    have hcomp : weightedHomogeneousComponent w k g =
        weightedHomogeneousComponent w k e +
          ∑ i : Fin n, weightedHomogeneousComponent w k (h i * f i) := by
      conv_lhs => rw [hgeq]
      rw [map_add, map_sum]
    rw [hg.weightedHomogeneousComponent_same] at hcomp
    rw [hcomp]
    refine M.add_mem (hCspan_comp k e he) (M.sum_mem fun i _ => ?_)
    by_cases hfi : f i = 0
    · simp [hfi]
    · have hpos : 0 < deg i := deg_pos_of_ne_zero hw (hdeg i) (hf0 i) hfi
      by_cases hlt : k < deg i
      · rw [weightedComp_mul_of_lt w (hdeg i) hlt]
        exact M.zero_mem
      · have hle : deg i ≤ k := Nat.le_of_not_lt hlt
        rw [weightedComp_mul_of_le w (hdeg i) hle]
        have hsub : weightedHomogeneousComponent w (k - deg i) (h i) ∈ M :=
          ih (k - deg i) (Nat.sub_lt_of_pos_le hpos hle) _
            (weightedHomogeneousComponent_isWeightedHomogeneous (k - deg i) (h i))
        let fiA : A := ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
        have hmul : weightedHomogeneousComponent w (k - deg i) (h i) * f i =
            fiA • weightedHomogeneousComponent w (k - deg i) (h i) :=
          mul_comm _ _
        rw [hmul]
        exact M.smul_mem fiA hsub
  have htop : M = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [← sum_weightedComp_finset w g]
    exact M.sum_mem fun d _ =>
      hhom_mem d _ (weightedHomogeneousComponent_isWeightedHomogeneous d g)
  have _ : Module.Finite A R := ⟨⟨E, htop⟩⟩
  exact Algebra.IsIntegral.of_finite A R

private lemma finite_fiber_of_integral {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}
    (hint : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range f)) (MvPolynomial (Fin n) ℂ))
    (b : Fin n → ℂ) :
    {x : Fin n → ℂ | ∀ i : Fin n, eval x (f i) = b i}.Finite := by
  classical
  let R := MvPolynomial (Fin n) ℂ
  let A : Subalgebra ℂ R := Algebra.adjoin ℂ (Set.range f)
  let S : Set (Fin n → ℂ) := {x | ∀ i, eval x (f i) = b i}
  by_cases hS : S.Nonempty
  · rcases hS with ⟨x₀, hx₀⟩
    let φ₀ : A →+* ℂ := (eval x₀).comp A.val.toRingHom
    have hφ_eq : ∀ x ∈ S, (eval x).comp A.val.toRingHom = φ₀ := by
      intro x hx
      ext ⟨a, ha⟩
      change eval x a = eval x₀ a
      refine Algebra.adjoin_induction (fun r hr => ?_)
        (fun c => by rw [algebraMap_eq, eval_C, eval_C])
        (fun r₁ r₂ _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
        (fun r₁ r₂ _ _ h₁ h₂ => by rw [map_mul, map_mul, h₁, h₂]) ha
      rcases hr with ⟨i, rfl⟩
      rw [hx i, hx₀ i]
    have hpoly : ∀ j : Fin n, ∃ P : Polynomial A, P.Monic ∧ Polynomial.aeval (X j : R) P = 0 :=
      fun j => hint.isIntegral (X j)
    choose P hPmon hPev using hpoly
    let Q : Fin n → Polynomial ℂ := fun j => (P j).map φ₀
    have hQne : ∀ j, Q j ≠ 0 := fun j => ((hPmon j).map φ₀).ne_zero
    let box : Set (Fin n → ℂ) := Set.univ.pi fun j => ((Q j).roots.toFinset : Set ℂ)
    have hbox : box.Finite := Set.Finite.pi fun j => Finset.finite_toSet _
    refine hbox.subset fun x hx j _ => ?_
    change x j ∈ ((Q j).roots.toFinset : Set ℂ)
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hQne j), Polynomial.IsRoot]
    have hmap : Q j = (P j).map ((eval x).comp A.val.toRingHom) := by
      rw [hφ_eq x hx]
    rw [hmap, Polynomial.eval_map]
    have hev : Polynomial.eval₂ ((eval x).comp A.val.toRingHom) (x j) (P j) =
        eval x (Polynomial.aeval (X j : R) (P j)) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, eval_X]
      rfl
    rw [hev, hPev j, map_zero]
  · change S.Finite; rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact Set.finite_empty

private structure SubDer (L : Type*) [Field L] [Algebra ℂ L] where
  dom : IntermediateField ℂ L
  fn : dom → L
  map_add' : ∀ x y : dom, fn (x + y) = fn x + fn y
  map_mul' : ∀ x y : dom, fn (x * y) = (x : L) * fn y + (y : L) * fn x
  map_alg' : ∀ c : ℂ, fn (algebraMap ℂ dom c) = 0

private lemma subDer_zero {L : Type*} [Field L] [Algebra ℂ L] (s : SubDer L) : s.fn 0 = 0 := by
  simpa using s.map_alg' 0

private lemma subDer_one {L : Type*} [Field L] [Algebra ℂ L] (s : SubDer L) : s.fn 1 = 0 := by
  simpa using s.map_alg' 1

private lemma subDer_neg {L : Type*} [Field L] [Algebra ℂ L] (s : SubDer L) (x : s.dom) :
    s.fn (-x) = -s.fn x := by
  have h := s.map_add' x (-x)
  rw [add_neg_cancel, subDer_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma subDer_sub {L : Type*} [Field L] [Algebra ℂ L] (s : SubDer L) (x y : s.dom) :
    s.fn (x - y) = s.fn x - s.fn y := by
  rw [sub_eq_add_neg, s.map_add', subDer_neg, sub_eq_add_neg]

private lemma subDer_div {L : Type*} [Field L] [Algebra ℂ L] (s : SubDer L)
    (x y : s.dom) (hy : y ≠ 0) :
    s.fn (x / y) = (s.fn x * (y : L) - (x : L) * s.fn y) / (y : L) ^ 2 := by
  have hyL : (y : L) ≠ 0 := by
    intro h
    apply hy
    exact Subtype.ext h
  have hmul : s.fn ((x / y) * y) = ((x / y : s.dom) : L) * s.fn y + (y : L) * s.fn (x / y) :=
    s.map_mul' (x / y) y
  rw [div_mul_cancel₀ x hy] at hmul
  have hval : ((x / y : s.dom) : L) = (x : L) / (y : L) := rfl
  rw [hval] at hmul
  field_simp [hyL] at hmul ⊢
  linear_combination -hmul

private noncomputable def polyCoeffDer {L : Type*} [Field L] [Algebra ℂ L]
    (s : SubDer L) (α : L) (P : Polynomial s.dom) : L :=
  P.sum fun m a => s.fn a * α ^ m

private lemma polyCoeffDer_add {L : Type*} [Field L] [Algebra ℂ L]
    (s : SubDer L) (α : L) (P Q : Polynomial s.dom) :
    polyCoeffDer s α (P + Q) = polyCoeffDer s α P + polyCoeffDer s α Q := by
  refine Polynomial.sum_add_index P Q _ (fun m => by simp [subDer_zero]) ?_
  intro m a b
  rw [s.map_add', add_mul]

private lemma polyCoeffDer_monomial {L : Type*} [Field L] [Algebra ℂ L]
    (s : SubDer L) (α : L) (m : ℕ) (a : s.dom) :
    polyCoeffDer s α (Polynomial.monomial m a) = s.fn a * α ^ m := by
  rw [polyCoeffDer, Polynomial.sum_monomial_index]
  rw [subDer_zero, zero_mul]

private lemma polyCoeffDer_mul {L : Type*} [Field L] [Algebra ℂ L]
    (s : SubDer L) (α : L) (P Q : Polynomial s.dom) :
    polyCoeffDer s α (P * Q) =
      Polynomial.aeval α P * polyCoeffDer s α Q +
        Polynomial.aeval α Q * polyCoeffDer s α P := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [add_mul, polyCoeffDer_add, h₁, h₂, map_add, polyCoeffDer_add]
    ring
  | monomial m a =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ =>
      rw [mul_add, polyCoeffDer_add, h₁, h₂, map_add, polyCoeffDer_add]
      ring
    | monomial k b =>
      rw [Polynomial.monomial_mul_monomial, polyCoeffDer_monomial, polyCoeffDer_monomial,
        polyCoeffDer_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        s.map_mul', pow_add]
      have ha : algebraMap s.dom L a = (a : L) := rfl
      have hb : algebraMap s.dom L b = (b : L) := rfl
      rw [ha, hb]
      ring

private noncomputable def evalDer {L : Type*} [Field L] [Algebra ℂ L]
    (s : SubDer L) (α δ : L) (P : Polynomial s.dom) : L :=
  polyCoeffDer s α P + δ * Polynomial.aeval α (Polynomial.derivative P)

private lemma evalDer_add {L : Type*} [Field L] [Algebra ℂ L]
    (s : SubDer L) (α δ : L) (P Q : Polynomial s.dom) :
    evalDer s α δ (P + Q) = evalDer s α δ P + evalDer s α δ Q := by
  simp only [evalDer, polyCoeffDer_add, map_add]
  ring

private lemma evalDer_sub {L : Type*} [Field L] [Algebra ℂ L]
    (s : SubDer L) (α δ : L) (P Q : Polynomial s.dom) :
    evalDer s α δ (P - Q) = evalDer s α δ P - evalDer s α δ Q := by
  have h := evalDer_add s α δ (P - Q) Q
  rw [sub_add_cancel] at h
  linear_combination -h

private lemma evalDer_mul {L : Type*} [Field L] [Algebra ℂ L]
    (s : SubDer L) (α δ : L) (P Q : Polynomial s.dom) :
    evalDer s α δ (P * Q) =
      Polynomial.aeval α P * evalDer s α δ Q + Polynomial.aeval α Q * evalDer s α δ P := by
  simp only [evalDer, polyCoeffDer_mul, Polynomial.derivative_mul, map_add, map_mul]
  ring

private lemma evalDer_C {L : Type*} [Field L] [Algebra ℂ L]
    (s : SubDer L) (α δ : L) (a : s.dom) :
    evalDer s α δ (Polynomial.C a) = s.fn a := by
  rw [evalDer, ← Polynomial.monomial_zero_left, polyCoeffDer_monomial,
    Polynomial.monomial_zero_left,
    Polynomial.derivative_C, map_zero]
  ring

private lemma adjoin_simple_eq_frac {L : Type*} [Field L] [Algebra ℂ L]
    (K : IntermediateField ℂ L) (α : L) (z : L)
    (hz : z ∈ IntermediateField.adjoin ℂ ((K : Set L) ∪ {α})) :
    ∃ P Q : Polynomial K, Polynomial.aeval α Q ≠ 0 ∧
      z = Polynomial.aeval α P / Polynomial.aeval α Q := by
  let S : Set L := {z | ∃ P Q : Polynomial K, Polynomial.aeval α Q ≠ 0 ∧
    z = Polynomial.aeval α P / Polynomial.aeval α Q}
  let F : IntermediateField ℂ L :=
    { carrier := S
      algebraMap_mem' := fun c => ⟨Polynomial.C (algebraMap ℂ K c), 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by simp [hQ₁, hQ₂], ?_⟩
        simp only [map_add, map_mul]
        field_simp [hQ₁, hQ₂]
      mul_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * P₂, Q₁ * Q₂, by simp [hQ₁, hQ₂], ?_⟩
        simp only [map_mul]
        exact div_mul_div_comm _ _ _ _
      inv_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        by_cases hP : Polynomial.aeval α P = 0
        · exact ⟨0, 1, by simp, by simp [hP]⟩
        · exact ⟨Q, P, hP, inv_div _ _⟩ }
  have hle : IntermediateField.adjoin ℂ ((K : Set L) ∪ {α}) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | hx)
    · refine ⟨Polynomial.C ⟨x, hx⟩, 1, by simp, ?_⟩
      simp only [Polynomial.aeval_C, map_one, div_one]
      rfl
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨Polynomial.X, 1, by simp, by simp⟩
  exact hle hz

private lemma subDer_extend_step {L : Type*} [Field L] [Algebra ℂ L]
    (s : SubDer L) (α : L) :
    ∃ t : SubDer L, s.dom ≤ t.dom ∧ α ∈ t.dom ∧
      ∀ (x : s.dom) (hx : (x : L) ∈ t.dom), t.fn ⟨x, hx⟩ = s.fn x := by
  classical
  have _ : CharZero L := charZero_of_alg L
  have _ : CharZero s.dom := charZero_of_alg s.dom
  let E : IntermediateField ℂ L := IntermediateField.adjoin ℂ ((s.dom : Set L) ∪ {α})
  have hle : s.dom ≤ E := fun x hx => IntermediateField.subset_adjoin ℂ _ (Or.inl hx)
  have hα : α ∈ E := IntermediateField.subset_adjoin ℂ _ (Or.inr rfl)
  let δ : L :=
    if h : IsAlgebraic s.dom α then
      -polyCoeffDer s α (minpoly s.dom α) /
        Polynomial.aeval α (Polynomial.derivative (minpoly s.dom α))
    else 0
  have heval_zero : ∀ P : Polynomial s.dom, Polynomial.aeval α P = 0 → evalDer s α δ P = 0 := by
    intro P hP
    by_cases halg : IsAlgebraic s.dom α
    · have hint : IsIntegral s.dom α := halg.isIntegral
      have hirr : Irreducible (minpoly s.dom α) := minpoly.irreducible hint
      have hsep : (minpoly s.dom α).Separable := hirr.separable
      have hdne : Polynomial.aeval α (Polynomial.derivative (minpoly s.dom α)) ≠ 0 := by
        intro hd0
        have hdvd1 : minpoly s.dom α ∣ Polynomial.derivative (minpoly s.dom α) :=
          minpoly.dvd s.dom α hd0
        have hcop : IsCoprime (minpoly s.dom α) (Polynomial.derivative (minpoly s.dom α)) :=
          hsep
        have hunit : IsUnit (minpoly s.dom α) :=
          isUnit_of_dvd_one (hcop.isUnit_of_dvd' dvd_rfl hdvd1).dvd
        exact hirr.not_isUnit hunit
      have hδ : δ = -polyCoeffDer s α (minpoly s.dom α) /
          Polynomial.aeval α (Polynomial.derivative (minpoly s.dom α)) := dif_pos halg
      have hμ0 : evalDer s α δ (minpoly s.dom α) = 0 := by
        rw [evalDer, hδ, div_mul_cancel₀ _ hdne]
        ring
      rcases minpoly.dvd s.dom α hP with ⟨R, rfl⟩
      rw [evalDer_mul, minpoly.aeval, hμ0]
      ring
    · have hP0 : P = 0 := by
        by_contra hne
        exact halg ⟨P, hne, hP⟩
      subst hP0
      simp [evalDer, polyCoeffDer]
  let quotDer : Polynomial s.dom → Polynomial s.dom → L := fun P Q =>
    (evalDer s α δ P * Polynomial.aeval α Q - Polynomial.aeval α P * evalDer s α δ Q) /
      (Polynomial.aeval α Q) ^ 2
  have hwd : ∀ P₁ Q₁ P₂ Q₂ : Polynomial s.dom,
      Polynomial.aeval α Q₁ ≠ 0 → Polynomial.aeval α Q₂ ≠ 0 →
      Polynomial.aeval α P₁ / Polynomial.aeval α Q₁ =
        Polynomial.aeval α P₂ / Polynomial.aeval α Q₂ →
      quotDer P₁ Q₁ = quotDer P₂ Q₂ := by
    intro P₁ Q₁ P₂ Q₂ hQ₁ hQ₂ heq
    have hcross : Polynomial.aeval α (P₁ * Q₂ - P₂ * Q₁) = 0 := by
      rw [map_sub, map_mul, map_mul]
      rw [div_eq_div_iff hQ₁ hQ₂] at heq
      exact sub_eq_zero.mpr heq
    have hd := heval_zero _ hcross
    rw [evalDer_sub, evalDer_mul, evalDer_mul] at hd
    dsimp only [quotDer]
    rw [div_eq_div_iff (pow_ne_zero 2 hQ₁) (pow_ne_zero 2 hQ₂)]
    have hmul : Polynomial.aeval α P₁ * Polynomial.aeval α Q₂ =
        Polynomial.aeval α P₂ * Polynomial.aeval α Q₁ := (div_eq_div_iff hQ₁ hQ₂).mp heq
    linear_combination
      (Polynomial.aeval α Q₁ * Polynomial.aeval α Q₂) * hd -
        (Polynomial.aeval α Q₁ * evalDer s α δ Q₂ + Polynomial.aeval α Q₂ * evalDer s α δ Q₁) *
          hmul
  have hrep : ∀ z : E, ∃ P Q : Polynomial s.dom, Polynomial.aeval α Q ≠ 0 ∧
      (z : L) = Polynomial.aeval α P / Polynomial.aeval α Q :=
    fun z => adjoin_simple_eq_frac s.dom α z.1 z.2
  choose pFn qFn hqFn hpqFn using hrep
  let fnE : E → L := fun z => quotDer (pFn z) (qFn z)
  have hfnE : ∀ (z : E) (P Q : Polynomial s.dom) (hQ : Polynomial.aeval α Q ≠ 0),
      (z : L) = Polynomial.aeval α P / Polynomial.aeval α Q → fnE z = quotDer P Q := by
    intro z P Q hQ hz
    exact hwd _ _ _ _ (hqFn z) hQ ((hpqFn z).symm.trans hz)
  have hC : ∀ x : s.dom, fnE ⟨x, hle x.2⟩ = s.fn x := by
    intro x
    have h1 : Polynomial.aeval α (1 : Polynomial s.dom) ≠ 0 := by simp
    have hx : ((⟨x, hle x.2⟩ : E) : L) =
        Polynomial.aeval α (Polynomial.C x) / Polynomial.aeval α (1 : Polynomial s.dom) := by
      simp only [Polynomial.aeval_C, map_one, div_one]
      rfl
    rw [hfnE _ _ _ h1 hx]
    have hd1 : evalDer s α δ 1 = 0 := by
      rw [← Polynomial.C_1, evalDer_C, subDer_one]
    simp [quotDer, evalDer_C, hd1]
  refine ⟨{
    dom := E
    fn := fnE
    map_add' := fun x y => by
      have hQ : Polynomial.aeval α (qFn x * qFn y) ≠ 0 := by simp [hqFn x, hqFn y]
      have hxy : ((x + y : E) : L) =
          Polynomial.aeval α (pFn x * qFn y + pFn y * qFn x) /
            Polynomial.aeval α (qFn x * qFn y) := by
        change (x : L) + (y : L) = _
        rw [hpqFn x, hpqFn y, map_add, map_mul, map_mul, map_mul]
        field_simp [hqFn x, hqFn y]
      rw [hfnE (x + y) _ _ hQ hxy]
      dsimp only [fnE, quotDer]
      simp only [evalDer_add, evalDer_mul, map_add, map_mul]
      have hx := hqFn x
      have hy := hqFn y
      field_simp [hx, hy]
      ring
    map_mul' := fun x y => by
      have hQ : Polynomial.aeval α (qFn x * qFn y) ≠ 0 := by simp [hqFn x, hqFn y]
      have hxy : ((x * y : E) : L) =
          Polynomial.aeval α (pFn x * pFn y) / Polynomial.aeval α (qFn x * qFn y) := by
        change (x : L) * (y : L) = _
        rw [hpqFn x, hpqFn y, map_mul, map_mul]
        exact div_mul_div_comm _ _ _ _
      rw [hfnE (x * y) _ _ hQ hxy]
      change _ = (x : L) * fnE y + (y : L) * fnE x
      rw [hpqFn x, hpqFn y]
      dsimp only [fnE, quotDer]
      simp only [evalDer_mul, map_mul]
      have hx := hqFn x
      have hy := hqFn y
      field_simp [hx, hy]
      ring
    map_alg' := fun c => by
      have heq : (algebraMap ℂ E c) = ⟨algebraMap ℂ s.dom c, hle (algebraMap ℂ s.dom c).2⟩ :=
        Subtype.ext rfl
      rw [heq, hC, s.map_alg']
  }, hle, hα, fun x _ => hC x⟩

private lemma subDer_extend_all {L : Type*} [Field L] [Algebra ℂ L] (s₀ : SubDer L) :
    ∃ D : Derivation ℂ L L, ∀ x : s₀.dom, D (x : L) = s₀.fn x := by
  classical
  let leRel : SubDer L → SubDer L → Prop := fun a b =>
    a.dom ≤ b.dom ∧ ∀ (x : a.dom) (hx : (x : L) ∈ b.dom), b.fn ⟨x, hx⟩ = a.fn x
  let _ : Preorder (SubDer L) :=
    { le := leRel
      le_refl := fun a => ⟨le_rfl, fun _ _ => rfl⟩
      le_trans := fun a b c hab hbc =>
        ⟨hab.1.trans hbc.1, fun x hx => (hbc.2 ⟨x, hab.1 x.2⟩ hx).trans (hab.2 x (hab.1 x.2))⟩ }
  let S : Set (SubDer L) := {a | s₀ ≤ a}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y₀ hy₀
    have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
    let U : Set L := ⋃ a ∈ c, (a.dom : Set L)
    have hmemU : ∀ x ∈ U, ∃ a ∈ c, x ∈ a.dom := by
      intro x hx
      simpa [U] using hx
    let domU : IntermediateField ℂ L :=
      { carrier := U
        algebraMap_mem' := fun r => Set.mem_biUnion hy₀ (y₀.dom.algebraMap_mem r)
        add_mem' := fun {x y} hx hy => by
          rcases hmemU x hx with ⟨a, ha, hxa⟩
          rcases hmemU y hy with ⟨b, hb, hyb⟩
          rcases hdir a ha b hb with ⟨d, hd, had, hbd⟩
          exact Set.mem_biUnion hd (d.dom.add_mem (had.1 hxa) (hbd.1 hyb))
        mul_mem' := fun {x y} hx hy => by
          rcases hmemU x hx with ⟨a, ha, hxa⟩
          rcases hmemU y hy with ⟨b, hb, hyb⟩
          rcases hdir a ha b hb with ⟨d, hd, had, hbd⟩
          exact Set.mem_biUnion hd (d.dom.mul_mem (had.1 hxa) (hbd.1 hyb))
        inv_mem' := fun {x} hx => by
          rcases hmemU x hx with ⟨a, ha, hxa⟩
          exact Set.mem_biUnion ha (a.dom.inv_mem hxa) }
    choose wit hwit_c hwit_m using fun u : domU => hmemU u.1 u.2
    let fnU : domU → L := fun u => (wit u).fn ⟨u.1, hwit_m u⟩
    have hfnU : ∀ (u : domU) (a : SubDer L), a ∈ c → (h : u.1 ∈ a.dom) →
        fnU u = a.fn ⟨u.1, h⟩ := by
      intro u a ha h
      rcases hdir (wit u) (hwit_c u) a ha with ⟨d, _, hwd, had⟩
      have h1' := hwd.2 ⟨u.1, hwit_m u⟩ (hwd.1 (hwit_m u))
      have h2' := had.2 ⟨u.1, h⟩ (had.1 h)
      exact h1'.symm.trans h2'
    let ub : SubDer L :=
      { dom := domU
        fn := fnU
        map_add' := fun x y => by
          rcases hdir (wit x) (hwit_c x) (wit y) (hwit_c y) with ⟨d, hd, hxd, hyd⟩
          have hx := hxd.1 (hwit_m x)
          have hy := hyd.1 (hwit_m y)
          rw [hfnU x d hd hx, hfnU y d hd hy, hfnU (x + y) d hd (d.dom.add_mem hx hy)]
          exact d.map_add' ⟨x.1, hx⟩ ⟨y.1, hy⟩
        map_mul' := fun x y => by
          rcases hdir (wit x) (hwit_c x) (wit y) (hwit_c y) with ⟨d, hd, hxd, hyd⟩
          have hx := hxd.1 (hwit_m x)
          have hy := hyd.1 (hwit_m y)
          rw [hfnU x d hd hx, hfnU y d hd hy, hfnU (x * y) d hd (d.dom.mul_mem hx hy)]
          exact d.map_mul' ⟨x.1, hx⟩ ⟨y.1, hy⟩
        map_alg' := fun r => by
          rw [hfnU (algebraMap ℂ domU r) y₀ hy₀ (y₀.dom.algebraMap_mem r)]
          exact y₀.map_alg' r }
    have hzub : ∀ z ∈ c, z ≤ ub := fun z hz =>
      ⟨fun x hx => Set.mem_biUnion hz hx, fun x hx => hfnU ⟨x.1, hx⟩ z hz x.2⟩
    exact ⟨ub, le_trans (hc hy₀) (hzub y₀ hy₀), hzub⟩
  obtain ⟨m, hmS, hmax⟩ :=
    zorn_le_nonempty₀ S hchain s₀ (show leRel s₀ s₀ from ⟨le_rfl, fun _ _ => rfl⟩)
  have htop : ∀ α : L, α ∈ m.dom := by
    intro α
    rcases subDer_extend_step m α with ⟨t, hmt, hαt, hext⟩
    have hle : m ≤ t := ⟨hmt, hext⟩
    have htm : t ≤ m := hmax.le_of_ge (le_trans hmS hle) hle
    exact htm.1 hαt
  let toM : L → m.dom := fun x => ⟨x, htop x⟩
  let D : Derivation ℂ L L :=
    { toFun := fun x => m.fn (toM x)
      map_add' := fun x y => m.map_add' (toM x) (toM y)
      map_smul' := fun c x => by
        have hmul := m.map_mul' (algebraMap ℂ m.dom c) (toM x)
        rw [m.map_alg' c, mul_zero, add_zero] at hmul
        have harg : toM (c • x) = algebraMap ℂ m.dom c * toM x :=
          Subtype.ext (Algebra.smul_def c x)
        change m.fn (toM (c • x)) = c • m.fn (toM x)
        rw [harg, hmul, Algebra.smul_def]
        rfl
      map_one_eq_zero' := subDer_one m
      leibniz' := fun x y => by
        have hm := m.map_mul' (toM x) (toM y)
        exact (show m.fn (toM (x * y)) = x • m.fn (toM y) + y • m.fn (toM x) from by
          simp only [smul_eq_mul]; exact hm) }
  refine ⟨D, fun x => ?_⟩
  exact hmS.2 x (htop x)

private lemma derivation_aeval_mvPoly {L : Type*} [Field L] [Algebra ℂ L] {σ : Type*}
    (D : Derivation ℂ L L) (u : σ → L) (P : MvPolynomial σ ℂ) :
    D (aeval u P) = ∑ s ∈ P.vars, aeval u (pderiv s P) * D (u s) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, Derivation.map_algebraMap D c]
    simp
  | add p q hp hq =>
    let U : Finset σ := p.vars ∪ q.vars
    have hext : ∀ r : MvPolynomial σ ℂ, r.vars ⊆ U →
        ∑ s ∈ r.vars, aeval u (pderiv s r) * D (u s) =
          ∑ s ∈ U, aeval u (pderiv s r) * D (u s) := by
      intro r hr
      refine Finset.sum_subset hr fun s _ hs => ?_
      rw [pderiv_eq_zero_of_notMem_vars hs, map_zero, zero_mul]
    rw [map_add, map_add, hp, hq, hext p Finset.subset_union_left,
      hext q Finset.subset_union_right, hext (p + q) (vars_add_subset p q),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X p j hp =>
    let U : Finset σ := insert j p.vars
    have hext : ∀ r : MvPolynomial σ ℂ, r.vars ⊆ U →
        ∑ s ∈ r.vars, aeval u (pderiv s r) * D (u s) =
          ∑ s ∈ U, aeval u (pderiv s r) * D (u s) := by
      intro r hr
      refine Finset.sum_subset hr fun s _ hs => ?_
      rw [pderiv_eq_zero_of_notMem_vars hs, map_zero, zero_mul]
    have hsub : (p * X j).vars ⊆ U :=
      (vars_mul p (X j)).trans (Finset.union_subset (Finset.subset_insert j _)
        (fun s (hs : s ∈ (X j : MvPolynomial σ ℂ).vars) => by
          rw [vars_X, Finset.mem_singleton] at hs
          subst hs
          exact Finset.mem_insert_self s _))
    rw [map_mul, aeval_X, D.leibniz, smul_eq_mul, smul_eq_mul, hp,
      hext p (Finset.subset_insert j _), hext (p * X j) hsub]
    have hsum : ∑ s ∈ U, aeval u (pderiv s (p * X j)) * D (u s) =
        (∑ s ∈ U, aeval u (X j : MvPolynomial σ ℂ) * (aeval u (pderiv s p) * D (u s))) +
          ∑ s ∈ U, aeval u p * (aeval u (pderiv s (X j : MvPolynomial σ ℂ)) * D (u s)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
      ring
    rw [hsum, ← Finset.mul_sum, aeval_X]
    have hsecond : ∑ s ∈ U, aeval u p * (aeval u (pderiv s (X j : MvPolynomial σ ℂ)) * D (u s)) =
        aeval u p * D (u j) := by
      rw [Finset.sum_eq_single j]
      · rw [pderiv_X_self (R := ℂ), map_one, one_mul]
      · intro s _ hs
        rw [pderiv_X_of_ne (R := ℂ) (Ne.symm hs), map_zero, zero_mul, mul_zero]
      · intro hj
        exact absurd (Finset.mem_insert_self j _) hj
    rw [hsecond]
    ring

private lemma derivation_aeval_fintype {L : Type*} [Field L] [Algebra ℂ L]
    {σ : Type*} [Fintype σ] (D : Derivation ℂ L L) (u : σ → L) (P : MvPolynomial σ ℂ) :
    D (aeval u P) = ∑ s : σ, aeval u (pderiv s P) * D (u s) := by
  classical
  rw [derivation_aeval_mvPoly]
  refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
  rw [pderiv_eq_zero_of_notMem_vars hs, map_zero, zero_mul]

private lemma derivation_eq_zero_of_isIntegral {L : Type*} [Field L] [Algebra ℂ L]
    (D : Derivation ℂ L L) (A : Subalgebra ℂ L) (hDA : ∀ a : A, D (a : L) = 0)
    {α : L} (hα : IsIntegral A α) : D α = 0 := by
  have _ : CharZero L := charZero_of_alg L
  let E : IntermediateField ℂ L := IntermediateField.adjoin ℂ (A : Set L)
  have hDE : ∀ e : E, D (e : L) = 0 := by
    rintro ⟨e, he⟩
    let F : IntermediateField ℂ L :=
      { carrier := {x : L | D x = 0}
        algebraMap_mem' := fun c => Derivation.map_algebraMap D c
        add_mem' := fun {x y} hx hy => by change D (x + y) = 0; rw [map_add, hx, hy, add_zero]
        mul_mem' := fun {x y} hx hy => by
          change D (x * y) = 0
          have hx' : D x = 0 := hx
          have hy' : D y = 0 := hy
          rw [D.leibniz, smul_eq_mul, smul_eq_mul, hx', hy']
          ring
        inv_mem' := fun {x} hx => by
          change D x⁻¹ = 0
          have hx' : D x = 0 := hx
          by_cases hx0 : x = 0
          · simp [hx0]
          · have h1 : D (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx0, Derivation.map_one_eq_zero]
            rw [D.leibniz, smul_eq_mul, smul_eq_mul, hx', mul_zero, add_zero] at h1
            exact (mul_eq_zero.mp h1).resolve_left hx0 }
    have hle : E ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact hDA ⟨x, hx⟩
    exact hle he
  have hαE : IsIntegral E α := by
    rcases hα with ⟨P, hPmon, hPev⟩
    let incl : A →+* E :=
      { toFun := fun a => ⟨a.1, IntermediateField.subset_adjoin ℂ (A : Set L) a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨P.map incl, hPmon.map incl, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hPev
  have _ : CharZero E := charZero_of_alg E
  let μ : Polynomial E := minpoly E α
  have hirr : Irreducible μ := minpoly.irreducible hαE
  have hdne : Polynomial.aeval α (Polynomial.derivative μ) ≠ 0 := by
    intro hd0
    have hdvd : μ ∣ Polynomial.derivative μ := minpoly.dvd E α hd0
    have hunit : IsUnit μ := isUnit_of_dvd_one (hirr.separable.isUnit_of_dvd' dvd_rfl hdvd).dvd
    exact hirr.not_isUnit hunit
  have hpoly : ∀ Q : Polynomial E, D (Polynomial.aeval α Q) =
      Polynomial.aeval α (Polynomial.derivative Q) * D α := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂, Polynomial.derivative_add, map_add, add_mul]
    | monomial m e =>
      rw [Polynomial.aeval_monomial, D.leibniz, smul_eq_mul, smul_eq_mul]
      have he0 : D (algebraMap E L e) = 0 := hDE e
      rw [he0, mul_zero, add_zero, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        map_mul, map_natCast, Derivation.leibniz_pow, smul_eq_mul]
      ring
  have h0 : D (Polynomial.aeval α μ) = 0 := by rw [minpoly.aeval, map_zero]
  rw [hpoly μ] at h0
  exact (mul_eq_zero.mp h0).resolve_left hdne

private lemma card_le_finrank_derivation_of_algIndep {L : Type*} [Field L] [Algebra ℂ L]
    {ι : Type*} [Fintype ι] {v : ι → L} (hv : AlgebraicIndependent ℂ v)
    (hfin : Module.Finite L (Derivation ℂ L L)) :
    Fintype.card ι ≤ Module.finrank L (Derivation ℂ L L) := by
  classical
  have hinj : Function.Injective (aeval v : MvPolynomial ι ℂ →ₐ[ℂ] L) := hv
  have hex : ∀ i : ι, ∃ D : Derivation ℂ L L, ∀ j : ι, D (v j) = if j = i then 1 else 0 := by
    intro i
    let S : Set L := {z | ∃ P Q : MvPolynomial ι ℂ, aeval v Q ≠ 0 ∧ z = aeval v P / aeval v Q}
    let domV : IntermediateField ℂ L :=
      { carrier := S
        algebraMap_mem' := fun c => ⟨C c, 1, by simp, by simp⟩
        add_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
          refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by simp [hQ₁, hQ₂], ?_⟩
          simp only [map_add, map_mul]
          field_simp [hQ₁, hQ₂]
        mul_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
          refine ⟨P₁ * P₂, Q₁ * Q₂, by simp [hQ₁, hQ₂], ?_⟩
          simp only [map_mul]
          exact div_mul_div_comm _ _ _ _
        inv_mem' := by
          rintro _ ⟨P, Q, hQ, rfl⟩
          by_cases hP : aeval v P = 0
          · exact ⟨0, 1, by simp, by simp [hP]⟩
          · exact ⟨Q, P, hP, inv_div _ _⟩ }
    let dP : MvPolynomial ι ℂ → L := fun P => aeval v (pderiv i P)
    let qD : MvPolynomial ι ℂ → MvPolynomial ι ℂ → L := fun P Q =>
      (dP P * aeval v Q - aeval v P * dP Q) / (aeval v Q) ^ 2
    have hwd : ∀ P₁ Q₁ P₂ Q₂ : MvPolynomial ι ℂ,
        aeval v Q₁ ≠ 0 → aeval v Q₂ ≠ 0 →
        aeval v P₁ / aeval v Q₁ = aeval v P₂ / aeval v Q₂ →
        qD P₁ Q₁ = qD P₂ Q₂ := by
      intro P₁ Q₁ P₂ Q₂ hQ₁ hQ₂ heq
      have hmul : aeval v P₁ * aeval v Q₂ = aeval v P₂ * aeval v Q₁ :=
        (div_eq_div_iff hQ₁ hQ₂).mp heq
      have hPQ : P₁ * Q₂ = P₂ * Q₁ := hinj (by simpa [map_mul] using hmul)
      have hd : dP (P₁ * Q₂) = dP (P₂ * Q₁) := congrArg dP hPQ
      have hleib : ∀ A B, dP (A * B) = aeval v A * dP B + aeval v B * dP A := fun A B => by
        simp only [dP, Derivation.leibniz, map_add, smul_eq_mul, map_mul]
      rw [hleib, hleib] at hd
      dsimp only [qD]
      rw [div_eq_div_iff (pow_ne_zero 2 hQ₁) (pow_ne_zero 2 hQ₂)]
      linear_combination
        (aeval v Q₁ * aeval v Q₂) * hd -
        (aeval v Q₁ * dP Q₂ + aeval v Q₂ * dP Q₁) * hmul
    choose pF qF hqF hpqF using fun z : domV => z.2
    let fnV : domV → L := fun z => qD (pF z) (qF z)
    have hfnV : ∀ (z : domV) (P Q : MvPolynomial ι ℂ) (hQ : aeval v Q ≠ 0),
        (z : L) = aeval v P / aeval v Q → fnV z = qD P Q :=
      fun z P Q hQ hz => hwd _ _ _ _ (hqF z) hQ ((hpqF z).symm.trans hz)
    have hleib : ∀ A B, dP (A * B) = aeval v A * dP B + aeval v B * dP A := fun A B => by
      simp only [dP, Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    let s₀ : SubDer L :=
      { dom := domV
        fn := fnV
        map_add' := fun x y => by
          have hQ : aeval v (qF x * qF y) ≠ 0 := by simp [hqF x, hqF y]
          have hxy : ((x + y : domV) : L) =
              aeval v (pF x * qF y + pF y * qF x) / aeval v (qF x * qF y) := by
            change (x : L) + (y : L) = _
            rw [hpqF x, hpqF y, map_add, map_mul, map_mul, map_mul]
            field_simp [hqF x, hqF y]
          rw [hfnV (x + y) _ _ hQ hxy]
          dsimp only [fnV, qD]
          have hdadd : dP (pF x * qF y + pF y * qF x) =
              dP (pF x * qF y) + dP (pF y * qF x) := by simp [dP]
          rw [hdadd, hleib, hleib, hleib, map_add, map_mul, map_mul, map_mul]
          have hx := hqF x
          have hy := hqF y
          field_simp [hx, hy]
          ring
        map_mul' := fun x y => by
          have hQ : aeval v (qF x * qF y) ≠ 0 := by simp [hqF x, hqF y]
          have hxy : ((x * y : domV) : L) =
              aeval v (pF x * pF y) / aeval v (qF x * qF y) := by
            change (x : L) * (y : L) = _
            rw [hpqF x, hpqF y, map_mul, map_mul]
            exact div_mul_div_comm _ _ _ _
          rw [hfnV (x * y) _ _ hQ hxy]
          change _ = (x : L) * fnV y + (y : L) * fnV x
          rw [hpqF x, hpqF y]
          dsimp only [fnV, qD]
          rw [hleib, hleib, map_mul, map_mul]
          have hx := hqF x
          have hy := hqF y
          field_simp [hx, hy]
          ring
        map_alg' := fun c => by
          have h1 : aeval v (1 : MvPolynomial ι ℂ) ≠ 0 := by simp
          rw [hfnV (algebraMap ℂ domV c) (C c) 1 h1 (by simp)]
          simp [qD, dP] }
    rcases subDer_extend_all s₀ with ⟨D, hD⟩
    refine ⟨D, fun j => ?_⟩
    have hmem : v j ∈ domV := ⟨X j, 1, by simp, by simp⟩
    have hj : D (v j) = fnV ⟨v j, hmem⟩ := hD ⟨v j, hmem⟩
    have h1 : aeval v (1 : MvPolynomial ι ℂ) ≠ 0 := by simp
    rw [hj, hfnV ⟨v j, hmem⟩ (X j) 1 h1 (by simp)]
    by_cases hji : j = i
    · subst hji
      simp [qD, dP]
    · have hdx : dP (X j) = 0 := by
        change aeval v (pderiv i (X j)) = 0
        rw [pderiv_X_of_ne hji, map_zero]
      dsimp only [qD]
      rw [hdx]
      simp [dP, hji]
  choose D hD using hex
  let Φ : (ι → L) →ₗ[L] Derivation ℂ L L :=
    { toFun := fun c => ∑ i : ι, c i • D i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
  have hΦinj : Function.Injective Φ := by
    intro c₁ c₂ h
    ext j
    have hj0 : (∑ i : ι, c₁ i • D i) (v j) = (∑ i : ι, c₂ i • D i) (v j) :=
      congrArg (fun E : Derivation ℂ L L => E (v j)) h
    have hsum_app : ∀ c : ι → L, (∑ i : ι, c i • D i) (v j) = ∑ i : ι, c i * (D i) (v j) := by
      intro c
      have h1 : ∀ s : Finset ι, (∑ i ∈ s, c i • D i) (v j) = ∑ i ∈ s, c i * (D i) (v j) := by
        intro s
        refine Finset.induction_on s (by simp) fun a t hat ih => ?_
        rw [Finset.sum_insert hat, Finset.sum_insert hat, Derivation.add_apply,
          Derivation.smul_apply, smul_eq_mul, ih]
      exact h1 Finset.univ
    have hj : (∑ i : ι, c₁ i * (D i) (v j)) = ∑ i : ι, c₂ i * (D i) (v j) := by
      rwa [hsum_app, hsum_app] at hj0
    simp only [hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hj
    exact hj
  have _ : Module.Finite L (Derivation ℂ L L) := hfin
  have hle := LinearMap.finrank_le_finrank_of_injective hΦinj
  simpa [Module.finrank_fintype_fun_eq_card] using hle

private abbrev DegMon (n d : ℕ) :=
  { g : Fin n → Fin (d + 1) // ∑ j : Fin n, (g j).val = d }

private noncomputable def degMonToFinsupp {n d : ℕ} (α : DegMon n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (α.val j).val)

private lemma degMonToFinsupp_apply {n d : ℕ} (α : DegMon n d) (j : Fin n) :
    degMonToFinsupp α j = (α.val j).val := rfl

private lemma degMonToFinsupp_injective {n d : ℕ} :
    Function.Injective (degMonToFinsupp (n := n) (d := d)) := by
  intro α β h
  apply Subtype.ext
  ext j
  exact congrArg (fun f : Fin n →₀ ℕ => f j) h

private lemma degMonToFinsupp_sum {n d : ℕ} (α : DegMon n d) :
    (degMonToFinsupp α).sum (fun _ e => e) = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact α.2

private def specialMon {n d : ℕ} (hd : 1 ≤ d) (k i : Fin n) : DegMon n d :=
  ⟨fun j => ⟨(if j = i then 1 else 0) + (if j = k then d - 1 else 0), by
      split_ifs <;> omega⟩, by
    simp [Finset.sum_add_distrib]
    omega⟩

private lemma specialMon_injective {n d : ℕ} (hd : 1 ≤ d) (k : Fin n) :
    Function.Injective (specialMon hd k) := by
  intro i₁ i₂ h
  have hval : ∀ j, ((specialMon hd k i₁).val j).val = ((specialMon hd k i₂).val j).val :=
    fun j => congrArg (fun α : DegMon n d => (α.val j).val) h
  have h1 := hval i₁
  simp only [specialMon, ite_true] at h1
  by_cases hi : i₁ = i₂
  · exact hi
  · rw [if_neg hi] at h1
    omega

private noncomputable def gradMap {K : Type*} [Field K] {n d : ℕ} (y : Fin n → K) :
    (DegMon n d → K) →ₗ[K] (Fin n → K) where
  toFun v i := ∑ α : DegMon n d,
    ((α.val i).val : K) *
      (∏ j : Fin n, y j ^ ((α.val j).val - if j = i then 1 else 0)) * v α
  map_add' v₁ v₂ := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring

private lemma gradMap_surjective {K : Type*} [Field K] [CharZero K] {n d : ℕ}
    (hd : 1 ≤ d) {y : Fin n → K} {k : Fin n} (hyk : y k ≠ 0) :
    Function.Surjective (gradMap (d := d) y) := by
  classical
  intro target
  have hpow : y k ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hyk
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let cOther : Fin n → K := fun i => target i / y k ^ (d - 1)
  let ck : K :=
    (target k - ∑ l ∈ Finset.univ.erase k,
        ((d - 1 : ℕ) : K) *
          (∏ j : Fin n, y j ^ (((specialMon hd k l).val j).val - if j = k then 1 else 0)) *
          cOther l) /
      ((d : K) * y k ^ (d - 1))
  let cVal : Fin n → K := fun l => if l = k then ck else cOther l
  let v : DegMon n d → K := fun α =>
    if h : ∃ l : Fin n, specialMon hd k l = α then cVal (Classical.choose h) else 0
  have hv_spec : ∀ l : Fin n, v (specialMon hd k l) = cVal l := by
    intro l
    have hex : ∃ m : Fin n, specialMon hd k m = specialMon hd k l := ⟨l, rfl⟩
    have hch : Classical.choose hex = l := specialMon_injective hd k (Classical.choose_spec hex)
    simp [v, hex, hch]
  refine ⟨v, ?_⟩
  ext i
  have hsum : gradMap (d := d) y v i = ∑ l : Fin n,
      (((specialMon hd k l).val i).val : K) *
        (∏ j : Fin n, y j ^ (((specialMon hd k l).val j).val - if j = i then 1 else 0)) *
        cVal l := by
    change ∑ α : DegMon n d, _ = _
    let emb : Fin n ↪ DegMon n d := ⟨specialMon hd k, specialMon_injective hd k⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [emb, Function.Embedding.coeFn_mk]
      rw [hv_spec l]
    · intro α _ hnot
      have hne : ¬ ∃ l : Fin n, specialMon hd k l = α := by
        rintro ⟨l, rfl⟩
        exact hnot (Finset.mem_map.mpr ⟨l, Finset.mem_univ l, rfl⟩)
      have hv0 : v α = 0 := dif_neg hne
      rw [hv0, mul_zero]
  rw [hsum]
  by_cases hik : i = k
  · subst hik
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag_coeff : (((specialMon hd i i).val i).val : K) = (d : K) := by
      have h : ((specialMon hd i i).val i).val = d := by
        change (if i = i then 1 else 0) + (if i = i then d - 1 else 0) = d
        simp only [ite_true]
        omega
      exact_mod_cast h
    have hdiag_prod :
        (∏ j : Fin n, y j ^ (((specialMon hd i i).val j).val - if j = i then 1 else 0)) =
          y i ^ (d - 1) := by
      rw [Finset.prod_eq_single i]
      · have he : ((specialMon hd i i).val i).val - 1 = d - 1 := by simp [specialMon]
        simp [he]
      · intro j _ hji
        simp [specialMon, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hck : cVal i = ck := if_pos rfl
    have hrest : ∀ l ∈ Finset.univ.erase i,
        (((specialMon hd i l).val i).val : K) *
          (∏ j : Fin n, y j ^ (((specialMon hd i l).val j).val - if j = i then 1 else 0)) *
          cVal l =
        ((d - 1 : ℕ) : K) *
          (∏ j : Fin n, y j ^ (((specialMon hd i l).val j).val - if j = i then 1 else 0)) *
          cOther l := by
      intro l hl
      have hli : l ≠ i := Finset.ne_of_mem_erase hl
      have hcl : cVal l = cOther l := if_neg hli
      have hco : ((specialMon hd i l).val i).val = d - 1 := by
        simp [specialMon, Ne.symm hli]
      rw [hcl, hco]
    rw [hdiag_coeff, hdiag_prod, hck, Finset.sum_congr rfl hrest]
    dsimp only [ck]
    rw [mul_div_cancel₀ _ (mul_ne_zero hdK hpow)]
    ring
  · rw [Finset.sum_eq_single i]
    · have hco : ((specialMon hd k i).val i).val = 1 := by simp [specialMon, hik]
      have hpr :
          (∏ j : Fin n, y j ^ (((specialMon hd k i).val j).val - if j = i then 1 else 0)) =
            y k ^ (d - 1) := by
        rw [Finset.prod_eq_single k]
        · have he : ((specialMon hd k i).val k).val - (if k = i then 1 else 0) = d - 1 := by
            simp [specialMon, Ne.symm hik]
          rw [he]
        · intro j _ hjk
          by_cases hji : j = i
          · subst hji
            simp [specialMon, hik]
          · simp [specialMon, hji, hjk]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      have hci : cVal i = cOther i := if_neg hik
      rw [hco, hpr, hci, Nat.cast_one, one_mul]
      exact mul_div_cancel₀ (target i) hpow
    · intro l _ hli
      have hco : ((specialMon hd k l).val i).val = 0 := by
        simp [specialMon, Ne.symm hli, hik]
      simp [hco]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

private abbrev IncVar (n d : ℕ) := DegMon n d ⊕ (Fin n ⊕ Fin n)
private abbrev IncRing (n d : ℕ) := MvPolynomial (IncVar n d) ℂ

private noncomputable def incX {n : ℕ} (d : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ)
    (j : Fin n) : IncRing n d :=
  ∑ i : Fin n,
    rename (fun t : Fin n => (Sum.inr (Sum.inl t) : IncVar n d)) (pderiv j (f i)) *
      X (Sum.inr (Sum.inr i))

private noncomputable def incY {n : ℕ} (d : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ)
    (i : Fin n) : IncRing n d :=
  rename (fun t : Fin n => (Sum.inr (Sum.inl t) : IncVar n d)) (f i) +
    ∑ α : DegMon n d,
      C ((α.val i).val : ℂ) * X (Sum.inl α) *
        ∏ j : Fin n,
          X (Sum.inr (Sum.inr j) : IncVar n d) ^ ((α.val j).val - if j = i then 1 else 0)

private noncomputable def incIdeal {n : ℕ} (d : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ) :
    Ideal (IncRing n d) :=
  Ideal.span (Set.range (incX d f) ∪ Set.range (incY d f))

private lemma finrank_derivation_inc_le {n d : ℕ} (hd : 1 ≤ d)
    {f : Fin n → MvPolynomial (Fin n) ℂ}
    (hint : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range f)) (MvPolynomial (Fin n) ℂ))
    (P : Ideal (IncRing n d)) [hPp : P.IsPrime]
    (hIP : incIdeal d f ≤ P) {k : Fin n}
    (hyk : X (Sum.inr (Sum.inr k) : IncVar n d) ∉ P) :
    let Q := IncRing n d ⧸ P
    let K := FractionRing Q
    Module.Finite K (Derivation ℂ K K) ∧
      Module.finrank K (Derivation ℂ K K) ≤ Fintype.card (DegMon n d) := by
  classical
  intro Q K
  let πQ : IncRing n d →ₐ[ℂ] Q := Ideal.Quotient.mkₐ ℂ P
  let ιK : Q →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ Q K
  let π : IncRing n d →ₐ[ℂ] K := ιK.comp πQ
  have hπ_zero : ∀ G : IncRing n d, G ∈ P → π G = 0 := by
    intro G hG
    change ιK (Ideal.Quotient.mk P G) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
  have hπ_ne : ∀ G : IncRing n d, G ∉ P → π G ≠ 0 := by
    intro G hG h0
    apply hG
    have hq0 : Ideal.Quotient.mk P G = 0 :=
      (IsFractionRing.injective Q K) (h0.trans (map_zero (algebraMap Q K)).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq0
  have _ : CharZero K := charZero_of_alg K
  let xBar : Fin n → K := fun j => π (X (Sum.inr (Sum.inl j)))
  let yBar : Fin n → K := fun i => π (X (Sum.inr (Sum.inr i)))
  let cBar : DegMon n d → K := fun α => π (X (Sum.inl α))
  have hπ_aeval : ∀ G : IncRing n d, π G = aeval (fun v => π (X v)) G := by
    intro G
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun v => by simp) G
  have hπ_renX : ∀ g : MvPolynomial (Fin n) ℂ,
      π (rename (fun t : Fin n => (Sum.inr (Sum.inl t) : IncVar n d)) g) = aeval xBar g := by
    intro g
    rw [hπ_aeval, aeval_rename]
    rfl
  have hevAll_inj : Function.Injective
      ({ toFun := fun (D : Derivation ℂ K K) (v : IncVar n d) => D (π (X v))
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Derivation ℂ K K →ₗ[K] (IncVar n d → K)) := by
    intro D₁ D₂ h
    let D : Derivation ℂ K K := D₁ - D₂
    have hX : ∀ v : IncVar n d, D (π (X v)) = 0 := by
      intro v
      have hv : D₁ (π (X v)) = D₂ (π (X v)) := congrFun h v
      exact sub_eq_zero.mpr hv
    have hG : ∀ G : IncRing n d, D (π G) = 0 := by
      intro G
      induction G using MvPolynomial.induction_on with
      | C c =>
        have hc : π (C c) = algebraMap ℂ K c := π.commutes c
        rw [hc, Derivation.map_algebraMap D c]
      | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
      | mul_X p v hp =>
        rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, hp, hX v]
        ring
    have hQ : ∀ q : Q, D (algebraMap Q K q) = 0 := by
      intro q
      rcases Ideal.Quotient.mk_surjective q with ⟨G, rfl⟩
      exact hG G
    have hK : ∀ z : K, D z = 0 := by
      intro z
      rcases IsFractionRing.div_surjective (A := Q) z with ⟨a, b, hb, rfl⟩
      have hb0 : (algebraMap Q K b) ≠ 0 := by
        intro h0
        apply nonZeroDivisors.ne_zero hb
        exact IsFractionRing.injective Q K (h0.trans (map_zero _).symm)
      have hmul : D ((algebraMap Q K a / algebraMap Q K b) * algebraMap Q K b) = 0 := by
        rw [div_mul_cancel₀ _ hb0]
        exact hQ a
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, hQ b, mul_zero, zero_add] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hb0
    ext z
    exact sub_eq_zero.mp (hK z)
  have hfinV : Module.Finite K (Derivation ℂ K K) :=
    Module.Finite.of_injective _ hevAll_inj
  let J : Matrix (Fin n) (Fin n) K := fun i j => aeval xBar (pderiv j (f i))
  let jacMap : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin J
  let jacTr : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin J.transpose
  let r : ℕ := Module.finrank K (LinearMap.range jacMap)
  have hr_le : r ≤ n := by
    have h := Submodule.finrank_le (LinearMap.range jacMap)
    simpa [Module.finrank_fintype_fun_eq_card] using h
  have hr_tr : Module.finrank K (LinearMap.range jacTr) = r := by
    change J.transpose.rank = J.rank
    exact Matrix.rank_transpose J
  have hker_tr : Module.finrank K (LinearMap.ker jacTr) = n - r := by
    have h := LinearMap.finrank_range_add_finrank_ker jacTr
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr_tr] at h
    omega
  have hker_grad : Module.finrank K (LinearMap.ker (gradMap (d := d) yBar)) =
      Fintype.card (DegMon n d) - n := by
    have hsurj : Function.Surjective (gradMap (d := d) yBar) :=
      gradMap_surjective hd (hπ_ne _ hyk)
    have hrg : Module.finrank K (LinearMap.range (gradMap (d := d) yBar)) = n := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    have h := LinearMap.finrank_range_add_finrank_ker (gradMap (d := d) yBar)
    rw [Module.finrank_fintype_fun_eq_card, hrg] at h
    omega
  have hn_le_M : n ≤ Fintype.card (DegMon n d) := by
    have h := LinearMap.finrank_range_add_finrank_ker (gradMap (d := d) yBar)
    have hsurj : Function.Surjective (gradMap (d := d) yBar) :=
      gradMap_surjective hd (hπ_ne _ hyk)
    rw [Module.finrank_fintype_fun_eq_card, LinearMap.range_eq_top.mpr hsurj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  -- Step 1: map D ↦ (D(f_i(xBar)))_i ∈ range jacMap
  have hDf_mem : ∀ D : Derivation ℂ K K,
      (fun i : Fin n => D (aeval xBar (f i))) ∈ LinearMap.range jacMap := by
    intro D
    refine ⟨fun j => D (xBar j), ?_⟩
    ext i
    change ∑ j : Fin n, aeval xBar (pderiv j (f i)) * D (xBar j) = D (aeval xBar (f i))
    exact (derivation_aeval_fintype D xBar (f i)).symm
  let ψ₁ : Derivation ℂ K K →ₗ[K] LinearMap.range jacMap :=
    { toFun := fun D => ⟨fun i => D (aeval xBar (f i)), hDf_mem D⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let V₁ := LinearMap.ker ψ₁
  have hV₁_x : ∀ D : Derivation ℂ K K, D ∈ V₁ → ∀ j : Fin n, D (xBar j) = 0 := by
    intro D hD j
    have hDf : ∀ i : Fin n, D (aeval xBar (f i)) = 0 := fun i =>
      congrFun (congrArg Subtype.val hD) i
    let A₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ) := Algebra.adjoin ℂ (Set.range f)
    let AK : Subalgebra ℂ K := A₀.map (aeval xBar)
    have hDg : ∀ g ∈ A₀, D (aeval xBar g) = 0 := by
      intro g hg
      refine Algebra.adjoin_induction (fun u hu => ?_)
        (fun c => by rw [algebraMap_eq, aeval_C]; exact Derivation.map_algebraMap D c)
        (fun u₁ u₂ _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂, add_zero])
        (fun u₁ u₂ _ _ h₁ h₂ => by
          rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, h₁, h₂]
          ring) hg
      rcases hu with ⟨i, rfl⟩
      exact hDf i
    have hDAK : ∀ a : AK, D (a : K) = 0 := by
      rintro ⟨_, g, hg, rfl⟩
      exact hDg g hg
    have hxint : IsIntegral AK (xBar j) := by
      rcases hint.isIntegral (X j) with ⟨R, hRmon, hRev⟩
      let mHom : A₀ →+* AK :=
        { toFun := fun a => ⟨aeval xBar a.1, ⟨a.1, a.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1) }
      refine ⟨R.map mHom, hRmon.map mHom, ?_⟩
      rw [Polynomial.eval₂_map]
      have heq : Polynomial.eval₂ ((algebraMap AK K).comp mHom) (xBar j) R =
          aeval xBar (Polynomial.eval₂ (algebraMap A₀ (MvPolynomial (Fin n) ℂ)) (X j) R) := by
        have hh := (Polynomial.hom_eval₂ R (algebraMap A₀ (MvPolynomial (Fin n) ℂ))
          (aeval xBar).toRingHom (X j)).symm
        have hcomp : ((aeval xBar).toRingHom.comp (algebraMap A₀ (MvPolynomial (Fin n) ℂ))) =
            (algebraMap AK K).comp mHom := rfl
        have hxj : (aeval xBar).toRingHom (X j : MvPolynomial (Fin n) ℂ) = xBar j :=
          aeval_X xBar j
        rw [hcomp, hxj] at hh
        exact hh
      rw [heq, hRev, map_zero]
    exact derivation_eq_zero_of_isIntegral D AK hDAK hxint
  -- Step 2: map D ∈ V₁ ↦ (D(yBar_i))_i ∈ ker jacTr
  have hDy_mem : ∀ d₁ : V₁, (fun i : Fin n => d₁.1 (yBar i)) ∈ LinearMap.ker jacTr := by
    rintro ⟨D, hD⟩
    have hx0 : ∀ j, D (xBar j) = 0 := hV₁_x D hD
    ext j
    change ∑ i : Fin n, aeval xBar (pderiv j (f i)) * D (yBar i) = 0
    have hP0 : π (incX d f j) = 0 := hπ_zero _ (hIP (Ideal.subset_span (Or.inl ⟨j, rfl⟩)))
    have hDP : D (π (incX d f j)) = 0 := by rw [hP0, map_zero]
    have hπX : π (incX d f j) = ∑ i : Fin n, aeval xBar (pderiv j (f i)) * yBar i := by
      simp only [incX, map_sum, map_mul, hπ_renX]
      rfl
    rw [hπX, map_sum] at hDP
    have hterms : ∀ i : Fin n,
        D (aeval xBar (pderiv j (f i)) * yBar i) =
          aeval xBar (pderiv j (f i)) * D (yBar i) := by
      intro i
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      have hdg : D (aeval xBar (pderiv j (f i))) = 0 := by
        rw [derivation_aeval_fintype]
        simp [hx0]
      rw [hdg]
      ring
    simpa [hterms] using hDP
  let ψ₂ : V₁ →ₗ[K] LinearMap.ker jacTr :=
    { toFun := fun d₁ => ⟨fun i => d₁.1 (yBar i), hDy_mem d₁⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let V₂ := LinearMap.ker ψ₂
  -- Step 3: map D ∈ V₂ ↦ (D(cBar_α))_α ∈ ker (gradMap yBar), injective
  have hDc_mem : ∀ d₂ : V₂,
      (fun α : DegMon n d => d₂.1.1 (cBar α)) ∈ LinearMap.ker (gradMap (d := d) yBar) := by
    rintro ⟨⟨D, hD₁⟩, hD₂⟩
    have hx0 : ∀ j, D (xBar j) = 0 := hV₁_x D hD₁
    have hy0 : ∀ i, D (yBar i) = 0 := fun i => congrFun (congrArg Subtype.val hD₂) i
    have hprod0 : ∀ e : Fin n → ℕ, D (∏ j : Fin n, yBar j ^ e j) = 0 := by
      intro e
      let g : MvPolynomial (Fin n) ℂ := ∏ j : Fin n, X j ^ e j
      have hge : aeval yBar g = ∏ j : Fin n, yBar j ^ e j := by simp [g]
      rw [← hge, derivation_aeval_fintype]
      simp [hy0]
    ext i
    change ∑ α : DegMon n d, ((α.val i).val : K) *
      (∏ j : Fin n, yBar j ^ ((α.val j).val - if j = i then 1 else 0)) * D (cBar α) = 0
    have hQ0 : π (incY d f i) = 0 := hπ_zero _ (hIP (Ideal.subset_span (Or.inr ⟨i, rfl⟩)))
    have hDQ : D (π (incY d f i)) = 0 := by rw [hQ0, map_zero]
    have hπY : π (incY d f i) = aeval xBar (f i) + ∑ α : DegMon n d,
        π (C ((α.val i).val : ℂ)) * cBar α *
          ∏ j : Fin n, yBar j ^ ((α.val j).val - if j = i then 1 else 0) := by
      simp only [incY, map_add, map_sum, map_mul, map_prod, map_pow, hπ_renX]
      rfl
    have hdf0 : D (aeval xBar (f i)) = 0 := by
      rw [derivation_aeval_fintype]
      simp [hx0]
    rw [hπY, map_add, hdf0, zero_add, map_sum] at hDQ
    have hterm : ∀ α : DegMon n d,
        D (π (C ((α.val i).val : ℂ)) * cBar α *
            ∏ j : Fin n, yBar j ^ ((α.val j).val - if j = i then 1 else 0)) =
          ((α.val i).val : K) *
            (∏ j : Fin n, yBar j ^ ((α.val j).val - if j = i then 1 else 0)) * D (cBar α) := by
      intro α
      have hc : π (C ((α.val i).val : ℂ)) = ((α.val i).val : K) := by
        rw [← algebraMap_eq, AlgHom.commutes, map_natCast]
      have hDn : D ((α.val i).val : K) = 0 := by
        rw [← map_natCast (algebraMap ℂ K)]
        exact Derivation.map_algebraMap D _
      rw [hc, D.leibniz, smul_eq_mul, smul_eq_mul, hprod0, mul_zero, zero_add,
        D.leibniz, smul_eq_mul, smul_eq_mul, hDn, mul_zero, add_zero]
      ring
    have hsum_eq : (∑ α : DegMon n d,
        D (π (C ((α.val i).val : ℂ)) * cBar α *
            ∏ j : Fin n, yBar j ^ ((α.val j).val - if j = i then 1 else 0))) =
        ∑ α : DegMon n d, ((α.val i).val : K) *
          (∏ j : Fin n, yBar j ^ ((α.val j).val - if j = i then 1 else 0)) * D (cBar α) :=
      Finset.sum_congr rfl fun α _ => hterm α
    exact hsum_eq.symm.trans hDQ
  let ψ₃ : V₂ →ₗ[K] LinearMap.ker (gradMap (d := d) yBar) :=
    { toFun := fun d₂ => ⟨fun α => d₂.1.1 (cBar α), hDc_mem d₂⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hψ₃_inj : Function.Injective ψ₃ := by
    rintro ⟨⟨D₁, hD₁₁⟩, hD₁₂⟩ ⟨⟨D₂, hD₂₁⟩, hD₂₂⟩ h
    apply Subtype.ext
    apply Subtype.ext
    apply hevAll_inj
    ext v
    rcases v with α | (j | i)
    · exact congrFun (congrArg Subtype.val h) α
    · change D₁ (xBar j) = D₂ (xBar j)
      rw [hV₁_x D₁ hD₁₁ j, hV₁_x D₂ hD₂₁ j]
    · change D₁ (yBar i) = D₂ (yBar i)
      have h1 : D₁ (yBar i) = 0 := congrFun (congrArg Subtype.val hD₁₂) i
      have h2 : D₂ (yBar i) = 0 := congrFun (congrArg Subtype.val hD₂₂) i
      rw [h1, h2]
  have h3 := finrank_three_step ψ₁ ψ₂ ψ₃ hψ₃_inj
  have hr_eq : Module.finrank K (LinearMap.range jacMap) = r := rfl
  rw [hr_eq, hker_tr, hker_grad] at h3
  exact ⟨hfinV, by omega⟩

private noncomputable def polyEmbed {n d : ℕ} (v : Fin n ⊕ Fin n)
    (G : Polynomial (MvPolynomial (DegMon n d) ℂ)) : IncRing n d :=
  Polynomial.eval₂ (rename (Sum.inl : DegMon n d → IncVar n d)).toRingHom (X (Sum.inr v)) G

private lemma eval_polyEmbed {n d : ℕ} (v : Fin n ⊕ Fin n)
    (G : Polynomial (MvPolynomial (DegMon n d) ℂ))
    (c : DegMon n d → ℂ) (z : Fin n ⊕ Fin n → ℂ) :
    eval (Sum.elim c z) (polyEmbed v G) = Polynomial.eval (z v) (G.map (eval c)) := by
  rw [polyEmbed, Polynomial.eval_map, Polynomial.hom_eval₂]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => by simp) (fun α => by simp)
  · simp

private lemma exists_elim_poly {n d : ℕ} (hd : 1 ≤ d)
    {f : Fin n → MvPolynomial (Fin n) ℂ}
    (hint : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range f)) (MvPolynomial (Fin n) ℂ))
    (P : Ideal (IncRing n d)) [P.IsPrime]
    (hIP : incIdeal d f ≤ P) {k : Fin n}
    (hyk : X (Sum.inr (Sum.inr k) : IncVar n d) ∉ P) :
    ∃ H : MvPolynomial (DegMon n d) ℂ, H ≠ 0 ∧
      (rename (Sum.inl : DegMon n d → IncVar n d) H ∈ P ∨
        ∀ v : Fin n ⊕ Fin n,
          ∃ G : Polynomial (MvPolynomial (DegMon n d) ℂ),
            G.leadingCoeff ∣ H ∧ polyEmbed v G ∈ P) := by
  classical
  let Q := IncRing n d ⧸ P
  let K := FractionRing Q
  rcases finrank_derivation_inc_le hd hint P hIP hyk with ⟨hfinD, hrankD⟩
  let π : IncRing n d →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ Q K).comp (Ideal.Quotient.mkₐ ℂ P)
  have hmem_of_π : ∀ F : IncRing n d, π F = 0 → F ∈ P := by
    intro F h0
    have hq : Ideal.Quotient.mk P F = 0 :=
      (IsFractionRing.injective Q K) (h0.trans (map_zero (algebraMap Q K)).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  let cBar : DegMon n d → K := fun α => π (X (Sum.inl α))
  by_cases hci : AlgebraicIndependent ℂ cBar
  · have hexG : ∀ v : Fin n ⊕ Fin n,
        ∃ G : Polynomial (MvPolynomial (DegMon n d) ℂ),
          G ≠ 0 ∧ polyEmbed v G ∈ P := by
      intro v
      let w : Option (DegMon n d) → K := fun o =>
        Option.casesOn o (π (X (Sum.inr v))) cBar
      have hnw : ¬ AlgebraicIndependent ℂ w := by
        intro hw
        have hle := card_le_finrank_derivation_of_algIndep hw hfinD
        rw [Fintype.card_option] at hle
        exact Nat.not_succ_le_self _ (hle.trans hrankD)
      rw [AlgebraicIndependent, Function.not_injective_iff] at hnw
      rcases hnw with ⟨F₁, F₂, hFeq, hFne⟩
      let F : MvPolynomial (Option (DegMon n d)) ℂ := F₁ - F₂
      have hF0 : F ≠ 0 := sub_ne_zero.mpr hFne
      have hFev : aeval w F = 0 := by simp [F, map_sub, hFeq]
      let G : Polynomial (MvPolynomial (DegMon n d) ℂ) :=
        (optionEquivLeft ℂ (DegMon n d)) F
      have hG0 : G ≠ 0 := fun h => hF0 ((optionEquivLeft ℂ (DegMon n d)).injective
        (h.trans (map_zero _).symm))
      refine ⟨G, hG0, hmem_of_π _ ?_⟩
      have hπ_aeval : ∀ E : IncRing n d, π E = aeval (fun u => π (X u)) E :=
        fun E => AlgHom.congr_fun (MvPolynomial.algHom_ext fun u => by simp) E
      have heq : π (polyEmbed v ((optionEquivLeft ℂ (DegMon n d)) F)) = aeval w F := by
        induction F using MvPolynomial.induction_on with
        | C r =>
          rw [← algebraMap_eq, AlgEquiv.commutes, (aeval w).commutes]
          have hC : (algebraMap ℂ (Polynomial (MvPolynomial (DegMon n d) ℂ))) r =
              Polynomial.C (algebraMap ℂ (MvPolynomial (DegMon n d) ℂ) r) := rfl
          rw [hC, polyEmbed, Polynomial.eval₂_C]
          change π ((rename Sum.inl) (algebraMap ℂ _ r)) = algebraMap ℂ K r
          rw [(rename Sum.inl).commutes, π.commutes]
        | add F₁ F₂ h₁ h₂ =>
          have hpe : polyEmbed v ((optionEquivLeft ℂ (DegMon n d)) (F₁ + F₂)) =
              polyEmbed v ((optionEquivLeft ℂ (DegMon n d)) F₁) +
                polyEmbed v ((optionEquivLeft ℂ (DegMon n d)) F₂) := by
            simp only [map_add, polyEmbed, Polynomial.eval₂_add]
          rw [hpe, map_add, map_add, h₁, h₂]
        | mul_X F₁ o h₁ =>
          have hpe : polyEmbed v ((optionEquivLeft ℂ (DegMon n d)) (F₁ * X o)) =
              polyEmbed v ((optionEquivLeft ℂ (DegMon n d)) F₁) *
                polyEmbed v ((optionEquivLeft ℂ (DegMon n d)) (X o)) := by
            simp only [map_mul, polyEmbed, Polynomial.eval₂_mul]
          rw [hpe, map_mul, map_mul, h₁]
          congr 1
          rcases o with _ | α
          · simp [optionEquivLeft_X_none, polyEmbed, w]
          · simp [optionEquivLeft_X_some, polyEmbed, w, cBar]
      change π (polyEmbed v ((optionEquivLeft ℂ (DegMon n d)) F)) = 0
      rw [heq]
      exact hFev

    choose G hG0 hGP using hexG
    let H : MvPolynomial (DegMon n d) ℂ := ∏ v : Fin n ⊕ Fin n, (G v).leadingCoeff
    have hH0 : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ =>
      Polynomial.leadingCoeff_ne_zero.mpr (hG0 v)
    refine ⟨H, hH0, Or.inr fun v => ⟨G v, Finset.dvd_prod_of_mem _ (Finset.mem_univ v), hGP v⟩⟩
  · rw [AlgebraicIndependent, Function.not_injective_iff] at hci
    rcases hci with ⟨H₁, H₂, hHeq, hHne⟩
    refine ⟨H₁ - H₂, sub_ne_zero.mpr hHne, Or.inl (hmem_of_π _ ?_)⟩
    have hren : π (rename Sum.inl (H₁ - H₂)) = aeval cBar (H₁ - H₂) := by
      have hπa : ∀ E : IncRing n d, π E = aeval (fun u => π (X u)) E :=
        fun E => AlgHom.congr_fun (MvPolynomial.algHom_ext fun u => by simp) E
      rw [hπa, aeval_rename]
      rfl
    rw [hren, map_sub, hHeq, sub_self]

private lemma exists_eval_ne_zero_fin :
    ∀ (m : ℕ) {H : MvPolynomial (Fin m) ℂ}, H ≠ 0 → ∃ c : Fin m → ℂ, eval c H ≠ 0
  | 0, H, hH => by
    refine ⟨0, ?_⟩
    have hEq : H = C (eval 0 H) := by
      ext e
      have he : e = 0 := Subsingleton.elim e 0
      subst he
      rw [coeff_C, if_pos rfl, eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
      · intro h0; simp [notMem_support_iff.mp h0]
    intro h0
    apply hH
    rw [hEq, h0, map_zero]
  | m + 1, H, hH => by
    let P : Polynomial (MvPolynomial (Fin m) ℂ) := finSuccEquiv ℂ m H
    have hP0 : P ≠ 0 := fun h => hH ((finSuccEquiv ℂ m).injective (h.trans (map_zero _).symm))
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    rcases exists_eval_ne_zero_fin m hlc with ⟨c', hc'⟩
    let Q : Polynomial ℂ := P.map (eval c')
    have hQ0 : Q ≠ 0 := fun h => by
      have : Q.coeff P.natDegree = 0 := by rw [h, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map] at this
      exact hc' this
    have hfin : (Q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℂ, c₀ ∉ (Q.roots.toFinset : Set ℂ) :=
      Infinite.exists_notMem_finset Q.roots.toFinset
    have hQev : Q.eval c₀ ≠ 0 := by
      intro h0
      apply hc₀
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ0).mpr h0)
    refine ⟨Fin.cons c₀ c', ?_⟩
    have hev : eval (Fin.cons c₀ c') H = Q.eval c₀ := by
      rw [eval_eq_eval_mv_eval']
    rw [hev]
    exact hQev

private lemma exists_eval_ne_zero_fintype {σ : Type*} [Fintype σ]
    {H : MvPolynomial σ ℂ} (hH : H ≠ 0) :
    ∃ c : σ → ℂ, eval c H ≠ 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let H' : MvPolynomial (Fin (Fintype.card σ)) ℂ := rename e H
  have hH' : H' ≠ 0 := fun h => hH ((renameEquiv ℂ e).injective (h.trans (map_zero _).symm))
  rcases exists_eval_ne_zero_fin (Fintype.card σ) hH' with ⟨c', hc'⟩
  refine ⟨c' ∘ e, ?_⟩
  simpa [H', eval_rename] using hc'

private noncomputable def buildPoly {n d : ℕ} (c : DegMon n d → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ α : DegMon n d, C (c α) * monomial (degMonToFinsupp α) 1

private lemma hasMinTotalDegree_buildPoly {n d : ℕ} (c : DegMon n d → ℂ)
    {α₀ : DegMon n d} (hc₀ : c α₀ ≠ 0) :
    HasMinTotalDegree (buildPoly c) d := by
  classical
  refine ⟨?_, ?_⟩
  · intro h0
    have hcoeff : coeff (degMonToFinsupp α₀) (buildPoly c) = 0 := by rw [h0, coeff_zero]
    rw [buildPoly, coeff_sum] at hcoeff
    rw [Finset.sum_eq_single α₀] at hcoeff
    · simp only [coeff_C_mul, coeff_monomial, ite_true, mul_one] at hcoeff
      exact hc₀ hcoeff
    · intro α _ hα
      have hne : degMonToFinsupp α ≠ degMonToFinsupp α₀ := fun h => hα (degMonToFinsupp_injective h)
      simp [coeff_C_mul, coeff_monomial, hne]
    · intro h
      exact absurd (Finset.mem_univ α₀) h
  · intro m hm
    rw [mem_support_iff, buildPoly, coeff_sum] at hm
    obtain ⟨α, _, hα⟩ : ∃ α ∈ (Finset.univ : Finset (DegMon n d)),
        coeff m (C (c α) * monomial (degMonToFinsupp α) 1) ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero hm
    simp only [coeff_C_mul, coeff_monomial] at hα
    by_cases hmeq : degMonToFinsupp α = m
    · rw [← hmeq, degMonToFinsupp_sum]
    · simp [hmeq] at hα

private lemma eval_pderiv_buildPoly {n d : ℕ} (c : DegMon n d → ℂ) (i : Fin n) (y : Fin n → ℂ) :
    eval y (pderiv i (buildPoly c)) =
      ∑ α : DegMon n d,
        ((α.val i).val : ℂ) * c α *
          ∏ j : Fin n, y j ^ ((α.val j).val - if j = i then 1 else 0) := by
  classical
  simp only [buildPoly, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero,
    pderiv_monomial, map_mul, eval_C, eval_monomial]
  have hai : degMonToFinsupp α i = (α.val i).val := rfl
  rw [hai]
  have hprod : ((degMonToFinsupp α - Finsupp.single i 1).prod fun j e => y j ^ e) =
      ∏ j : Fin n, y j ^ ((α.val j).val - if j = i then 1 else 0) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    rw [Finsupp.tsub_apply, degMonToFinsupp_apply, Finsupp.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Ne.symm hji, hji]
  rw [hprod]
  ring

private lemma pderiv_rename_of_injective {σ τ : Type*} (ι : σ → τ) (hι : Function.Injective ι)
    (g : MvPolynomial σ ℂ) (v : τ) [Decidable (∃ s : σ, ι s = v)] :
    pderiv v (rename ι g) =
      if h : ∃ s : σ, ι s = v then rename ι (pderiv (Classical.choose h) g) else 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [algHom_C, Derivation.map_algebraMap]
    split_ifs with h
    · rw [pderiv_C, map_zero]
    · rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    split_ifs with h
    · rw [map_add, map_add]
    · simp
  | mul_X p s hp =>
    rw [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    by_cases h : ∃ t : σ, ι t = v
    · rw [dif_pos h, dif_pos h, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
        map_mul, map_mul, rename_X]
      have hspec : ι (Classical.choose h) = v := Classical.choose_spec h
      by_cases hst : s = Classical.choose h
      · subst hst
        simp [hspec]
      · have hne : ι s ≠ v := fun he => hst (hι (he.trans hspec.symm))
        rw [pderiv_X_of_ne hst, pderiv_X_of_ne hne]; simp
    · rw [dif_neg h, dif_neg h]
      have hne : v ≠ ι s := fun he => h ⟨s, he.symm⟩
      rw [pderiv_X_of_ne (Ne.symm hne)]; simp

private lemma crit_imp_eval_inc {n d : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}
    {c : DegMon n d → ℂ} {z : Fin n ⊕ Fin n → ℂ}
    (hz : IsCriticalPoint (deformedPotential f (buildPoly c)) z) :
    (∀ j : Fin n, eval (Sum.elim c z) (incX d f j) = 0) ∧
      (∀ i : Fin n, eval (Sum.elim c z) (incY d f i) = 0) := by
  classical
  have hinl : Function.Injective (Sum.inl : Fin n → Fin n ⊕ Fin n) := Sum.inl_injective
  have hinr : Function.Injective (Sum.inr : Fin n → Fin n ⊕ Fin n) := Sum.inr_injective
  have hren_inl_inl : ∀ g : MvPolynomial (Fin n) ℂ, (j : Fin n) →
      pderiv (Sum.inl j) (rename (Sum.inl : Fin n → Fin n ⊕ Fin n) g) =
        rename Sum.inl (pderiv j g) := by
    intro g j
    rw [pderiv_rename_of_injective Sum.inl hinl g (Sum.inl j)]
    have hex : ∃ s : Fin n, (Sum.inl s : Fin n ⊕ Fin n) = Sum.inl j := ⟨j, rfl⟩
    rw [dif_pos hex]
    have hch : Classical.choose hex = j := hinl (Classical.choose_spec hex)
    rw [hch]
  have hren_inr_inl : ∀ g : MvPolynomial (Fin n) ℂ, (j : Fin n) →
      pderiv (Sum.inl j) (rename (Sum.inr : Fin n → Fin n ⊕ Fin n) g) = 0 := by
    intro g j
    rw [pderiv_rename_of_injective Sum.inr hinr g (Sum.inl j), dif_neg]
    rintro ⟨s, hs⟩
    cases hs
  have hren_inl_inr : ∀ g : MvPolynomial (Fin n) ℂ, (i : Fin n) →
      pderiv (Sum.inr i) (rename (Sum.inl : Fin n → Fin n ⊕ Fin n) g) = 0 := by
    intro g i
    rw [pderiv_rename_of_injective Sum.inl hinl g (Sum.inr i), dif_neg]
    rintro ⟨s, hs⟩
    cases hs
  have hren_inr_inr : ∀ g : MvPolynomial (Fin n) ℂ, (i : Fin n) →
      pderiv (Sum.inr i) (rename (Sum.inr : Fin n → Fin n ⊕ Fin n) g) =
        rename Sum.inr (pderiv i g) := by
    intro g i
    rw [pderiv_rename_of_injective Sum.inr hinr g (Sum.inr i)]
    have hex : ∃ s : Fin n, (Sum.inr s : Fin n ⊕ Fin n) = Sum.inr i := ⟨i, rfl⟩
    rw [dif_pos hex]
    have hch : Classical.choose hex = i := hinr (Classical.choose_spec hex)
    rw [hch]
  constructor
  · intro j
    have hzj := hz (Sum.inl j)
    rw [deformedPotential, map_add, map_sum, hren_inr_inl, add_zero, map_sum] at hzj
    rw [incX, map_sum, ← hzj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hX : pderiv (Sum.inl j : Fin n ⊕ Fin n)
        (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 0 :=
      pderiv_X_of_ne (by intro h; cases h)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hX, mul_zero, zero_add, hren_inl_inl,
      map_mul, map_mul, eval_rename, eval_rename, eval_X, eval_X]
    exact mul_comm _ _
  · intro i
    have hzi := hz (Sum.inr i)
    rw [deformedPotential, map_add, map_sum, hren_inr_inr, map_add, map_sum] at hzi
    have hsum : ∑ l : Fin n,
        eval z (pderiv (Sum.inr i) (rename Sum.inl (f l) * X (Sum.inr l))) =
          eval (z ∘ Sum.inl) (f i) := by
      rw [Finset.sum_eq_single i]
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hren_inl_inr, mul_zero, add_zero,
          pderiv_X_self, mul_one, eval_rename]
      · intro l _ hli
        have hne : (Sum.inr l : Fin n ⊕ Fin n) ≠ Sum.inr i := fun h => hli (hinr h)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hren_inl_inr, pderiv_X_of_ne hne]
        simp
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, eval_rename, eval_pderiv_buildPoly] at hzi
    rw [incY, map_add, eval_rename, map_sum, ← hzi]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [map_mul, map_prod, map_pow]

theorem OMA.solution : type_of% @OMA.S_mo_60373.main := by
  classical
  intro n hn f hQ hA d hd
  have hint : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range f)) (MvPolynomial (Fin n) ℂ) :=
    integral_over_adjoin hQ hA
  let Iinc : Ideal (IncRing n d) := incIdeal d f
  have hMPfin : {P ∈ Iinc.minimalPrimes |
      ∃ k : Fin n, X (Sum.inr (Sum.inr k) : IncVar n d) ∉ P}.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (IncRing n d) Iinc).subset
      (fun _ h => h.1)
  let MP : Finset (Ideal (IncRing n d)) := hMPfin.toFinset
  have hexH : ∀ P : MP,
      ∃ H : MvPolynomial (DegMon n d) ℂ, H ≠ 0 ∧
        (rename (Sum.inl : DegMon n d → IncVar n d) H ∈ P.1 ∨
          ∀ v : Fin n ⊕ Fin n,
            ∃ G : Polynomial (MvPolynomial (DegMon n d) ℂ),
              G.leadingCoeff ∣ H ∧ polyEmbed v G ∈ P.1) := by
    rintro ⟨P, hP⟩
    have hP' : P ∈ Iinc.minimalPrimes ∧
        ∃ k : Fin n, X (Sum.inr (Sum.inr k) : IncVar n d) ∉ P := hMPfin.mem_toFinset.mp hP
    have _ : P.IsPrime := hP'.1.1.1
    have hle : Iinc ≤ P := hP'.1.1.2
    rcases hP'.2 with ⟨k, hk⟩
    exact exists_elim_poly hd hint P hle hk
  choose HP hHP_ne hHP_prop using hexH
  let k₀ : Fin n := ⟨0, hn⟩
  let α₀ : DegMon n d := specialMon hd k₀ k₀
  let Htot : MvPolynomial (DegMon n d) ℂ := X α₀ * ∏ P : MP, HP P
  have hHtot_ne : Htot ≠ 0 := mul_ne_zero (X_ne_zero α₀)
    (Finset.prod_ne_zero_iff.mpr fun P _ => hHP_ne P)
  rcases exists_eval_ne_zero_fintype hHtot_ne with ⟨c, hc⟩
  have hc_α₀ : c α₀ ≠ 0 := by
    rw [map_mul, eval_X] at hc
    exact left_ne_zero_of_mul hc
  have hc_HP : ∀ P : MP, eval c (HP P) ≠ 0 := by
    intro P h0
    rw [map_mul, map_prod] at hc
    exact hc (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ P) h0))
  let p : MvPolynomial (Fin n) ℂ := buildPoly c
  refine ⟨p, hasMinTotalDegree_buildPoly c hc_α₀, ?_⟩
  -- Prove the critical set is finite
  let Cset : Set (Fin n ⊕ Fin n → ℂ) := {z | IsCriticalPoint (deformedPotential f p) z}
  have hC0_fin : {z ∈ Cset | ∀ k : Fin n, z (Sum.inr k) = 0}.Finite := by
    let b : Fin n → ℂ := fun i => -eval 0 (pderiv i p)
    let fib : Set (Fin n → ℂ) := {x | ∀ i, eval x (f i) = b i}
    have hfib : fib.Finite := finite_fiber_of_integral hint b
    let emb : (Fin n → ℂ) → (Fin n ⊕ Fin n → ℂ) := fun x => Sum.elim x 0
    refine (hfib.image emb).subset ?_
    rintro z ⟨hzC, hzy⟩
    have hy0 : z ∘ Sum.inr = 0 := funext hzy
    refine ⟨z ∘ Sum.inl, ?_, ?_⟩
    · intro i
      have hYi := (crit_imp_eval_inc hzC).2 i
      rw [incY, map_add, eval_rename] at hYi
      have hfx : eval (Sum.elim c z ∘ fun t => Sum.inr (Sum.inl t)) (f i) =
          eval (z ∘ Sum.inl) (f i) := rfl
      have hdp : eval (Sum.elim c z)
          (∑ α : DegMon n d, C ((α.val i).val : ℂ) * X (Sum.inl α) *
            ∏ j : Fin n,
              X (Sum.inr (Sum.inr j) : IncVar n d) ^ ((α.val j).val - if j = i then 1 else 0)) =
          eval 0 (pderiv i p) := by
        rw [← hy0]
        simp only [p, eval_pderiv_buildPoly, map_sum, map_mul, map_prod, map_pow, eval_C, eval_X]
        rfl
      rw [hfx, hdp] at hYi
      exact eq_neg_of_add_eq_zero_left hYi
    · ext v
      rcases v with j | i
      · rfl
      · exact (hzy i).symm
  have hPbox : ∀ P : MP,
      ∃ S : Set (Fin n ⊕ Fin n → ℂ), S.Finite ∧
        ∀ z : Fin n ⊕ Fin n → ℂ, P.1 ≤ RingHom.ker (eval (Sum.elim c z)) → z ∈ S := by
    intro P
    rcases hHP_prop P with hcase1 | hcase2
    · refine ⟨∅, Set.finite_empty, fun z hz => ?_⟩
      have h0 : eval (Sum.elim c z) (rename Sum.inl (HP P)) = 0 := hz hcase1
      rw [eval_rename] at h0
      exact hc_HP P h0
    · choose G hGdvd hGP using hcase2
      let Q : (Fin n ⊕ Fin n) → Polynomial ℂ := fun v => (G v).map (eval c)
      have hQne : ∀ v, Q v ≠ 0 := by
        intro v h0
        rcases hGdvd v with ⟨R, hR⟩
        have hlc0 : eval c (G v).leadingCoeff = 0 := by
          have : (Q v).coeff (G v).natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
          simpa [Q, Polynomial.coeff_map] using this
        apply hc_HP P
        rw [hR, map_mul, hlc0, zero_mul]
      refine ⟨Set.univ.pi (fun v => ((Q v).roots.toFinset : Set ℂ)),
        Set.Finite.pi (fun v => Finset.finite_toSet _), fun z hz v _ => ?_⟩
      change z v ∈ ((Q v).roots.toFinset : Set ℂ)
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hQne v), Polynomial.IsRoot]
      have h0 : eval (Sum.elim c z) (polyEmbed v (G v)) = 0 := hz (hGP v)
      rwa [eval_polyEmbed] at h0
  choose Sbox hSbox_fin hSbox_mem using hPbox
  have hC1_fin : {z ∈ Cset | ∃ k : Fin n, z (Sum.inr k) ≠ 0}.Finite := by
    have hunion : (⋃ P : MP, Sbox P).Finite := Set.finite_iUnion hSbox_fin
    refine hunion.subset ?_
    rintro z ⟨hzC, k, hzk⟩
    rcases crit_imp_eval_inc hzC with ⟨hX0, hY0⟩
    let J : Ideal (IncRing n d) := RingHom.ker (eval (Sum.elim c z))
    have _ : J.IsPrime := RingHom.ker_isPrime _
    have hIJ : Iinc ≤ J := by
      change incIdeal d f ≤ J
      rw [incIdeal, Ideal.span_le]
      rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · exact hX0 j
      · exact hY0 i
    rcases Ideal.exists_minimalPrimes_le hIJ with ⟨P, hPmin, hPJ⟩
    have hykP : X (Sum.inr (Sum.inr k) : IncVar n d) ∉ P := by
      intro hmem
      have h0 : eval (Sum.elim c z) (X (Sum.inr (Sum.inr k))) = 0 := hPJ hmem
      exact hzk (by simpa using h0)
    have hPMP : P ∈ MP := hMPfin.mem_toFinset.mpr ⟨hPmin, k, hykP⟩
    exact Set.mem_iUnion.mpr ⟨⟨P, hPMP⟩, hSbox_mem ⟨P, hPMP⟩ z hPJ⟩
  have hCfin : Cset.Finite := by
    refine (hC0_fin.union hC1_fin).subset fun z hz => ?_
    by_cases hall : ∀ k : Fin n, z (Sum.inr k) = 0
    · exact Or.inl ⟨hz, hall⟩
    · refine Or.inr ⟨hz, ?_⟩
      by_contra hnone
      exact hall fun k => Classical.not_not.mp fun hk => hnone ⟨k, hk⟩
  intro z hz
  refine ⟨(Cset \ {z})ᶜ, hCfin.sdiff.isClosed.isOpen_compl, ?_, ?_⟩
  · intro hmem
    exact hmem.2 rfl
  · intro w hwU hwC
    by_contra hwz
    exact hwU ⟨hwC, hwz⟩
