import OMAStatements.S_mo_355337

open AlgebraicGeometry CategoryTheory

namespace OMAD

section ProjPts
variable {σ A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem pt_of_hom (F : Type) [Field F] {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m)
    (ψ : HomogeneousLocalization.Away 𝒜 f →+* F) : Nonempty (Spec (.of F) ⟶ Proj 𝒜) :=
  ⟨Spec.map (CommRingCat.ofHom ψ) ≫ (Proj.basicOpenIsoSpec 𝒜 f f_deg hm).inv ≫
    (Proj.basicOpen 𝒜 f).ι⟩

theorem hom_of_pt (F : Type) [Field F] (g : Spec (.of F) ⟶ Proj 𝒜) :
    ∃ (f : A) (m : ℕ) (_ : f ∈ 𝒜 m) (_ : 0 < m),
      Nonempty (HomogeneousLocalization.Away 𝒜 f →+* F) := by
  let x : Proj 𝒜 := g (IsLocalRing.closedPoint F)
  have hx := x.not_irrelevant_le
  obtain ⟨a, ha, hax⟩ := SetLike.not_le_iff_exists.mp hx
  have h0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 a).mp ha
  have : ∃ i, (DirectSum.decompose 𝒜 a i : A) ∉ x.asHomogeneousIdeal := by
    by_contra hc
    push_neg at hc
    exact hax ((x.asHomogeneousIdeal.isHomogeneous.mem_iff).mpr hc)
  obtain ⟨i, hi⟩ := this
  have hipos : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      exfalso; apply hi
      have : (DirectSum.decompose 𝒜 a 0 : A) = 0 := h0
      rw [this]; exact zero_mem _
    · exact h
  set f : A := (DirectSum.decompose 𝒜 a i : A) with hf
  have fdeg : f ∈ 𝒜 i := SetLike.coe_mem _
  refine ⟨f, i, fdeg, hipos, ?_⟩
  have H : Set.range g ⊆ Set.range (Proj.basicOpen 𝒜 f).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have : y = IsLocalRing.closedPoint F := Subsingleton.elim _ _
    subst this
    exact (Proj.mem_basicOpen 𝒜 f x).mpr hi
  let h := IsOpenImmersion.lift (Proj.basicOpen 𝒜 f).ι g H ≫
    (Proj.basicOpenIsoSpec 𝒜 f fdeg hipos).hom
  exact ⟨(Spec.preimage h).hom⟩

end ProjPts

end OMAD


namespace OMAD
open Polynomial

/-- the polynomial square lemma -/
theorem poly_sq_lemma (p : ℚ[X]) (c : ℚ) (h : p ^ 2 = C c * (1 + X ^ 2)) : c = 0 := by
  by_contra hc
  have hdeg : (C c * (1 + X ^ 2 : ℚ[X])).natDegree = 2 := by
    rw [natDegree_C_mul hc]
    rw [add_comm]; rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hp : p.natDegree = 1 := by
    rw [← h, natDegree_pow] at hdeg; omega
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hp.le
  have e : (C a * X + C b) ^ 2 = C (a*a) * X^2 + C (2*a*b) * X + C (b*b) := by
    simp only [C_mul, C_ofNat]; ring
  rw [e] at h
  have h0 := congrArg (fun q => q.coeff 0) h
  have h1 := congrArg (fun q => q.coeff 1) h
  have h2 := congrArg (fun q => q.coeff 2) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one, mul_add] at h0 h1 h2
  norm_num at h0 h1 h2
  rcases h1 with h | h
  · subst h; apply hc; linarith
  · subst h; apply hc; linarith

theorem poly_int_const (p : ℚ[X]) (hp : IsIntegral ℚ p) : p.natDegree = 0 := by
  obtain ⟨m, hm, hmp⟩ := hp
  have hc : m.comp p = 0 := by
    rw [comp]; rw [← hmp]; rfl
  have hd := congrArg natDegree hc
  rw [natDegree_comp, natDegree_zero] at hd
  rcases mul_eq_zero.mp hd with h | h
  · rw [hm.natDegree_eq_zero] at h
    subst h; simp at hc
  · exact h

theorem rf_sq (z : RatFunc ℚ) (c : ℚ)
    (h : z ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) (C c * (1 + X ^ 2))) : c = 0 := by
  have hz : IsIntegral ℚ[X] z := by
    refine ⟨X ^ 2 - C (C c * (1 + X ^ 2)), monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp [eval₂_sub, h]
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  rw [← map_pow] at h
  exact poly_sq_lemma y c (IsFractionRing.injective ℚ[X] (RatFunc ℚ) h)

theorem rf_const (u : RatFunc ℚ) (hu : IsIntegral ℚ u) : ∃ q : ℚ, u = algebraMap ℚ _ q := by
  have hu' : IsIntegral ℚ[X] u := hu.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hu'
  have hy : IsIntegral ℚ y :=
    (isIntegral_algebraMap_iff (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp hu
  have := poly_int_const y hy
  rw [natDegree_eq_zero] at this
  obtain ⟨q, rfl⟩ := this
  exact ⟨q, by rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ)]; rfl⟩

end OMAD

namespace OMAD
open Polynomial

noncomputable abbrev aK : RatFunc ℚ := -(1 + RatFunc.X ^ 2)

theorem aK_eq : aK = algebraMap ℚ[X] (RatFunc ℚ) (C (-1) * (1 + X ^ 2)) := by
  simp [aK, RatFunc.algebraMap_X]

instance factK : Fact (∀ r : RatFunc ℚ, r ^ 2 ≠ aK + 0 * r) := ⟨by
  intro r hr
  rw [zero_mul, add_zero, aK_eq] at hr
  have := rf_sq r (-1) hr
  norm_num at this⟩

abbrev KK := QuadraticAlgebra (RatFunc ℚ) aK 0

instance towerK : @IsScalarTower ℚ (RatFunc ℚ) KK Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := ℚ) (S := RatFunc ℚ) (A := KK) (fun q => by
    rw [eq_ratCast (algebraMap ℚ KK), eq_ratCast (algebraMap ℚ (RatFunc ℚ)), map_ratCast])

theorem one_add_X_sq_ne : (1 + RatFunc.X ^ 2 : RatFunc ℚ) ≠ 0 := by
  intro h
  have : (1 + RatFunc.X ^ 2 : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (C 1 * (1 + X ^ 2)) := by
    simp [RatFunc.algebraMap_X]
  rw [this] at h
  have h2 : (0 : RatFunc ℚ) ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) (C 1 * (1 + X ^ 2)) := by
    rw [h]; ring
  have := rf_sq 0 1 h2
  norm_num at this

theorem KK_const (α : KK) (hα : IsIntegral ℚ α) : ∃ q : ℚ, α = algebraMap ℚ KK q := by
  have hs : IsIntegral ℚ (star α) := by
    have := hα.map (starRingEnd KK).toRatAlgHom
    exact this
  have htr : α + star α = algebraMap (RatFunc ℚ) KK (2 * α.re) := by
    ext <;> simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; ring
  have hn : α * star α = algebraMap (RatFunc ℚ) KK (QuadraticAlgebra.norm α) :=
    (QuadraticAlgebra.algebraMap_norm_eq_mul_star α).symm
  have h1 : IsIntegral ℚ (2 * α.re) := by
    have := hα.add hs
    rw [htr] at this
    exact (isIntegral_algebraMap_iff (algebraMap (RatFunc ℚ) KK).injective).mp this
  have h2 : IsIntegral ℚ (QuadraticAlgebra.norm α) := by
    have := hα.mul hs
    rw [hn] at this
    exact (isIntegral_algebraMap_iff (algebraMap (RatFunc ℚ) KK).injective).mp this
  obtain ⟨q1, hq1⟩ := rf_const _ h1
  obtain ⟨q2, hq2⟩ := rf_const _ h2
  have hre : α.re = algebraMap ℚ (RatFunc ℚ) (q1 / 2) := by
    rw [map_div₀, ← hq1]; simp
  rw [QuadraticAlgebra.norm_def, hre] at hq2
  set c : ℚ := q2 - (q1/2) * (q1/2)
  have hc : (1 + RatFunc.X ^ 2) * α.im ^ 2 = algebraMap ℚ (RatFunc ℚ) c := by
    simp only [c, map_sub, map_mul, ← hq2, aK]; ring
  have him : α.im = 0 := by
    by_contra hne
    have hz : (algebraMap ℚ (RatFunc ℚ) c * α.im⁻¹) ^ 2
        = algebraMap ℚ[X] (RatFunc ℚ) (C c * (1 + X ^ 2)) := by
      rw [← hc]
      simp [RatFunc.algebraMap_X, map_mul]
      field_simp
      rw [show ((c : ℚ) : RatFunc ℚ) = algebraMap ℚ _ c from (eq_ratCast _ c).symm, ← hc]
      ring
    have := rf_sq _ c hz
    rw [this, map_zero] at hc
    rcases mul_eq_zero.mp hc with h | h
    · exact one_add_X_sq_ne h
    · exact hne (pow_eq_zero_iff (by norm_num) |>.mp h)
  refine ⟨q1 / 2, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) KK, ← hre]
  ext <;> simp [him]

end OMAD

namespace OMAD
open Polynomial

instance essPR : Algebra.EssFiniteType ℚ[X] (RatFunc ℚ) :=
  Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors ℚ[X])
instance essR : Algebra.EssFiniteType ℚ (RatFunc ℚ) := Algebra.EssFiniteType.comp ℚ ℚ[X] (RatFunc ℚ)
instance essK : Algebra.EssFiniteType ℚ KK := Algebra.EssFiniteType.comp ℚ (RatFunc ℚ) KK

theorem trdeg_R : Algebra.trdeg ℚ (RatFunc ℚ) = 1 := by
  have : Algebra.IsAlgebraic ℚ[X] (RatFunc ℚ) := IsLocalization.isAlgebraic (S := RatFunc ℚ) (M := nonZeroDivisors ℚ[X])
  have : FaithfulSMul ℚ[X] (RatFunc ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective ℚ[X] (RatFunc ℚ))
  rw [← trdeg_add_eq ℚ ℚ[X] (A := RatFunc ℚ), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]

theorem trdeg_K : Algebra.trdeg ℚ KK = 1 := by
  have : Algebra.IsAlgebraic (RatFunc ℚ) KK := Algebra.IsAlgebraic.of_finite _ _
  rw [← trdeg_add_eq ℚ (RatFunc ℚ) (A := KK), trdeg_R, trdeg_eq_zero, add_zero]

open OMA.S_mo_355337 in
theorem place_aux {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (P : PlaceOverQ K L) (x y : K) (h : x ^ 2 + y ^ 2 + 1 = 0) (hx : x ∉ P.V) :
    ∃ c : L, c ^ 2 + 1 = 0 := by
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ P.V.zero_mem)
  have hxi : x⁻¹ ∈ P.V := (P.V.mem_or_inv_mem x).resolve_left hx
  have hP0 : P.toRingHom ⟨x⁻¹, hxi⟩ = 0 := P.map_inv_zero x hx
  by_cases hy : y * x⁻¹ ∈ P.V
  · have e : (⟨y * x⁻¹, hy⟩ : P.V) ^ 2 + 1 + (⟨x⁻¹, hxi⟩ : P.V) ^ 2 = 0 := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, AddMemClass.coe_add, OneMemClass.coe_one,
        ZeroMemClass.coe_zero]
      field_simp
      linear_combination h
    have := congrArg P.toRingHom e
    simp only [map_add, map_pow, map_one, map_zero, hP0] at this
    exact ⟨_, by linear_combination this⟩
  · have ht : (y * x⁻¹)⁻¹ ∈ P.V := (P.V.mem_or_inv_mem _).resolve_left hy
    have hy0 : y ≠ 0 := by
      rintro rfl; simp at hy
    have hyi : y⁻¹ ∈ P.V := by
      have : y⁻¹ = x⁻¹ * (y * x⁻¹)⁻¹ := by field_simp
      rw [this]; exact P.V.mul_mem _ _ hxi ht
    have hP1 : P.toRingHom ⟨y⁻¹, hyi⟩ = 0 := by
      have : (⟨y⁻¹, hyi⟩ : P.V) = ⟨x⁻¹, hxi⟩ * ⟨(y * x⁻¹)⁻¹, ht⟩ := by
        apply Subtype.ext; simp only [MulMemClass.coe_mul]; field_simp
      rw [this, map_mul, hP0, zero_mul]
    have e : (⟨(y * x⁻¹)⁻¹, ht⟩ : P.V) ^ 2 + 1 + (⟨y⁻¹, hyi⟩ : P.V) ^ 2 = 0 := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, AddMemClass.coe_add, OneMemClass.coe_one,
        ZeroMemClass.coe_zero]
      field_simp
      linear_combination h
    have := congrArg P.toRingHom e
    simp only [map_add, map_pow, map_one, map_zero, hP1] at this
    exact ⟨_, by linear_combination this⟩

open OMA.S_mo_355337 in
theorem place_conic {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (P : PlaceOverQ K L) (x y : K) (h : x ^ 2 + y ^ 2 + 1 = 0) :
    ∃ c d : L, c ^ 2 + d ^ 2 + 1 = 0 := by
  by_cases hx : x ∈ P.V
  · by_cases hy : y ∈ P.V
    · have e : (⟨x, hx⟩ : P.V) ^ 2 + (⟨y, hy⟩ : P.V) ^ 2 + 1 = 0 := by
        apply Subtype.ext
        simp only [SubmonoidClass.coe_pow, AddMemClass.coe_add, OneMemClass.coe_one,
          ZeroMemClass.coe_zero]
        exact h
      have := congrArg P.toRingHom e
      simp only [map_add, map_pow, map_one, map_zero] at this
      exact ⟨_, _, this⟩
    · obtain ⟨c, hc⟩ := place_aux P y x (by linear_combination h) hy
      exact ⟨c, 0, by linear_combination hc⟩
  · obtain ⟨c, hc⟩ := place_aux P x y h hx
    exact ⟨c, 0, by linear_combination hc⟩

theorem irrational_of_conic {L : Type} [Field L] [Algebra ℚ L] (c d : L)
    (h : c ^ 2 + d ^ 2 + 1 = 0) : ∃ e : L, e ∉ Set.range (algebraMap ℚ L) := by
  by_contra hne
  push_neg at hne
  obtain ⟨q1, rfl⟩ := hne c
  obtain ⟨q2, rfl⟩ := hne d
  have : algebraMap ℚ L (q1 ^ 2 + q2 ^ 2 + 1) = algebraMap ℚ L 0 := by
    simp only [map_add, map_pow, map_one, map_zero]; exact h
  have := (algebraMap ℚ L).injective this
  nlinarith [sq_nonneg q1, sq_nonneg q2]

theorem minpoly_no_rat_root {L : Type} [Field L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L]
    (e : L) (he : e ∉ Set.range (algebraMap ℚ L)) : ∀ q : ℚ, (minpoly ℚ e).eval q ≠ 0 := by
  intro q hq
  have hint : IsIntegral ℚ e := (Algebra.IsAlgebraic.isAlgebraic e).isIntegral
  have hd := degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint) (x := q) hq
  exact he (minpoly.mem_range_of_degree_eq_one ℚ e hd)

end OMAD

namespace OMAD
open Polynomial

abbrev PI : Type := {q : ℚ[X] // ∀ c : ℚ, q.eval c ≠ 0}
abbrev SS : Type := ∀ q : PI, AdjoinRoot q.1

def II : Ideal SS where
  carrier := {s | {q | s q ≠ 0}.Finite}
  add_mem' {a b} ha hb := (Set.Finite.union ha hb).subset (by
    intro q hq
    simp only [Set.mem_setOf_eq, Pi.add_apply] at hq
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hq (by rw [h.1, h.2, add_zero]))
  zero_mem' := by simp
  smul_mem' c s hs := hs.subset (by
    intro q hq
    simp only [Set.mem_setOf_eq, smul_eq_mul, Pi.mul_apply] at hq ⊢
    intro h; exact hq (by rw [h, mul_zero]))

def AA : Subalgebra ℚ SS[X] where
  carrier := {p | p.coeff 0 ∈ Set.range (algebraMap ℚ SS) ∧ ∀ n, n ≠ 0 → p.coeff n ∈ II}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · obtain ⟨r, hr⟩ := ha.1
      obtain ⟨t, ht⟩ := hb.1
      exact ⟨r * t, by rw [mul_coeff_zero, map_mul, hr, ht]⟩
    · intro n hn
      rw [coeff_mul]
      refine Ideal.sum_mem _ (fun x hx => ?_)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : x.1 = 0
      · have : x.2 ≠ 0 := by omega
        exact Ideal.mul_mem_left _ _ (hb.2 _ this)
      · exact Ideal.mul_mem_right _ _ (ha.2 _ h1)
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · obtain ⟨r, hr⟩ := ha.1
      obtain ⟨t, ht⟩ := hb.1
      exact ⟨r + t, by rw [coeff_add, map_add, hr, ht]⟩
    · intro n hn
      rw [coeff_add]; exact Ideal.add_mem _ (ha.2 n hn) (hb.2 n hn)
  algebraMap_mem' r := by
    refine ⟨⟨r, ?_⟩, ?_⟩
    · rw [Polynomial.algebraMap_apply, coeff_C_zero]
    · intro n hn
      rw [Polynomial.algebraMap_apply, coeff_C, if_neg hn]; exact zero_mem _

def GG (n : ℕ) : Submodule ℚ AA where
  carrier := {a | ∀ k, k ≠ n → (a : SS[X]).coeff k = 0}
  add_mem' {a b} ha hb k hk := by
    simp only [Subalgebra.coe_add, coeff_add, ha k hk, hb k hk, add_zero]
  zero_mem' k hk := by simp
  smul_mem' c a ha k hk := by
    simp only [Subalgebra.coe_smul, coeff_smul, ha k hk, smul_zero]

theorem mem_GG_iff (n : ℕ) (a : AA) : a ∈ GG n ↔ (a : SS[X]) = monomial n ((a : SS[X]).coeff n) := by
  constructor
  · intro h
    refine Polynomial.ext fun k => ?_
    rw [coeff_monomial]
    split_ifs with hk
    · rw [hk]
    · exact h k (Ne.symm hk)
  · intro h k hk
    rw [h, coeff_monomial, if_neg (Ne.symm hk)]

instance GG_gm : SetLike.GradedMonoid GG where
  one_mem k hk := by
    simp only [OneMemClass.coe_one, coeff_one]; rw [if_neg hk]
  mul_mem {i j a b} ha hb := by
    rw [mem_GG_iff] at ha hb ⊢
    have : ((a * b : AA) : SS[X]) = monomial (i + j) ((a : SS[X]).coeff i * (b : SS[X]).coeff j) := by
      rw [Subalgebra.coe_mul, ha, hb, monomial_mul_monomial]; simp
    rw [this]; simp

theorem coeff_coe_GG (x : DirectSum ℕ (fun i => GG i)) (i : ℕ) :
    ((DirectSum.coeAddMonoidHom GG x : AA) : SS[X]).coeff i = (((x i : GG i) : AA) : SS[X]).coeff i := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    rw [DirectSum.coeAddMonoidHom_of, DirectSum.of_apply]
    split_ifs with h
    · subst h; rfl
    · simp only [ZeroMemClass.coe_zero, coeff_zero]
      exact y.2 i (Ne.symm h)
  | add x y hx hy =>
    rw [map_add, Subalgebra.coe_add, coeff_add, hx, hy, DirectSum.add_apply]
    simp

theorem GG_internal : DirectSum.IsInternal GG := by
  constructor
  · intro x y hxy
    ext i : 1
    apply Subtype.ext; apply Subtype.ext
    refine Polynomial.ext fun k => ?_
    by_cases hk : k = i
    · subst hk; rw [← coeff_coe_GG, ← coeff_coe_GG, hxy]
    · rw [(x i).2 k hk, (y i).2 k hk]
  · intro a
    have hmem : ∀ n, monomial n ((a : SS[X]).coeff n) ∈ AA := by
      intro n
      refine ⟨?_, ?_⟩
      · rw [coeff_monomial]
        split_ifs with h
        · subst h; exact a.2.1
        · exact ⟨0, by simp⟩
      · intro k hk
        rw [coeff_monomial]
        split_ifs with h
        · subst h; exact a.2.2 _ hk
        · exact zero_mem _
    let b : ℕ → AA := fun n => ⟨monomial n ((a : SS[X]).coeff n), hmem n⟩
    have hb : ∀ n, b n ∈ GG n := fun n => (mem_GG_iff n (b n)).mpr (by simp [b])
    refine ⟨∑ n ∈ (a : SS[X]).support, DirectSum.of (fun i => GG i) n ⟨b n, hb n⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (as_sum_support (a : SS[X])).symm

noncomputable instance GG_graded : GradedAlgebra GG := DirectSum.IsInternal.gradedAlgebra GG_internal

instance AA_asc : AddSubgroupClass (Submodule ℚ AA) AA := @Submodule.addSubgroupClass ℚ AA _ _ _

noncomputable instance awayCR (f : AA) : CommRing (HomogeneousLocalization.Away GG f) :=
  inferInstance

end OMAD

namespace OMAD
open Polynomial

theorem num_mem (m : ℕ) (hm : m ≠ 0) (s : SS) (hs : s ∈ II) : monomial m s ∈ AA := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · rw [coeff_monomial, if_neg hm, map_zero]
  · intro k hk
    rw [coeff_monomial]
    split_ifs
    · exact hs
    · exact zero_mem _

theorem num_GG (m : ℕ) (hm : m ≠ 0) (s : SS) (hs : s ∈ II) :
    (⟨monomial m s, num_mem m hm s hs⟩ : AA) ∈ GG (1 • m) := by
  rw [one_smul, mem_GG_iff]; simp

noncomputable def Theta (f : AA) (m : ℕ) (hf : f ∈ GG m) (hm : m ≠ 0) :
    SS →+* HomogeneousLocalization.Away GG f where
  toFun a := HomogeneousLocalization.Away.mk GG hf 1
    ⟨monomial m (a * (f : SS[X]).coeff m), num_mem m hm _ (Ideal.mul_mem_left _ _ (f.2.2 m hm))⟩
    (num_GG m hm _ (Ideal.mul_mem_left _ _ (f.2.2 m hm)))
  map_one' := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
    have : (⟨monomial m (1 * (f : SS[X]).coeff m), num_mem m hm _
        (Ideal.mul_mem_left _ _ (f.2.2 m hm))⟩ : AA) = f ^ 1 := by
      apply Subtype.ext; rw [pow_one]; simp only [one_mul]; exact ((mem_GG_iff m f).mp hf).symm
    simp only [this]
    exact Localization.mk_self_mk _ _
  map_mul' a b := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    apply Subtype.ext
    have hfm := (mem_GG_iff m f).mp hf
    set c := (f : SS[X]).coeff m
    simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul, pow_one, Subalgebra.coe_mul, hfm,
      monomial_mul_monomial, coeff_monomial_same]
    congr 1 <;> ring
  map_zero' := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero]
    have : (⟨monomial m (0 * (f : SS[X]).coeff m), num_mem m hm _
        (Ideal.mul_mem_left _ _ (f.2.2 m hm))⟩ : AA) = 0 := by
      apply Subtype.ext; simp
    simp only [this]
    exact Localization.mk_zero _
  map_add' a b := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_add, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk, Localization.add_mk_self]
    congr 1
    apply Subtype.ext
    simp [add_mul]

theorem Theta_congr (f : AA) (m : ℕ) (hf : f ∈ GG m) (hm : m ≠ 0) (a b : SS)
    (h : a * (f : SS[X]).coeff m = b * (f : SS[X]).coeff m) :
    Theta f m hf hm a = Theta f m hf hm b := by
  simp only [Theta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  congr 1
  exact Subtype.ext (by simp only [h])

end OMAD

namespace OMAD
open Polynomial

theorem no_KK (f : AA) (m : ℕ) (hf : f ∈ GG m) (hm : 0 < m)
    (ψ : HomogeneousLocalization.Away GG f →+* KK) : False := by
  classical
  have hm' : m ≠ 0 := by omega
  have hsI : (f : SS[X]).coeff m ∈ II := f.2.2 m hm'
  let χ : SS →+* KK := ψ.comp (Theta f m hf hm')
  let T : Finset PI := Set.Finite.toFinset hsI
  let E : SS := ∑ q ∈ T, Pi.single q 1
  have hE : E * (f : SS[X]).coeff m = 1 * (f : SS[X]).coeff m := by
    funext p
    simp only [E, Pi.mul_apply, Finset.sum_apply, Pi.one_apply, one_mul]
    by_cases hp : p ∈ T
    · rw [Finset.sum_eq_single p (fun b _ hb => Pi.single_eq_of_ne (Ne.symm hb) _)
        (fun h => absurd hp h), Pi.single_eq_same, one_mul]
    · have : (f : SS[X]).coeff m p = 0 := by
        by_contra hne
        exact hp ((Set.Finite.mem_toFinset hsI).mpr hne)
      rw [this, mul_zero]
  have hχE : χ E = 1 := by
    simp only [χ, RingHom.comp_apply]
    rw [Theta_congr f m hf hm' E 1 hE, map_one, map_one]
  obtain ⟨q, -, hq⟩ : ∃ q ∈ T, χ (Pi.single q 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    have : χ E = 0 := by simp only [E, map_sum]; exact Finset.sum_eq_zero hc
    rw [hχE] at this; exact one_ne_zero this
  have hidem : χ (Pi.single q 1) = 1 := by
    have h2 : (Pi.single q 1 : SS) * Pi.single q 1 = Pi.single q 1 := by
      rw [← Pi.single_mul, mul_one]
    have := congrArg χ h2
    rw [map_mul] at this
    exact (mul_eq_left₀ hq).mp this
  let r : SS := fun p => AdjoinRoot.root p.1
  have hr : (Pi.single q 1 : SS) * aeval r q.1 = 0 := by
    funext p
    rw [Pi.mul_apply, Pi.zero_apply]
    have : (aeval r q.1) p = aeval (AdjoinRoot.root p.1) q.1 :=
      (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun p : PI => AdjoinRoot p.1) p) r q.1).symm
    rw [this]
    by_cases h : p = q
    · subst h; rw [Pi.single_eq_same, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, mul_zero]
    · rw [Pi.single_eq_of_ne h, zero_mul]
  have hroot : aeval (χ r) q.1 = 0 := by
    have h1 := congrArg χ hr
    rw [map_mul, hidem, one_mul, map_zero] at h1
    rw [← h1]
    exact aeval_algHom_apply χ.toRatAlgHom r q.1
  have hq0 : q.1 ≠ 0 := fun h => q.2 0 (by rw [h, eval_zero])
  have hint : IsIntegral ℚ (χ r) := (show IsAlgebraic ℚ (χ r) from ⟨q.1, hq0, hroot⟩).isIntegral
  obtain ⟨c, hc⟩ := KK_const _ hint
  rw [hc, aeval_algebraMap_apply, coe_aeval_eq_eval] at hroot
  exact q.2 c ((map_eq_zero_iff _ (algebraMap ℚ KK).injective).mp hroot)

end OMAD

namespace OMAD
open Polynomial

theorem q0_prop : ∀ c : ℚ, (X ^ 2 + 1 : ℚ[X]).eval c ≠ 0 := by
  intro c; simp only [eval_add, eval_pow, eval_X, eval_one]; nlinarith [sq_nonneg c]

noncomputable abbrev q0 : PI := ⟨X ^ 2 + 1, q0_prop⟩

instance : Nontrivial (AdjoinRoot q0.1) := AdjoinRoot.nontrivial _ (by
  show (X ^ 2 + 1 : ℚ[X]).degree ≠ 0
  rw [degree_add_eq_left_of_degree_lt] <;> simp)

theorem SS_one_ne : (1 : SS) ≠ 0 := fun h => one_ne_zero (congrFun h q0)

instance GG0_nontriv : Nontrivial (GG 0) := ⟨⟨1, 0, fun h => by
  have := congrArg (fun z : GG 0 => (((z : AA) : SS[X])).coeff 0) h
  simp only [SetLike.GradeZero.coe_one, ZeroMemClass.coe_zero, OneMemClass.coe_one, coeff_one_zero,
    coeff_zero] at this
  exact SS_one_ne this⟩⟩

theorem alg_surj : Function.Surjective (algebraMap ℚ (GG 0)) := by
  intro a
  obtain ⟨r, hr⟩ := (a : AA).2.1
  refine ⟨r, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  rw [SetLike.GradeZero.coe_algebraMap, Subalgebra.coe_algebraMap]
  refine Polynomial.ext fun k => ?_
  rw [Polynomial.algebraMap_apply, coeff_C]
  split_ifs with hk
  · subst hk; exact hr
  · exact (a.2 k hk).symm

noncomputable def eQ : (GG 0 : Type) ≃+* ℚ :=
  (RingEquiv.ofBijective (algebraMap ℚ (GG 0)) ⟨(algebraMap ℚ (GG 0)).injective, alg_surj⟩).symm

theorem single_mem (q : PI) : (Pi.single q 1 : SS) ∈ II := by
  classical
  refine (Set.finite_singleton q).subset ?_
  intro p hp
  by_contra h
  exact hp (Pi.single_eq_of_ne h _)

theorem yes_pt (L : Type) [Field L] [Algebra ℚ L] (q : PI) (x : L) (hx : aeval x q.1 = 0) :
    Nonempty (Spec (.of L) ⟶ Proj GG) := by
  classical
  let f : AA := ⟨monomial 1 (Pi.single q 1), num_mem 1 one_ne_zero _ (single_mem q)⟩
  have hf : f ∈ GG 1 := (mem_GG_iff 1 f).mpr (by simp [f])
  have hx' : q.1.eval₂ (algebraMap ℚ L) x = 0 := by rwa [aeval_def] at hx
  let χ0 : AA →+* L := (AdjoinRoot.lift (algebraMap ℚ L) x hx').comp
    ((Pi.evalRingHom (fun p : PI => AdjoinRoot p.1) q).comp
      ((Polynomial.evalRingHom (1 : SS)).comp AA.val.toRingHom))
  have hχ : χ0 f = 1 := by
    simp [χ0, f]
  have hunit : IsUnit (χ0 f) := by rw [hχ]; exact isUnit_one
  let ψ : HomogeneousLocalization.Away GG f →+* L :=
    (IsLocalization.Away.lift (S := Localization.Away f) f hunit).comp
      (algebraMap (HomogeneousLocalization.Away GG f) (Localization.Away f))
  exact OMAD.pt_of_hom GG L hf one_pos ψ

theorem spec_Q_unique (F : Type) [Field F] [Algebra ℚ F] (g : Spec (.of F) ⟶ Spec (.of ℚ)) :
    g = Spec.map (CommRingCat.ofHom (algebraMap ℚ F)) := by
  rw [← Spec.map_preimage g]
  congr 1
  ext1
  exact Subsingleton.elim _ _

end OMAD

namespace OMAD
open Polynomial

theorem KK_conic : (algebraMap (RatFunc ℚ) KK RatFunc.X) ^ 2 + (QuadraticAlgebra.omega : KK) ^ 2 + 1 = 0 := by
  ext <;> simp [pow_two, aK, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring

end OMAD

open AlgebraicGeometry CategoryTheory OMA.S_mo_355337 OMAD in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355337.main) := by
  intro H
  let w : Proj GG ⟶ Spec (.of ℚ) := Proj.toSpecZero GG ≫ Spec.map (CommRingCat.ofHom eQ.symm.toRingHom)
  have hproj : IsProjectiveOverQ w := by
    refine ⟨Submodule ℚ AA, AA, inferInstance, inferInstance, inferInstance, GG, inferInstance, eQ,
      𝟙 _, inferInstance, ?_⟩
    simp only [w, Category.id_comp, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      RingEquiv.symm_toRingHom_comp_toRingHom, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  have hnoK : ¬ HasPointOver w KK := by
    rintro ⟨g, -⟩
    obtain ⟨f, m, hf, hm, ⟨ψ⟩⟩ := hom_of_pt GG KK g
    exact no_KK f m hf hm ψ
  obtain ⟨L, _, _, ⟨P⟩, htr, hnoL⟩ := H KK (by rw [trdeg_K]) (Proj GG) w hproj hnoK
  rw [trdeg_K, Cardinal.lt_one_iff] at htr
  have : Algebra.IsAlgebraic ℚ L := trdeg_eq_zero_iff.mp htr
  obtain ⟨c, d, hcd⟩ := place_conic P _ _ KK_conic
  obtain ⟨e, he⟩ := irrational_of_conic c d hcd
  obtain ⟨g⟩ := yes_pt L ⟨minpoly ℚ e, minpoly_no_rat_root e he⟩ e (minpoly.aeval ℚ e)
  exact hnoL ⟨g, spec_Q_unique L _⟩
