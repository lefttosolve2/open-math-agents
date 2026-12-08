import OMAStatements.S_mo_477225
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Disproof of mo-477225: Non-proper intersection on a `ℙ¹`-bundle over `𝔽₁`

We disprove the claim in MO 477225 over every algebraically closed field `K` (of arbitrary
characteristic). In Cox coordinates `((u₀, u₁), (v₀, v₁), (w₀, w₁))` on
`X = ℙ_{𝔽₁}(𝒪 ⊕ 𝒪(-2 C_∞))`, every global section `F ∈ H⁰(X, 𝒪_X(D))` (tridegree `(2, 2, 1)`)
restricts along the pullback `f^* C₀ = {v₀ = 0} ≅ ℙ¹ × ℙ¹` to `c w₁ + a₀ v₁² w₀`, where `c` is
the coefficient of `w₁` and `a₀` is the coefficient of `v₁² w₀`. On the nonempty Zariski-open
locus `U = {[F] ∈ |D| : c(F) ≠ 0}` (containing the infinity section `D = V(w₁)` and all other
infinity sections; and similarly whenever `(c, a₀) ≠ (0, 0)`), the intersection `f^* C₀ ∩ D'` is
parametrized by `[u₀ : u₁] ↦ [((u₀, u₁), (0, 1), (-c, a₀))] ≅ ℙ¹(K)`, whose induced Zariski
topology is cofinite on an infinite set, hence irreducible of pure Krull dimension `1`.
-/

namespace Mo477225Proof

open OMA.S_mo_477225

/-! ### Section 1: Equivalence relations and invariance of trihomogeneous zero loci -/

lemma f1Rel_equiv (K : Type*) [Field K] : Equivalence (F1Rel K) where
  refl p := ⟨1, 1, by simp, by simp, by simp, by simp⟩
  symm := by
    rintro p q ⟨a, b, h0, h1, h2, h3⟩
    refine ⟨a⁻¹, b⁻¹, ?_, ?_, ?_, ?_⟩
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · rw [h3, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
      field_simp [a.ne_zero, b.ne_zero]
  trans := by
    rintro p q r ⟨a₁, b₁, h0, h1, h2, h3⟩ ⟨a₂, b₂, g0, g1, g2, g3⟩
    refine ⟨a₂ * a₁, b₂ * b₁, ?_, ?_, ?_, ?_⟩ <;>
      simp only [g0, g1, g2, g3, h0, h1, h2, h3, Units.val_mul] <;> ring

lemma bundleXRel_equiv (K : Type*) [Field K] : Equivalence (BundleXRel K) where
  refl p := ⟨1, 1, 1, by simp, by simp, by simp, by simp, by simp, by simp⟩
  symm := by
    rintro p q ⟨a, b, c, h0, h1, h2, h3, h4, h5⟩
    have ha : (a : K) ≠ 0 := a.ne_zero
    have hb : (b : K) ≠ 0 := b.ne_zero
    have hc : (c : K) ≠ 0 := c.ne_zero
    refine ⟨a⁻¹, b⁻¹, c⁻¹, by simp [h0], by simp [h1], by simp [h2], ?_, by simp [h4], ?_⟩
    · rw [h3, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]; field_simp
    · rw [h5, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
      field_simp
  trans := by
    rintro p q r ⟨a₁, b₁, c₁, h0, h1, h2, h3, h4, h5⟩
      ⟨a₂, b₂, c₂, g0, g1, g2, g3, g4, g5⟩
    refine ⟨a₂ * a₁, b₂ * b₁, c₂ * c₁, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [g0, g1, g2, g3, g4, g5, h0, h1, h2, h3, h4, h5, Units.val_mul] <;> ring

lemma bundleX_mk_eq_iff {K : Type*} [Field K] (p q : BundleXCoords K) :
    Quot.mk (BundleXRel K) p = Quot.mk (BundleXRel K) q ↔ BundleXRel K p q :=
  ⟨by
    let s : Setoid (BundleXCoords K) := ⟨BundleXRel K, bundleXRel_equiv K⟩
    exact fun h => Quotient.exact (s := s) h,
   Quot.sound⟩

lemma f1_mk_eq_iff {K : Type*} [Field K] (p q : F1Coords K) :
    Quot.mk (F1Rel K) p = Quot.mk (F1Rel K) q ↔ F1Rel K p q :=
  ⟨by
    let s : Setoid (F1Coords K) := ⟨F1Rel K, f1Rel_equiv K⟩
    exact fun h => Quotient.exact (s := s) h,
   Quot.sound⟩

lemma mem_pullbackC0_iff {K : Type*} [Field K] (p : BundleXCoords K) :
    Quot.mk (BundleXRel K) p ∈ pullbackC0 K ↔ p.1.2.1 0 = 0 := by
  constructor
  · rintro ⟨q, hq, hq0⟩
    obtain ⟨_, b, _, _, hv0, _⟩ := (f1_mk_eq_iff q _).mp hq
    exact hv0.trans (by rw [hq0, mul_zero])
  · intro h0
    exact ⟨⟨(p.1.1, p.1.2.1), ⟨p.2.1, p.2.2.1⟩⟩, rfl, h0⟩

lemma eval_trihomogeneous_rel {K : Type*} [Field K] {d₁ d₂ d₃ : ℕ}
    {F : MvPolynomial (Fin 6) K} (hF : IsTrihomogeneous d₁ d₂ d₃ F)
    {p q : BundleXCoords K} {a b c : Kˣ}
    (hu0 : q.1.1 0 = (a : K) * p.1.1 0)
    (hu1 : q.1.1 1 = (a : K) * p.1.1 1)
    (hv0 : q.1.2.1 0 = (b : K) * p.1.2.1 0)
    (hv1 : q.1.2.1 1 = (a : K) * (b : K) * p.1.2.1 1)
    (hw0 : q.1.2.2 0 = (c : K) * p.1.2.2 0)
    (hw1 : q.1.2.2 1 = (a : K) ^ 2 * (b : K) ^ 2 * (c : K) * p.1.2.2 1) :
    MvPolynomial.eval (coxVec q) F =
      (a : K) ^ d₁ * (b : K) ^ d₂ * (c : K) ^ d₃ * MvPolynomial.eval (coxVec p) F := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmc : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  obtain ⟨hd1, hd2, hd3⟩ := hF m hmc
  simp only [Fin.prod_univ_six, coxVec, hu0, hu1, hv0, hv1, hw0, hw1, mul_pow, ← pow_mul]
  have hpow :
      (a : K) ^ m 0 * (a : K) ^ m 1 * (a : K) ^ m 3 * (a : K) ^ (2 * m 5) *
        ((b : K) ^ m 2 * (b : K) ^ m 3 * (b : K) ^ (2 * m 5)) *
        ((c : K) ^ m 4 * (c : K) ^ m 5) =
      (a : K) ^ d₁ * (b : K) ^ d₂ * (c : K) ^ d₃ := by
    simp only [← pow_add, hd1, hd2, hd3]
  calc
    F.coeff m *
        (((a : K) ^ m 0 * p.1.1 0 ^ m 0) * ((a : K) ^ m 1 * p.1.1 1 ^ m 1) *
          ((b : K) ^ m 2 * p.1.2.1 0 ^ m 2) *
          ((a : K) ^ m 3 * (b : K) ^ m 3 * p.1.2.1 1 ^ m 3) *
          ((c : K) ^ m 4 * p.1.2.2 0 ^ m 4) *
          ((a : K) ^ (2 * m 5) * (b : K) ^ (2 * m 5) * (c : K) ^ m 5 * p.1.2.2 1 ^ m 5))
      = ((a : K) ^ m 0 * (a : K) ^ m 1 * (a : K) ^ m 3 * (a : K) ^ (2 * m 5) *
          ((b : K) ^ m 2 * (b : K) ^ m 3 * (b : K) ^ (2 * m 5)) *
          ((c : K) ^ m 4 * (c : K) ^ m 5)) *
        (F.coeff m * (p.1.1 0 ^ m 0 * p.1.1 1 ^ m 1 * p.1.2.1 0 ^ m 2 *
          p.1.2.1 1 ^ m 3 * p.1.2.2 0 ^ m 4 * p.1.2.2 1 ^ m 5)) := by ring
    _ = (a : K) ^ d₁ * (b : K) ^ d₂ * (c : K) ^ d₃ *
        (F.coeff m * (p.1.1 0 ^ m 0 * p.1.1 1 ^ m 1 * p.1.2.1 0 ^ m 2 *
          p.1.2.1 1 ^ m 3 * p.1.2.2 0 ^ m 4 * p.1.2.2 1 ^ m 5)) := by rw [hpow]

lemma mem_coxZeroLocus_iff {K : Type*} [Field K] {d₁ d₂ d₃ : ℕ}
    {F : MvPolynomial (Fin 6) K} (hF : IsTrihomogeneous d₁ d₂ d₃ F)
    (p : BundleXCoords K) :
    Quot.mk (BundleXRel K) p ∈ coxZeroLocus F ↔ MvPolynomial.eval (coxVec p) F = 0 := by
  constructor
  · rintro ⟨q, hqp, hq0⟩
    obtain ⟨a, b, c, hu0, hu1, hv0, hv1, hw0, hw1⟩ := (bundleX_mk_eq_iff q p).mp hqp
    rw [eval_trihomogeneous_rel hF hu0 hu1 hv0 hv1 hw0 hw1, hq0, mul_zero]
  · exact fun hp => ⟨p, rfl, hp⟩

lemma isTrihomogeneous_mul {K : Type*} [Field K] {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    {F G : MvPolynomial (Fin 6) K}
    (hF : IsTrihomogeneous a₁ b₁ c₁ F) (hG : IsTrihomogeneous a₂ b₂ c₂ G) :
    IsTrihomogeneous (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (F * G) := by
  classical
  intro m hm
  rw [MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hm_eq : m₁ + m₂ = m := Finset.mem_antidiagonal.mp hmem
  have h1 := hF m₁ (left_ne_zero_of_mul hne)
  have h2 := hG m₂ (right_ne_zero_of_mul hne)
  subst hm_eq
  simp only [Finsupp.add_apply]
  omega

lemma isBasis_bundleX (K : Type*) [Field K] :
    TopologicalSpace.IsTopologicalBasis
      {U : Set (BundleX K) | ∃ (d₁ d₂ d₃ : ℕ) (F : MvPolynomial (Fin 6) K),
        IsTrihomogeneous d₁ d₂ d₃ F ∧ U = (coxZeroLocus F)ᶜ} where
  exists_subset_inter := by
    rintro _ ⟨a₁, b₁, c₁, F, hF, rfl⟩ _ ⟨a₂, b₂, c₂, G, hG, rfl⟩ x ⟨hxF, hxG⟩
    refine ⟨(coxZeroLocus (F * G))ᶜ,
      ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, F * G, isTrihomogeneous_mul hF hG, rfl⟩, ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := Quot.exists_rep x
      intro hFG
      have h0 := (mem_coxZeroLocus_iff (isTrihomogeneous_mul hF hG) p).mp hFG
      rw [map_mul] at h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact hxF ((mem_coxZeroLocus_iff hF p).mpr h1)
      · exact hxG ((mem_coxZeroLocus_iff hG p).mpr h2)
    · intro y hy
      obtain ⟨p, rfl⟩ := Quot.exists_rep y
      refine ⟨fun h1 => hy ((mem_coxZeroLocus_iff (isTrihomogeneous_mul hF hG) p).mpr ?_),
              fun h2 => hy ((mem_coxZeroLocus_iff (isTrihomogeneous_mul hF hG) p).mpr ?_)⟩
      · rw [map_mul, (mem_coxZeroLocus_iff hF p).mp h1, zero_mul]
      · rw [map_mul, (mem_coxZeroLocus_iff hG p).mp h2, mul_zero]
  sUnion_eq := by
    refine Set.eq_univ_of_forall fun x => Set.mem_sUnion.mpr ⟨(coxZeroLocus 1)ᶜ, ?_, ?_⟩
    · refine ⟨0, 0, 0, 1, ?_, rfl⟩
      intro m hm
      have hm0 : m = 0 := by
        by_contra hne
        exact hm (by simp [MvPolynomial.coeff_one, Ne.symm hne])
      subst hm0; simp
    · rintro ⟨p, _, hp⟩
      simp at hp
  eq_generateFrom := rfl

/-! ### Section 2: Krull dimension `1` for infinite spaces with cofinite closed sets -/

lemma krullDim_one_of_cofinite {α : Type*} [TopologicalSpace α] [Infinite α]
    (hclosed : ∀ S : Set α, IsClosed S ↔ S = Set.univ ∨ S.Finite) :
    ∀ W : Set α, W ∈ irreducibleComponents α → topologicalKrullDim W = 1 := by
  have huniv_irr : IsIrreducible (Set.univ : Set α) := by
    refine ⟨Set.univ_nonempty, fun u v hu hv hu_ne hv_ne => ?_⟩
    obtain ⟨x, _, hxu⟩ := hu_ne
    obtain ⟨y, _, hyv⟩ := hv_ne
    have huc_fin : uᶜ.Finite :=
      ((hclosed uᶜ).mp hu.isClosed_compl).resolve_left fun h =>
        (Set.compl_univ_iff.mp h ▸ hxu : x ∈ (∅ : Set α))
    have hvc_fin : vᶜ.Finite :=
      ((hclosed vᶜ).mp hv.isClosed_compl).resolve_left fun h =>
        (Set.compl_univ_iff.mp h ▸ hyv : y ∈ (∅ : Set α))
    obtain ⟨z, hz⟩ := (huc_fin.union hvc_fin).infinite_compl.nonempty
    exact ⟨z, trivial, Classical.not_not.mp (fun h => hz (Or.inl h)),
      Classical.not_not.mp (fun h => hz (Or.inr h))⟩
  intro W hW
  have hW_eq : W = Set.univ :=
    Set.eq_univ_of_univ_subset (hW.2 huniv_irr (Set.subset_univ W))
  subst hW_eq
  -- Classify closed irreducible subsets of `α`: either `univ` or `{x}`.
  have irr_closed_cases :
      ∀ S : Set α, IsClosed S → IsIrreducible S → S = Set.univ ∨ ∃ x : α, S = {x} := by
    intro S hSc hSi
    rcases (hclosed S).mp hSc with rfl | hSfin
    · exact Or.inl rfl
    · right
      obtain ⟨x, hx⟩ := hSi.1
      refine ⟨x, Set.Subset.antisymm (fun y hy => ?_) (Set.singleton_subset_iff.mpr hx)⟩
      by_contra hyx
      have hx_cl : IsClosed ({x} : Set α) := (hclosed {x}).mpr (Or.inr (Set.finite_singleton x))
      have hrest_cl : IsClosed (S \ {x}) :=
        (hclosed (S \ {x})).mpr (Or.inr (hSfin.subset Set.sdiff_subset))
      obtain ⟨w, hwS, hwx, hwr⟩ := hSi.2 {x}ᶜ (S \ {x})ᶜ hx_cl.isOpen_compl hrest_cl.isOpen_compl
        ⟨y, hy, hyx⟩ ⟨x, hx, fun h => h.2 rfl⟩
      exact hwr ⟨hwS, hwx⟩
  -- Transfer `topologicalKrullDim (Set.univ : Set α)` to `topologicalKrullDim α`.
  let e : (Set.univ : Set α) ≃ₜ α := Homeomorph.Set.univ α
  let oiso : TopologicalSpace.IrreducibleCloseds (Set.univ : Set α) ≃o
      TopologicalSpace.IrreducibleCloseds α :=
    { toFun := fun T => ⟨e '' T.1, T.2.image e e.continuous.continuousOn, e.isClosedMap _ T.3⟩
      invFun := fun T => ⟨e.symm '' T.1, T.2.image e.symm e.symm.continuous.continuousOn,
        e.symm.isClosedMap _ T.3⟩
      left_inv := fun T => TopologicalSpace.IrreducibleCloseds.ext (e.symm_image_image T.1)
      right_inv := fun T => TopologicalSpace.IrreducibleCloseds.ext (e.image_symm_image T.1)
      map_rel_iff' := by
        intro T₁ T₂
        change e '' T₁.1 ⊆ e '' T₂.1 ↔ T₁.1 ⊆ T₂.1
        exact Set.image_subset_image_iff e.injective }
  rw [show topologicalKrullDim (Set.univ : Set α) = topologicalKrullDim α from
    Order.krullDim_eq_of_orderIso oiso]
  unfold topologicalKrullDim Order.krullDim
  apply le_antisymm
  · refine iSup_le fun p => ?_
    change (p.length : WithBot ℕ∞) ≤ 1
    by_contra hgt
    have h2 : 2 ≤ p.length := by
      rcases hlen : p.length with _ | _ | n
      · simp [hlen] at hgt
      · simp [hlen] at hgt
      · omega
    let i0 : Fin (p.length + 1) := ⟨0, by omega⟩
    let i1 : Fin (p.length + 1) := ⟨1, by omega⟩
    let i2 : Fin (p.length + 1) := ⟨2, by omega⟩
    have h01 : (p i0).1 ⊂ (p i1).1 := p.step ⟨0, by omega⟩
    have h12 : (p i1).1 ⊂ (p i2).1 := p.step ⟨1, by omega⟩
    rcases irr_closed_cases (p i1).1 (p i1).isClosed (p i1).isIrreducible with h1u | ⟨x, h1x⟩
    · rw [h1u] at h12
      exact h12.2 (Set.subset_univ _)
    · obtain ⟨z, hz⟩ := (p i0).isIrreducible.1
      have hzx : z = x := Set.mem_singleton_iff.mp (h1x ▸ h01.1 hz)
      subst hzx
      exact h01.2 (by rw [h1x]; exact Set.singleton_subset_iff.mpr hz)
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
    have hx₀_cl : IsClosed ({x₀} : Set α) :=
      (hclosed {x₀}).mpr (Or.inr (Set.finite_singleton x₀))
    let s₀ : TopologicalSpace.IrreducibleCloseds α :=
      ⟨{x₀}, isIrreducible_singleton, hx₀_cl⟩
    let s₁ : TopologicalSpace.IrreducibleCloseds α :=
      ⟨Set.univ, huniv_irr, isClosed_univ⟩
    have hlt : s₀ < s₁ := by
      change ({x₀} : Set α) ⊂ Set.univ
      refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h => ?_⟩
      exact Set.infinite_univ (h ▸ Set.finite_singleton x₀)
    let p : LTSeries (TopologicalSpace.IrreducibleCloseds α) :=
      ⟨1, ![s₀, s₁], fun i => by fin_cases i; exact hlt⟩
    exact le_iSup (fun q : LTSeries (TopologicalSpace.IrreducibleCloseds α) =>
      (q.length : WithBot ℕ∞)) p

/-! ### Section 3: Explicit fiber curve `f^* C₀ ∩ D' ≅ ℙ¹(K)` for general `D' ∈ |D|` -/

noncomputable def monW1 : Fin 6 →₀ ℕ := Finsupp.single 5 1

noncomputable def monV1SqW0 : Fin 6 →₀ ℕ := Finsupp.single 3 2 + Finsupp.single 4 1

lemma eval_sectionD_on_pullbackC0 {K : Type*} [Field K]
    (F : MvPolynomial (Fin 6) K) (hF : IsTrihomogeneous 2 2 1 F)
    (p : BundleXCoords K) (hv0 : p.1.2.1 0 = 0) :
    MvPolynomial.eval (coxVec p) F =
      F.coeff monW1 * p.1.2.2 1 + F.coeff monV1SqW0 * p.1.2.1 1 ^ 2 * p.1.2.2 0 := by
  classical
  have hne_mon : monW1 ≠ monV1SqW0 := by
    intro h
    have := Finsupp.ext_iff.mp h 5
    simp [monW1, monV1SqW0] at this
  let S : Finset (Fin 6 →₀ ℕ) := {monW1, monV1SqW0}
  rw [MvPolynomial.eval_eq']
  rw [← Finset.sum_subset (s₁ := F.support.filter (· ∈ S)) (Finset.filter_subset _ _)]
  · trans (∑ m ∈ S, F.coeff m * ∏ i : Fin 6, coxVec p i ^ m i)
    · refine Finset.sum_subset (fun _ hm => (Finset.mem_filter.mp hm).2) fun m hmS hnot => ?_
      have hc0 : F.coeff m = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, hmS⟩)
      rw [hc0, zero_mul]
    · rw [Finset.sum_pair hne_mon]
      have p1 : (∏ i : Fin 6, coxVec p i ^ monW1 i) = p.1.2.2 1 := by
        rw [Fin.prod_univ_six]; simp [coxVec, monW1]
      have p2 : (∏ i : Fin 6, coxVec p i ^ monV1SqW0 i) = p.1.2.1 1 ^ 2 * p.1.2.2 0 := by
        rw [Fin.prod_univ_six]; simp [coxVec, monV1SqW0]
      rw [p1, p2]
      ring
  · intro m hm hnot
    have hmc : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    obtain ⟨hd1, hd2, hd3⟩ := hF m hmc
    have hm2_pos : m 2 ≠ 0 := by
      intro hm2
      apply hnot
      refine Finset.mem_filter.mpr ⟨hm, ?_⟩
      by_cases hm5 : m 5 = 1
      · have heq : m = monW1 := by
          ext i; fin_cases i <;> simp [monW1] <;> omega
        simp [S, heq]
      · have heq : m = monV1SqW0 := by
          ext i; fin_cases i <;> simp [monV1SqW0] <;> omega
        simp [S, heq]
    simp only [Fin.prod_univ_six, coxVec, hv0, zero_pow hm2_pos]
    ring

def mkCurveCoord {K : Type*} [Field K] (c a₀ : K) (hca : c ≠ 0)
    (u : {u : Fin 2 → K // u ≠ 0}) : BundleXCoords K :=
  ⟨(u.1, ![0, 1], ![-c, a₀]),
    ⟨u.2,
     fun h => one_ne_zero (congrFun h 1),
     fun h => hca (neg_eq_zero.mp (congrFun h 0))⟩⟩

lemma eval_trihom_on_curve {K : Type*} [Field K] {d₁ d₂ d₃ : ℕ}
    {G : MvPolynomial (Fin 6) K} (hG : IsTrihomogeneous d₁ d₂ d₃ G)
    (c a₀ : K) (hc : c ≠ 0) :
    (∀ u : {u : Fin 2 → K // u ≠ 0},
        MvPolynomial.eval (coxVec (mkCurveCoord c a₀ hc u)) G = 0) ∨
      ∃ g : Polynomial K, g ≠ 0 ∧
        ∀ t : K, MvPolynomial.eval (coxVec (mkCurveCoord c a₀ hc
          ⟨![1, t], fun h => one_ne_zero (congrFun h 0)⟩)) G = g.eval t := by
  classical
  by_cases hd : d₁ < d₂
  · left
    intro u
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨h1, h2, _⟩ := hG m (MvPolynomial.mem_support_iff.mp hm)
    have hm2 : m 2 ≠ 0 := by omega
    simp only [Fin.prod_univ_six, coxVec, mkCurveCoord, Matrix.cons_val_zero, zero_pow hm2]
    ring
  · let e : ℕ := d₁ - d₂
    let g : Polynomial K :=
      ∑ m ∈ G.support.filter (fun m => m 2 = 0),
        Polynomial.C (G.coeff m * (-c) ^ m 4 * a₀ ^ m 5) * Polynomial.X ^ m 1
    have heval : ∀ u₀ u₁ : K, (hu : ![u₀, u₁] ≠ 0) →
        MvPolynomial.eval (coxVec (mkCurveCoord c a₀ hc ⟨![u₀, u₁], hu⟩)) G =
          ∑ j ∈ Finset.range (e + 1), g.coeff j * u₀ ^ (e - j) * u₁ ^ j := by
      intro u₀ u₁ hu
      have h1 : MvPolynomial.eval (coxVec (mkCurveCoord c a₀ hc ⟨![u₀, u₁], hu⟩)) G =
          ∑ m ∈ G.support.filter (fun m => m 2 = 0),
            (G.coeff m * (-c) ^ m 4 * a₀ ^ m 5) * (u₀ ^ (e - m 1) * u₁ ^ m 1) := by
        rw [MvPolynomial.eval_eq',
          ← Finset.sum_subset (Finset.filter_subset (fun m => m 2 = 0) G.support)]
        · refine Finset.sum_congr rfl fun m hm => ?_
          obtain ⟨hmG, hm2⟩ := Finset.mem_filter.mp hm
          obtain ⟨hd1, hd2, _⟩ := hG m (MvPolynomial.mem_support_iff.mp hmG)
          have hm0 : m 0 = e - m 1 := by omega
          simp only [Fin.prod_univ_six, coxVec, mkCurveCoord, Matrix.cons_val_zero,
            Matrix.cons_val_one, hm2, hm0, pow_zero, one_pow]
          ring
        · intro m hm hnot
          have hm2 : m 2 ≠ 0 := fun h0 => hnot (Finset.mem_filter.mpr ⟨hm, h0⟩)
          simp only [Fin.prod_univ_six, coxVec, mkCurveCoord, Matrix.cons_val_zero,
            zero_pow hm2]
          ring
      rw [h1]
      let supp0 := G.support.filter (fun m => m 2 = 0)
      have hcoeff : ∀ j : ℕ, g.coeff j =
          ∑ m ∈ supp0.filter (fun m => m 1 = j), (G.coeff m * (-c) ^ m 4 * a₀ ^ m 5) := by
        intro j
        change (∑ m ∈ supp0,
          Polynomial.C (G.coeff m * (-c) ^ m 4 * a₀ ^ m 5) * Polynomial.X ^ m 1).coeff j = _
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases h : m 1 = j
        · subst h; simp
        · have h' : j ≠ m 1 := Ne.symm h; simp [h, h']
      have hmaps : ∀ m ∈ supp0, m 1 ∈ Finset.range (e + 1) := by
        intro m hm
        obtain ⟨hmG, hm2⟩ := Finset.mem_filter.mp hm
        obtain ⟨hd1, hd2, _⟩ := hG m (MvPolynomial.mem_support_iff.mp hmG)
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcoeff, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [(Finset.mem_filter.mp hm).2]
      ring
    by_cases hg : g = 0
    · left
      intro u
      have hu_eq : ![u.1 0, u.1 1] = u.1 := by ext i; fin_cases i <;> rfl
      have hrew := heval (u.1 0) (u.1 1) (hu_eq.symm ▸ u.2)
      simp only [hu_eq, hg, Polynomial.coeff_zero, zero_mul, Finset.sum_const_zero] at hrew
      exact hrew
    · right
      refine ⟨g, hg, fun t => ?_⟩
      rw [heval 1 t (fun h => one_ne_zero (congrFun h 0))]
      have hdeg : ∀ j : ℕ, g.coeff j ≠ 0 → j ∈ Finset.range (e + 1) := by
        intro j hj
        simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hj
        obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
        have hmj : j = m 1 := by by_contra h; simp [h] at hne
        obtain ⟨hmG, hm2⟩ := Finset.mem_filter.mp hm
        obtain ⟨hd1, hd2, _⟩ := hG m (MvPolynomial.mem_support_iff.mp hmG)
        exact Finset.mem_range.mpr (by omega)
      rw [Polynomial.eval_eq_sum_range' (n := e + 1)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [one_pow, mul_one]
      · by_contra hle
        have hlt := Polynomial.coeff_natDegree (p := g)
        have hmem := Finset.mem_range.mp (hdeg g.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hg))
        omega

lemma intersectsProperly_of_coeff_w1_ne_zero {K : Type*} [Field K] [Infinite K]
    (D' : LinearSystemD K) (hc : D'.rep.1.coeff monW1 ≠ 0) :
    IntersectsProperly (pullbackC0 K) (divisorSupport D') := by
  let F : MvPolynomial (Fin 6) K := D'.rep.1
  have hF : IsTrihomogeneous 2 2 1 F := D'.rep.2
  let c : K := F.coeff monW1
  let a₀ : K := F.coeff monV1SqW0
  let YZ : Set (BundleX K) := pullbackC0 K ∩ divisorSupport D'
  have mk_mem : ∀ u : {u : Fin 2 → K // u ≠ 0},
      Quot.mk (BundleXRel K) (mkCurveCoord c a₀ hc u) ∈ YZ := by
    intro u
    refine ⟨(mem_pullbackC0_iff _).mpr rfl, (mem_coxZeroLocus_iff hF _).mpr ?_⟩
    rw [eval_sectionD_on_pullbackC0 F hF _ rfl]
    change c * a₀ + a₀ * (1 : K) ^ 2 * (-c) = 0
    ring
  let ptInf : ↥YZ := ⟨Quot.mk (BundleXRel K)
    (mkCurveCoord c a₀ hc ⟨![0, 1], fun h => one_ne_zero (congrFun h 1)⟩), mk_mem _⟩
  let ptAff : K → ↥YZ := fun t => ⟨Quot.mk (BundleXRel K)
    (mkCurveCoord c a₀ hc ⟨![1, t], fun h => one_ne_zero (congrFun h 0)⟩), mk_mem _⟩
  have hptAff_inj : Function.Injective ptAff := by
    intro t₁ t₂ h
    obtain ⟨a, _, _, hu0, hu1, _, _, _, _⟩ :=
      (bundleX_mk_eq_iff _ _).mp (congrArg Subtype.val h)
    dsimp [mkCurveCoord] at hu0 hu1
    have ha1 : (a : K) = 1 := by simpa using hu0.symm
    rw [ha1, one_mul] at hu1
    exact hu1.symm
  have _ : Infinite ↥YZ := Infinite.of_injective ptAff hptAff_inj
  have hcover : ∀ z : ↥YZ, z = ptInf ∨ ∃ t : K, z = ptAff t := by
    rintro ⟨x, hxC, hxD⟩
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    have hv0 : p.1.2.1 0 = 0 := (mem_pullbackC0_iff p).mp hxC
    have hv1 : p.1.2.1 1 ≠ 0 := fun h1 =>
      p.2.2.1 (by ext i; fin_cases i; exact hv0; exact h1)
    have hFeq : c * p.1.2.2 1 + a₀ * p.1.2.1 1 ^ 2 * p.1.2.2 0 = 0 := by
      have h0 := (mem_coxZeroLocus_iff hF p).mp hxD
      rwa [eval_sectionD_on_pullbackC0 F hF p hv0] at h0
    have hw1 : p.1.2.2 1 = -(a₀ / c) * p.1.2.1 1 ^ 2 * p.1.2.2 0 := by
      have h1 : p.1.2.2 1 * c = -(a₀ * p.1.2.1 1 ^ 2 * p.1.2.2 0) := by
        rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hFeq
      rw [← eq_div_iff hc] at h1
      rw [h1]; ring
    have hw0 : p.1.2.2 0 ≠ 0 := fun h0 =>
      p.2.2.2 (by ext i; fin_cases i; exact h0; simp [hw1, h0])
    by_cases hu0 : p.1.1 0 = 0
    · left
      have hu1 : p.1.1 1 ≠ 0 := fun h1 =>
        p.2.1 (by ext i; fin_cases i; exact hu0; exact h1)
      apply Subtype.ext
      symm
      refine (bundleX_mk_eq_iff _ _).mpr
        ⟨Units.mk0 (p.1.1 1) hu1,
         Units.mk0 (p.1.2.1 1 / p.1.1 1) (div_ne_zero hv1 hu1),
         Units.mk0 (-p.1.2.2 0 / c) (div_ne_zero (neg_ne_zero.mpr hw0) hc),
         ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [mkCurveCoord, hu0]
      · simp [mkCurveCoord, Units.val_mk0]
      · simp [mkCurveCoord, hv0]
      · simp only [mkCurveCoord, Units.val_mk0, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hu1]
      · change p.1.2.2 0 = (-p.1.2.2 0 / c) * (-c)
        rw [neg_div, neg_mul_neg, div_mul_cancel₀ _ hc]
      · simp only [mkCurveCoord, Units.val_mk0, Matrix.cons_val_one, Matrix.cons_val_fin_one, hw1]
        field_simp [hc, hu1]
    · right
      refine ⟨p.1.1 1 / p.1.1 0, Subtype.ext ((bundleX_mk_eq_iff _ _).mpr
        ⟨Units.mk0 (p.1.1 0) hu0,
         Units.mk0 (p.1.2.1 1 / p.1.1 0) (div_ne_zero hv1 hu0),
         Units.mk0 (-p.1.2.2 0 / c) (div_ne_zero (neg_ne_zero.mpr hw0) hc),
         ?_, ?_, ?_, ?_, ?_, ?_⟩).symm⟩
      · simp [mkCurveCoord, Units.val_mk0]
      · simp only [mkCurveCoord, Units.val_mk0, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hu0]
      · simp [mkCurveCoord, hv0]
      · simp only [mkCurveCoord, Units.val_mk0, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hu0]
      · change p.1.2.2 0 = (-p.1.2.2 0 / c) * (-c)
        rw [neg_div, neg_mul_neg, div_mul_cancel₀ _ hc]
      · simp only [mkCurveCoord, Units.val_mk0, Matrix.cons_val_one, Matrix.cons_val_fin_one, hw1]
        field_simp [hc, hu0]
  have hsingle_closed : ∀ z : ↥YZ, IsClosed ({z} : Set ↥YZ) := by
    intro z
    have lin_closed : ∀ s₀ s₁ : K,
        let L : MvPolynomial (Fin 6) K :=
          MvPolynomial.C s₁ * MvPolynomial.X 0 - MvPolynomial.C s₀ * MvPolynomial.X 1
        IsTrihomogeneous 1 0 0 L ∧ IsClosed ((Subtype.val ⁻¹' coxZeroLocus L) : Set ↥YZ) := by
      intro s₀ s₁ L
      have hL : IsTrihomogeneous 1 0 0 L := by
        intro m hm
        have hne : (MvPolynomial.C s₁ * MvPolynomial.X (0 : Fin 6)).coeff m ≠ 0 ∨
            (MvPolynomial.C s₀ * MvPolynomial.X (1 : Fin 6)).coeff m ≠ 0 := by
          by_contra hall; push Not at hall
          exact hm (by rw [MvPolynomial.coeff_sub, hall.1, hall.2, sub_self])
        rcases hne with h0 | h1
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at h0
          split_ifs at h0 with hm0
          · subst hm0; simp
          · exact absurd (mul_zero _) h0
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at h1
          split_ifs at h1 with hm1
          · subst hm1; simp
          · exact absurd (mul_zero _) h1
      have hclX : IsClosed (coxZeroLocus L) := by
        rw [← isOpen_compl_iff]
        exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨1, 0, 0, L, hL, rfl⟩
      exact ⟨hL, hclX.preimage continuous_subtype_val⟩
    have ptAff_ne_ptInf : ∀ s : K, ptAff s ≠ ptInf := by
      intro s heq
      obtain ⟨a, _, _, hu0, _, _, _, _, _⟩ :=
        (bundleX_mk_eq_iff _ _).mp (congrArg Subtype.val heq)
      dsimp [mkCurveCoord] at hu0
      exact a.ne_zero (by simpa using hu0.symm)
    have eval_L : ∀ (s₀ s₁ u₀ u₁ : K) (hu : ![u₀, u₁] ≠ 0),
        MvPolynomial.eval (coxVec (mkCurveCoord c a₀ hc ⟨![u₀, u₁], hu⟩))
          (MvPolynomial.C s₁ * MvPolynomial.X 0 - MvPolynomial.C s₀ * MvPolynomial.X 1) =
          s₁ * u₀ - s₀ * u₁ := by
      intro s₀ s₁ u₀ u₁ hu
      simp [coxVec, mkCurveCoord]
    rcases hcover z with rfl | ⟨t, rfl⟩
    · obtain ⟨hL, hcl⟩ := lin_closed 0 1
      have hset : ({ptInf} : Set ↥YZ) =
          Subtype.val ⁻¹' coxZeroLocus
            (MvPolynomial.C (1 : K) * MvPolynomial.X 0 -
              MvPolynomial.C (0 : K) * MvPolynomial.X 1) := by
        ext y
        rcases hcover y with rfl | ⟨s, rfl⟩
        · refine ⟨fun _ => (mem_coxZeroLocus_iff hL _).mpr ?_, fun _ => rfl⟩
          rw [eval_L]; ring
        · refine ⟨fun h => absurd h (ptAff_ne_ptInf s), fun h => ?_⟩
          have h0 := (mem_coxZeroLocus_iff hL _).mp h
          rw [eval_L] at h0; simp at h0
      rwa [hset]
    · obtain ⟨hL, hcl⟩ := lin_closed 1 t
      have hset : ({ptAff t} : Set ↥YZ) =
          Subtype.val ⁻¹' coxZeroLocus
            (MvPolynomial.C t * MvPolynomial.X 0 -
              MvPolynomial.C (1 : K) * MvPolynomial.X 1) := by
        ext y
        rcases hcover y with rfl | ⟨s, rfl⟩
        · refine ⟨fun h => absurd h.symm (ptAff_ne_ptInf t), fun h => ?_⟩
          have h0 := (mem_coxZeroLocus_iff hL _).mp h
          rw [eval_L] at h0; simp at h0
        · simp only [Set.mem_singleton_iff, hptAff_inj.eq_iff]
          refine ⟨fun h => (mem_coxZeroLocus_iff hL _).mpr (by rw [eval_L, h]; ring),
                  fun h => ?_⟩
          have h0 := (mem_coxZeroLocus_iff hL _).mp h
          rw [eval_L] at h0; simp [sub_eq_zero] at h0; exact h0.symm
      rwa [hset]
  refine krullDim_one_of_cofinite (fun S => ⟨fun hSc => ?_, fun hS => ?_⟩)
  · by_cases hSu : S = Set.univ
    · exact Or.inl hSu
    · right
      obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr hSu
      have hopen : IsOpen Sᶜ := hSc.isOpen_compl
      rw [isOpen_induced_iff] at hopen
      obtain ⟨V, hVo, hVeq⟩ := hopen
      have hzV : z.1 ∈ V := by
        have : z ∈ Subtype.val ⁻¹' V := hVeq.symm ▸ hz
        exact this
      obtain ⟨_, ⟨d₁, d₂, d₃, G, hG, rfl⟩, hzG, hGV⟩ :=
        (isBasis_bundleX K).isOpen_iff.mp hVo z.1 hzV
      have hSsub : S ⊆ Subtype.val ⁻¹' coxZeroLocus G := by
        intro y hy
        by_contra hyG
        have hyV : y ∈ Subtype.val ⁻¹' V := hGV hyG
        rw [hVeq] at hyV
        exact hyV hy
      rcases eval_trihom_on_curve hG c a₀ hc with hall | ⟨g, hg, hgeval⟩
      · exfalso
        apply hzG
        rcases hcover z with rfl | ⟨t, rfl⟩
        · exact (mem_coxZeroLocus_iff hG _).mpr (hall _)
        · exact (mem_coxZeroLocus_iff hG _).mpr (hall _)
      · classical
        have hfin : (Subtype.val ⁻¹' coxZeroLocus G : Set ↥YZ).Finite := by
          refine ((Set.finite_singleton ptInf).union
            ((g.roots.toFinset : Set K).toFinite.image ptAff)).subset ?_
          intro y hy
          rcases hcover y with rfl | ⟨t, rfl⟩
          · exact Or.inl rfl
          · right
            refine ⟨t, ?_, rfl⟩
            have h0 : MvPolynomial.eval (coxVec _) G = 0 :=
              (mem_coxZeroLocus_iff hG _).mp hy
            rw [hgeval t] at h0
            exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr h0))
        exact hfin.subset hSsub
  · rcases hS with rfl | hfin
    · exact isClosed_univ
    · rw [← Set.biUnion_of_singleton S]
      exact hfin.isClosed_biUnion fun z _ => hsingle_closed z

/-- Over every algebraically closed field `K`, there exists a nonempty Zariski-open subset
`U ⊆ |D|` (containing the infinity section `D` and every other infinity section) such that
`f^* C₀` intersects every `D' ∈ U` properly in pure Krull dimension `1`. -/
theorem exists_open_proper_intersection (K : Type*) [Field K] [IsAlgClosed K] :
    ∃ U : Set (LinearSystemD K),
      IsOpen U ∧ U.Nonempty ∧
        ∀ D' ∈ U, IntersectsProperly (pullbackC0 K) (divisorSupport D') := by
  let coeffW1 : GlobalSectionsD K →ₗ[K] K :=
    { toFun := fun F => F.1.coeff monW1
      map_add' := fun F G => MvPolynomial.coeff_add monW1 F.1 G.1
      map_smul' := fun r F => by simp [MvPolynomial.coeff_smul] }
  let U : Set (LinearSystemD K) := {D' | coeffW1 D'.rep ≠ 0}
  have hUo : IsOpen U := by
    refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨1, fun v => coeffW1 v, ?_, rfl⟩
    refine ⟨1, MvPolynomial.X 0, fun _ => coeffW1, ?_, fun v => by simp⟩
    intro m hm
    rw [MvPolynomial.coeff_X] at hm
    split_ifs at hm with hm0
    · subst hm0; simp
    · exact absurd rfl hm
  have hw1_mem : (MvPolynomial.X 5 : MvPolynomial (Fin 6) K) ∈ GlobalSectionsD K := by
    intro m hm
    rw [MvPolynomial.coeff_X] at hm
    split_ifs at hm with hm5
    · subst hm5; simp
    · exact absurd rfl hm
  let sD : GlobalSectionsD K := ⟨MvPolynomial.X 5, hw1_mem⟩
  have hsD_coeff : coeffW1 sD = 1 := by simp [coeffW1, sD, monW1, MvPolynomial.coeff_X]
  have hsD_ne : sD ≠ 0 := fun h =>
    one_ne_zero (hsD_coeff.symm.trans (by rw [h, map_zero]))
  let ptD : LinearSystemD K := Projectivization.mk K sD hsD_ne
  have hptD : ptD ∈ U := by
    have hmk : Projectivization.mk K ptD.rep (Projectivization.rep_nonzero ptD) =
        Projectivization.mk K sD hsD_ne := Projectivization.mk_rep ptD
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk.symm
    intro h0
    have h1 : coeffW1 sD = 0 := by
      rw [← ha, Units.smul_def, map_smul, h0, smul_zero]
    exact one_ne_zero (hsD_coeff.symm.trans h1)
  exact ⟨U, hUo, ⟨ptD, hptD⟩, fun D' hD' => intersectsProperly_of_coeff_w1_ne_zero D' hD'⟩

theorem disproof_main :
    ¬ (∀ (K : Type) [Field K] [IsAlgClosed K],
        ¬ ∃ U : Set (LinearSystemD K),
            IsOpen U ∧ U.Nonempty ∧
              ∀ D' ∈ U, IntersectsProperly (pullbackC0 K) (divisorSupport D')) := by
  intro hall
  exact hall (AlgebraicClosure ℚ) (exists_open_proper_intersection (AlgebraicClosure ℚ))

end Mo477225Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477225.main) :=
  Mo477225Proof.disproof_main
