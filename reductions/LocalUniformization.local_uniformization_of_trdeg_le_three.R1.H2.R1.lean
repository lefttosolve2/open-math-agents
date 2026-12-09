import OMAReductions.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1

-- Reduction of the positive-characteristic core of local uniformization in
-- transcendence degree at most three.
-- The separably generated curve case is proved here: if F is finite separable
-- over k(t) for a transcendental t, then t or t inverse lies in the valuation
-- ring, k[t] is a PID, and its integral closure in F is a finite Dedekind
-- k-algebra inside the valuation ring, hence regular at the centre.
-- H1 keeps the inseparably generated curve case (normalization of an affine
-- curve over an imperfect field is not known to be module-finite in Mathlib).
-- H2 and H3 keep surfaces and threefolds, Abhyankar 1956 and Cossart-Piltant.

namespace OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R1

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Separably generated curve, with the generator already inside the valuation ring. -/
lemma hasLocalUniformization_of_separating
    (k F : Type) [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪)
    (t : F) (ht_in : t ∈ 𝒪) (ht_trans : ¬ IsAlgebraic k t)
    [FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({t} : Set F)) F] :
    𝒪.HasLocalUniformization k := by
  classical
  let A₁ : Subalgebra k F := Algebra.adjoin k ({t} : Set F)
  let K : IntermediateField k F := IntermediateField.adjoin k ({t} : Set F)
  have haeval_inj : Function.Injective (Polynomial.aeval (R := k) t) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact ht_trans ⟨p, hp0, hp⟩
  have haeval_range : (Polynomial.aeval (R := k) t).range = A₁ := by
    ext x
    rw [AlgHom.mem_range]
    change (∃ p : Polynomial k, Polynomial.aeval t p = x) ↔ x ∈ Algebra.adjoin k ({t} : Set F)
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    rfl
  let ePoly : Polynomial k ≃ₐ[k] A₁ :=
    (AlgEquiv.ofInjective (Polynomial.aeval (R := k) t) haeval_inj).trans
      (Subalgebra.equivOfEq _ _ haeval_range)
  have hPIR : IsPrincipalIdealRing A₁ :=
    IsPrincipalIdealRing.of_surjective ePoly.toRingHom ePoly.surjective
  have hDed₁ : IsDedekindDomain A₁ := inferInstance
  have hA₁_le_K : A₁ ≤ K.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin k {t}
  let : Algebra A₁ K := ((Subalgebra.inclusion hA₁_le_K).toRingHom).toAlgebra
  have : IsScalarTower A₁ K F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k A₁ K := IsScalarTower.of_algebraMap_eq' rfl
  have hfrac_A₁_K : IsFractionRing A₁ K := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      have hy : (y : A₁) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
      refine isUnit_iff_ne_zero.mpr fun h0 => hy ?_
      have h0F : ((y : A₁) : F) = 0 := congrArg Subtype.val h0
      exact Subtype.ext h0F
    · intro x
      have hx : (x : F) ∈ IntermediateField.adjoin k ({t} : Set F) := x.2
      rw [IntermediateField.mem_adjoin_simple_iff] at hx
      obtain ⟨p, q, hpq⟩ := hx
      by_cases hq0 : Polynomial.aeval t q = 0
      · rw [hq0, div_zero] at hpq
        refine ⟨(0, 1), ?_⟩
        apply Subtype.ext
        change (x : F) * 1 = 0
        rw [mul_one, ← hpq]
      · have hqA : Polynomial.aeval t q ∈ A₁ := by
          rw [← haeval_range]; exact ⟨q, rfl⟩
        have hpA : Polynomial.aeval t p ∈ A₁ := by
          rw [← haeval_range]; exact ⟨p, rfl⟩
        have hqne : (⟨Polynomial.aeval t q, hqA⟩ : A₁) ≠ 0 := fun h => hq0 (congrArg Subtype.val h)
        refine ⟨(⟨Polynomial.aeval t p, hpA⟩, ⟨⟨Polynomial.aeval t q, hqA⟩,
          mem_nonZeroDivisors_iff_ne_zero.mpr hqne⟩), ?_⟩
        apply Subtype.ext
        change (x : F) * Polynomial.aeval t q = Polynomial.aeval t p
        rw [hpq, div_mul_cancel₀ _ hq0]
    · intro x y hxy
      have hxyF : (x : F) = (y : F) := congrArg (fun z : K => (z : F)) hxy
      exact ⟨1, by simp [Subtype.ext hxyF]⟩
  have : FiniteDimensional K F := inferInstance
  have : Algebra.IsSeparable K F := inferInstance
  let B_sub : Subalgebra A₁ F := integralClosure A₁ F
  let B : Subalgebra k F := B_sub.restrictScalars k
  have hA₁_in_O : ∀ a : A₁, (a : F) ∈ 𝒪 := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      have hxt : x = t := Set.mem_singleton_iff.mp hx
      subst hxt
      exact ht_in
    · intro c; exact hk c
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro x y _ _ hx hy; exact mul_mem hx hy
  let : Algebra A₁ 𝒪 := ((A₁.val.toRingHom).codRestrict 𝒪 hA₁_in_O).toAlgebra
  have : IsScalarTower A₁ 𝒪 F := IsScalarTower.of_algebraMap_eq' rfl
  have hB_in_O : ∀ b : B, (b : F) ∈ 𝒪 := by
    rintro ⟨b, hb⟩
    have hint_O : IsIntegral 𝒪 b := hb.tower_top
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed 𝒪) hint_O
    exact hy ▸ y.2
  have hDed_Bsub : IsDedekindDomain B_sub := integralClosure.isDedekindDomain A₁ K F
  have hDed_B : IsDedekindDomain B := hDed_Bsub
  have hReg_B : IsRegularRing B := inferInstance
  have hModFin : Module.Finite A₁ B_sub := IsIntegralClosure.finite A₁ K F B_sub
  have hFT_k_B : Algebra.FiniteType k B := by
    obtain ⟨u, hu⟩ := Module.Finite.fg_top (R := A₁) (M := B_sub)
    let tB : B := ⟨t, algebraMap_mem B_sub ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩⟩
    let genB : Finset B := insert tB (u.image fun b => (⟨b.1, b.2⟩ : B))
    refine ⟨⟨genB, eq_top_iff.mpr fun b _ => ?_⟩⟩
    have hb_span : (⟨b.1, b.2⟩ : B_sub) ∈ Submodule.span A₁ (u : Set B_sub) := by
      rw [hu]; trivial
    have hA₁_sub : ∀ a : A₁, (⟨a.1, algebraMap_mem B_sub a⟩ : B) ∈
        Algebra.adjoin k (genB : Set B) := by
      rintro ⟨a, ha⟩
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
      · intro x hx
        have hxt : x = t := Set.mem_singleton_iff.mp hx
        subst hxt
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self tB _))
      · intro c; exact Subalgebra.algebraMap_mem _ c
      · intro x y _ _ hx hy; exact add_mem hx hy
      · intro x y _ _ hx hy; exact mul_mem hx hy
    have hspan_mem : ∀ x : B_sub, x ∈ Submodule.span A₁ (u : Set B_sub) →
        (⟨x.1, x.2⟩ : B) ∈ Algebra.adjoin k (genB : Set B) := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro y hy
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, hy, rfl⟩)))
      · exact zero_mem _
      · intro y z _ _ hy hz; exact add_mem hy hz
      · intro a y _ hy
        have hmul : (⟨(a • y).1, (a • y).2⟩ : B) =
            (⟨a.1, algebraMap_mem B_sub a⟩ : B) * (⟨y.1, y.2⟩ : B) := rfl
        rw [hmul]
        exact mul_mem (hA₁_sub a) hy
    exact hspan_mem ⟨b.1, b.2⟩ hb_span
  have hFrac_Bsub : IsFractionRing B_sub F :=
    IsIntegralClosure.isFractionRing_of_finite_extension A₁ K F (integralClosure A₁ F)
  have hFrac_B : IsFractionRing B F := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      have hy : (y : B) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
      exact isUnit_iff_ne_zero.mpr fun h0 => hy (Subtype.ext h0)
    · intro x
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors B_sub) x
      have hb0 : (b : B_sub) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
      have hbB0 : (⟨b.1.1, b.1.2⟩ : B) ≠ 0 := fun h => hb0 (Subtype.ext (congrArg Subtype.val h))
      refine ⟨(⟨a.1, a.2⟩, ⟨⟨b.1.1, b.1.2⟩, mem_nonZeroDivisors_iff_ne_zero.mpr hbB0⟩), hab⟩
    · intro x y hxy
      exact ⟨1, by simp [Subtype.ext (show (x : F) = (y : F) from hxy)]⟩
  exact ValuationSubring.hasLocalUniformization_of_isRegularRing 𝒪 B hB_in_O

set_option maxHeartbeats 800000 in
/-- Move a separating transcendental into the valuation ring by inverting if needed. -/
lemma hasLocalUniformization_of_separating_element
    (k F : Type) [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪)
    (t₀ : F) (ht₀_indep : ¬ IsAlgebraic k t₀)
    (hfin : FiniteDimensional (IntermediateField.adjoin k ({t₀} : Set F)) F)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k ({t₀} : Set F)) F) :
    𝒪.HasLocalUniformization k := by
  classical
  let t : F := if t₀ ∈ 𝒪 then t₀ else t₀⁻¹
  have ht_in : t ∈ 𝒪 := by
    dsimp only [t]
    split_ifs with h
    · exact h
    · exact (𝒪.mem_or_inv_mem t₀).resolve_left h
  have hK_eq : IntermediateField.adjoin k ({t} : Set F) =
      IntermediateField.adjoin k ({t₀} : Set F) := by
    dsimp only [t]
    split_ifs
    · rfl
    · apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact (IntermediateField.adjoin k ({t₀} : Set F)).inv_mem
          (IntermediateField.subset_adjoin k _ (Set.mem_singleton t₀))
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        simpa using (IntermediateField.adjoin k ({t₀⁻¹} : Set F)).inv_mem
          (IntermediateField.subset_adjoin k _ (Set.mem_singleton t₀⁻¹))
  have ht_trans : ¬ IsAlgebraic k t := by
    intro halg
    have : Algebra.IsAlgebraic k (IntermediateField.adjoin k ({t} : Set F)) :=
      IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have ht₀_mem : t₀ ∈ IntermediateField.adjoin k ({t} : Set F) := by
      rw [hK_eq]
      exact IntermediateField.subset_adjoin k _ (Set.mem_singleton t₀)
    have ht₀_alg : IsAlgebraic k (⟨t₀, ht₀_mem⟩ : IntermediateField.adjoin k ({t} : Set F)) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact ht₀_indep (ht₀_alg.algHom (IntermediateField.val _))
  have hfin_t : FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F := by
    rw [hK_eq]
    exact hfin
  have hsep_t : Algebra.IsSeparable (IntermediateField.adjoin k ({t} : Set F)) F := by
    rw [hK_eq]
    exact hsep
  have : FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F := hfin_t
  have : Algebra.IsSeparable (IntermediateField.adjoin k ({t} : Set F)) F := hsep_t
  exact hasLocalUniformization_of_separating k F 𝒪 hk t ht_in ht_trans

/-- Inseparably generated curves: transcendence degree one, positive characteristic,
and no separating transcendental element. -/
def H1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (𝒪 : ValuationSubring F) (_ : ∀ x : k, algebraMap k F x ∈ 𝒪),
    𝒪 ≠ ⊤ → Algebra.trdeg k F = 1 →
    (¬ ∃ t : F, ¬ IsAlgebraic k t ∧
      FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F ∧
      Algebra.IsSeparable (IntermediateField.adjoin k ({t} : Set F)) F) →
    𝒪.HasLocalUniformization k

/-- Surfaces: transcendence degree exactly two, positive characteristic. -/
def H2 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (𝒪 : ValuationSubring F) (_ : ∀ x : k, algebraMap k F x ∈ 𝒪),
    𝒪 ≠ ⊤ → Algebra.trdeg k F = 2 →
    𝒪.HasLocalUniformization k

/-- Threefolds: transcendence degree exactly three, positive characteristic. -/
def H3 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (𝒪 : ValuationSubring F) (_ : ∀ x : k, algebraMap k F x ∈ 𝒪),
    𝒪 ≠ ⊤ → Algebra.trdeg k F = 3 →
    𝒪.HasLocalUniformization k

theorem main : H1 → H2 → H3 →
    OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1.H2 := by
  intro hinsep hsurf hthree k F _ _ _ _ p _ _ 𝒪 hk hne h1le h3le
  have hlt : Algebra.trdeg k F < Cardinal.aleph0 := trdeg_lt_aleph0 k F
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
  rw [hm] at h1le h3le
  have h1m : 1 ≤ m := by exact_mod_cast h1le
  have h3m : m ≤ 3 := by exact_mod_cast h3le
  by_cases hm1 : m = 1
  · have htr1 : Algebra.trdeg k F = 1 := hm.trans (by exact_mod_cast hm1)
    by_cases hsep :
        ∃ t : F, ¬ IsAlgebraic k t ∧
          FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F ∧
          Algebra.IsSeparable (IntermediateField.adjoin k ({t} : Set F)) F
    · obtain ⟨t, ht, hfin, hsepi⟩ := hsep
      exact hasLocalUniformization_of_separating_element k F 𝒪 hk t ht hfin hsepi
    · exact hinsep k F p 𝒪 hk hne htr1 hsep
  · by_cases hm2 : m = 2
    · have htr2 : Algebra.trdeg k F = 2 := hm.trans (by exact_mod_cast hm2)
      exact hsurf k F p 𝒪 hk hne htr2
    · have hm3 : m = 3 := by omega
      have htr3 : Algebra.trdeg k F = 3 := hm.trans (by exact_mod_cast hm3)
      exact hthree k F p 𝒪 hk hne htr3

end OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R1
