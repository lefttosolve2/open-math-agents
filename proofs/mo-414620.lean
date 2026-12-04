import OMAStatements.S_mo_414620

namespace OMA.P_mo_414620

open OMA.S_mo_414620
open scoped BigOperators
open MeasureTheory

theorem solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ _ φ hφ U _ _ hU
  constructor
  · intro hclosed
    by_contra hk
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hμ_in : InFamily μ φ U μ := by
      refine ⟨inferInstance, 1, one_pos, 0, hU, ?_⟩
      unfold exponentialTilt
      simp
    -- For every b : Fin k → ℝ, dirac b is in the family, hence dirac b ≪ μ, so μ {b} > 0
    have hpos_atom : ∀ b : Fin k → ℝ, 0 < μ {b} := by
      intro b
      have hmap_in := hclosed μ hμ_in 0 b
      have hdirac : μ.map (fun x : Fin k → ℝ => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + b) =
          Measure.dirac b := by
        simp only [LinearMap.zero_apply, zero_add]
        rw [Measure.map_const, measure_univ, one_smul]
      rw [hdirac] at hmap_in
      rcases hmap_in with ⟨_, C, _, x, _, hEq⟩
      have hlt : μ {b} ≠ 0 := by
        intro h0
        have h1 : (Measure.dirac b) {b} = 1 := by simp
        rw [hEq, exponentialTilt, withDensity_apply _ (measurableSet_singleton b)] at h1
        have h2 : ∫⁻ ω in {b}, ENNReal.ofReal (C * Real.exp (-∑ i, x i * φ i ω)) ∂μ = 0 := by
          rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
        rw [h2] at h1
        exact zero_ne_one h1
      exact pos_iff_ne_zero.mpr hlt
    -- Embed ℝ into Fin k → ℝ via b(t) = fun _ => t
    let emb : ℝ → (Fin k → ℝ) := fun t _ => t
    have hemb_inj : Function.Injective emb := by
      intro s t hst
      exact congrFun hst ⟨0, hkpos⟩
    -- Every real t has μ {emb t} > 0, hence ∃ m : ℕ, 1 / (m + 1) ≤ μ {emb t}
    have hex : ∀ t : ℝ, ∃ m : ℕ, ((m + 1 : ℕ) : ENNReal)⁻¹ ≤ μ {emb t} := by
      intro t
      have hpos := hpos_atom (emb t)
      rcases ENNReal.exists_inv_nat_lt (ne_of_gt hpos) with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hle : ((m + 1 : ℕ) : ENNReal)⁻¹ ≤ (m : ENNReal)⁻¹ := by
        by_cases hm0 : m = 0
        · subst hm0; simp
        · exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ m)
      exact le_of_lt (lt_of_le_of_lt hle hm)
    -- By uncountability of ℝ, some fiber S_m is infinite
    have hunc : ¬ Set.Countable (Set.univ : Set ℝ) := by
      intro hc
      exact not_countable (Set.countable_univ_iff.mp hc)
    have hnotall : ∃ m : ℕ, ¬ ({t : ℝ | ((m + 1 : ℕ) : ENNReal)⁻¹ ≤ μ {emb t}}).Finite := by
      by_contra hall
      push Not at hall
      have hcov : (Set.univ : Set ℝ) = ⋃ m : ℕ, {t : ℝ | ((m + 1 : ℕ) : ENNReal)⁻¹ ≤ μ {emb t}} := by
        ext t
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
        exact hex t
      apply hunc
      rw [hcov]
      exact Set.countable_iUnion fun m => (hall m).countable
    rcases hnotall with ⟨m, hinf⟩
    have hinf' : ({t : ℝ | ((m + 1 : ℕ) : ENNReal)⁻¹ ≤ μ {emb t}}).Infinite := hinf
    rcases hinf'.exists_subset_card_eq (m + 2) with ⟨F, hFsub, hFcard⟩
    have hdisj : Set.PairwiseDisjoint (F : Set ℝ) (fun t => ({emb t} : Set (Fin k → ℝ))) := by
      intro s _ t _ hst
      change Disjoint ({emb s} : Set (Fin k → ℝ)) {emb t}
      rw [Set.disjoint_singleton]
      exact fun h => hst (hemb_inj h)
    have hsum_le : ∑ t ∈ F, μ {emb t} ≤ μ Set.univ := by
      rw [← measure_biUnion_finset hdisj (fun t _ => measurableSet_singleton (emb t))]
      exact measure_mono (Set.subset_univ _)
    have hlower : ((m + 2 : ℕ) : ENNReal) * ((m + 1 : ℕ) : ENNReal)⁻¹ ≤ ∑ t ∈ F, μ {emb t} := by
      calc ((m + 2 : ℕ) : ENNReal) * ((m + 1 : ℕ) : ENNReal)⁻¹
          = ∑ _t ∈ F, ((m + 1 : ℕ) : ENNReal)⁻¹ := by
              rw [Finset.sum_const, hFcard, nsmul_eq_mul]
        _ ≤ ∑ t ∈ F, μ {emb t} := Finset.sum_le_sum fun t ht => hFsub ht
    rw [measure_univ] at hsum_le
    have hle1 : ((m + 2 : ℕ) : ENNReal) * ((m + 1 : ℕ) : ENNReal)⁻¹ ≤ 1 := hlower.trans hsum_le
    have hmul : ((m + 2 : ℕ) : ENNReal) * ((m + 1 : ℕ) : ENNReal)⁻¹ * ((m + 1 : ℕ) : ENNReal) ≤
        1 * ((m + 1 : ℕ) : ENNReal) := mul_le_mul_of_nonneg_right hle1 (by positivity)
    have hne0 : ((m + 1 : ℕ) : ENNReal) ≠ 0 := by simp
    have hneT : ((m + 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [mul_assoc, ENNReal.inv_mul_cancel hne0 hneT, mul_one, one_mul] at hmul
    have hnat : m + 2 ≤ m + 1 := by exact_mod_cast hmul
    omega
  · rintro rfl ν hν A b
    have hmap_prob : IsProbabilityMeasure (ν.map (fun x : Fin 0 → ℝ => A x + b)) := by
      have := hν.1
      exact Measure.isProbabilityMeasure_map (by fun_prop)
    refine ⟨hmap_prob, 1, one_pos, 0, hU, ?_⟩
    unfold exponentialTilt
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, Real.exp_zero, mul_one,
      ENNReal.ofReal_one]
    have hwd : μ.withDensity (fun _ => 1) = μ := withDensity_one
    rw [hwd]
    ext s _
    have huniv : s = ∅ ∨ s = Set.univ := by
      by_cases hne : s.Nonempty
      · right
        ext x
        simp only [Set.mem_univ, iff_true]
        rcases hne with ⟨y, hy⟩
        rwa [Subsingleton.elim x y]
      · left
        exact Set.not_nonempty_iff_eq_empty.mp hne
    rcases huniv with rfl | rfl
    · simp
    · rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
        hν.1.measure_univ, measure_univ]

end OMA.P_mo_414620

theorem OMA.solution : type_of% @OMA.S_mo_414620.main :=
  OMA.P_mo_414620.solution
