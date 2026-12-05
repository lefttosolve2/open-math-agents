import OMAStatements.S_mo_414620

open OMA.S_mo_414620

namespace OMA.P_mo_414620
end OMA.P_mo_414620

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ _ φ hφ U _ _ hU
  constructor
  · intro h
    by_contra hk
    have hμ : InFamily μ φ U μ :=
      ⟨inferInstance, 1, one_pos, 0, hU, by simp [exponentialTilt]⟩
    have hac : ∀ c : Fin k → ℝ, μ ≪ Measure.dirac c := by
      intro c
      obtain ⟨-, C, hC, x, -, heq⟩ := h μ hμ 0 c
      have hm : μ.map (fun y => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) y + c)
          = Measure.dirac c := by
        simp [Measure.map_const]
      rw [hm] at heq
      rw [heq]
      unfold exponentialTilt
      apply withDensity_absolutelyContinuous'
      · have : Measurable fun ω : Fin k → ℝ => ∑ i, x i * φ i ω :=
          Finset.measurable_sum _ (fun i _ => (hφ i).const_mul _)
        exact (ENNReal.measurable_ofReal.comp
          ((this.neg.exp).const_mul C)).aemeasurable
      · refine Filter.Eventually.of_forall (fun ω => ?_)
        have : 0 < C * Real.exp (-∑ i, x i * φ i ω) := mul_pos hC (Real.exp_pos _)
        simpa using this
    have hz : ∀ c : Fin k → ℝ, μ {c}ᶜ = 0 := fun c =>
      hac c (by rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp)
    let b : Fin k → ℝ := fun _ => 1
    have hb : b ≠ 0 := by
      intro hb0
      have := congrFun hb0 ⟨0, Nat.pos_of_ne_zero hk⟩
      simp [b] at this
    have h1 : μ Set.univ ≤ μ ({(0 : Fin k → ℝ)}ᶜ ∪ {b}ᶜ) := by
      apply measure_mono
      intro y _
      by_cases hy : y = 0
      · right
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [hy]; exact fun h => hb h.symm
      · left; exact hy
    have h2 := (h1.trans (measure_union_le _ _))
    rw [hz, hz, measure_univ] at h2
    simp at h2
  · intro hk
    subst hk
    intro ν hν A b
    have : (fun x : Fin 0 → ℝ => A x + b) = id := funext fun x => Subsingleton.elim _ _
    rw [this, Measure.map_id]
    exact hν
