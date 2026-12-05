import OMAStatements.S_mo_267220

namespace OMA.P_mo_267220

open MeasureTheory Filter

private abbrev X := ↥({(0 : ℝ), 1} : Set ℝ)

private def p0 : X := ⟨0, by simp⟩

private def p1 : X := ⟨1, by simp⟩

private lemma p0_ne_p1 : p0 ≠ p1 := fun h => by
  have h0 := congrArg Subtype.val h
  norm_num [p0, p1] at h0

private lemma x_cases (x : X) : x = p0 ∨ x = p1 := by
  obtain ⟨x, hx⟩ := x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · left; rfl
  · right; rfl

private lemma compl_singleton_p1 : ({p1} : Set X)ᶜ = {p0} := by
  ext x; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  rcases x_cases x with rfl | rfl <;> simp [p0_ne_p1, p0_ne_p1.symm]

/-- On the two-point space, `ν {p0} + ν {p1} = 1` for every probability measure. -/
private lemma mass_split {ν : ProbabilityMeasure X} :
    (ν : Measure X) {p0} + (ν : Measure X) {p1} = 1 := by
  have h := measure_add_measure_compl (μ := (ν : Measure X)) (MeasurableSet.singleton p1)
  rw [compl_singleton_p1, measure_univ, add_comm] at h
  exact h

/-- A point of full mass carries the whole measure. -/
private lemma dirac_apply_all {ν : ProbabilityMeasure X} {q : X} (h : (ν : Measure X) {q} = 1) :
    ∀ s, MeasurableSet s → (ν : Measure X) s = (Measure.dirac q) s := by
  intro s hs
  have hν1 : (ν : Measure X) Set.univ = 1 := measure_univ
  by_cases hq : q ∈ s
  · rw [Measure.dirac_apply_of_mem hq]
    exact le_antisymm (by rw [← hν1]; exact measure_mono (Set.subset_univ s))
      (by rw [← h]; exact measure_mono (Set.singleton_subset_iff.mpr hq))
  · rw [Measure.dirac_apply' q hs, Set.indicator_of_notMem hq]
    have hc : (ν : Measure X) {q}ᶜ = 0 := by
      rw [measure_compl (MeasurableSet.singleton q) (by simp), hν1, h, tsub_self]
    have hsub : s ⊆ {q}ᶜ := fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rintro rfl
      exact hq hx
    exact le_antisymm (hc ▸ measure_mono hsub) zero_le

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_267220.main) := by
  intro hmain
  let T : X ≃ₜ X := Homeomorph.refl X
  have hsub := hmain X T
  let δ0 : ProbabilityMeasure X := ⟨Measure.dirac p0, inferInstance⟩
  let δ1 : ProbabilityMeasure X := ⟨Measure.dirac p1, inferInstance⟩
  let μ0 : Measure X := (1 / 2 : ENNReal) • Measure.dirac p0 +
    (1 / 2 : ENNReal) • Measure.dirac p1
  have hμ0_prob : IsProbabilityMeasure μ0 := by
    refine ⟨?_⟩
    simp [μ0, ENNReal.inv_two_add_inv_two]
  let μ : ProbabilityMeasure X := ⟨μ0, hμ0_prob⟩
  have hμ_inv : MeasurePreserving T (μ : Measure X) (μ : Measure X) :=
    MeasurePreserving.id (μ : Measure X)
  have hS_sub : {ν : ProbabilityMeasure X | Ergodic T (ν : Measure X)} ⊆
      ({δ0, δ1} : Set (ProbabilityMeasure X)) := by
    intro ν hν
    have hinv : T ⁻¹' ({p1} : Set X) = {p1} := rfl
    rcases hν.toPreErgodic.measure_self_or_compl_eq_zero (MeasurableSet.singleton p1) hinv
      with h | h
    · have hsp := mass_split (ν := ν)
      rw [h, add_zero] at hsp
      left
      ext s hs
      exact dirac_apply_all hsp s hs
    · have h0 : (ν : Measure X) {p0} = 0 := by rw [← compl_singleton_p1]; exact h
      have hsp := mass_split (ν := ν)
      rw [h0, zero_add] at hsp
      right
      ext s hs
      exact dirac_apply_all hsp s hs
  have hclosed : IsClosed ({δ0, δ1} : Set (ProbabilityMeasure X)) :=
    ((Set.finite_singleton δ1).insert δ0).isClosed
  have hμ_mem : μ ∈ ({δ0, δ1} : Set (ProbabilityMeasure X)) :=
    closure_minimal hS_sub hclosed (hsub hμ_inv)
  rcases hμ_mem with h | h
  · have := congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X) {p1}) h
    simp [μ, μ0, δ0, p0_ne_p1.symm] at this
  · have := congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X) {p0}) h
    simp [μ, μ0, δ1, p0_ne_p1] at this

end OMA.P_mo_267220

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267220.main) := OMA.P_mo_267220.disproof_aux