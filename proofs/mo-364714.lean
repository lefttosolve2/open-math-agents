import OMAStatements.S_mo_364714
import Mathlib
open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_364714.main := by
  intro e he
  classical
  let P : Fin 3 → Submodule ℝ (Fin 3 → ℝ) := fun i =>
    { carrier := {w | dotProduct (e i) w = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at *
        rw [dotProduct_add, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_setOf_eq] at *
        rw [dotProduct_smul, ha, smul_zero] }
  have hP : ∀ i, P i ≠ ⊤ := by
    intro i h
    have : e i ∈ P i := by rw [h]; trivial
    have h1 : dotProduct (e i) (e i) = 0 := this
    rw [he i] at h1
    exact one_ne_zero h1
  have hcov : ⋃ i, (P i : Set (Fin 3 → ℝ)) ≠ Set.univ := by
    intro h
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    exact hP i hi
  obtain ⟨w, hw⟩ : ∃ w, w ∉ ⋃ i, (P i : Set (Fin 3 → ℝ)) := by
    by_contra hc
    push_neg at hc
    exact hcov (Set.eq_univ_of_forall hc)
  simp only [Set.mem_iUnion, not_exists] at hw
  have hw' : ∀ i, dotProduct (e i) w ≠ 0 := fun i => hw i
  have hw0 : w ≠ 0 := by
    intro h
    apply hw' 0
    rw [h, dotProduct_zero]
  have hpos : 0 < dotProduct w w := by
    rcases (dotProduct_self_star_nonneg w).lt_or_eq with h | h
    · simpa using h
    · exfalso
      apply hw0
      have : dotProduct (star w) w = 0 := h.symm
      simpa using (dotProduct_star_self_eq_zero (v := w)).mp (by simpa [dotProduct_comm] using this)
  set c : ℝ := 1 / Real.sqrt (dotProduct w w)
  have hc : c ≠ 0 := by
    have : 0 < Real.sqrt (dotProduct w w) := Real.sqrt_pos.mpr hpos
    positivity
  set u : Fin 3 → ℝ := c • w
  have hu : dotProduct u u = 1 := by
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hs := Real.mul_self_sqrt hpos.le
    have hs0 : Real.sqrt (dotProduct w w) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [c]
    field_simp
    linarith
  have hu' : ∀ i, dotProduct (e i) u ≠ 0 := by
    intro i
    simp only [u, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hc (hw' i)
  refine ⟨fun _ => 0, (0, u, 0), (0, -u, 0), ?_, ?_, ?_⟩
  · intro h
    have h2 : u = -u := congrArg (fun x => x.2.1) h
    have : u = 0 := by
      have : (2:ℝ) • u = 0 := by rw [two_smul]; nth_rewrite 2 [h2]; simp
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    rw [this, dotProduct_zero] at hu
    exact zero_ne_one hu
  · refine ⟨by simp, hu, fun i => ⟨hu' i, by simp⟩⟩
  · refine ⟨by simp, by simpa using hu, fun i => ⟨by simpa using hu' i, by simp⟩⟩
