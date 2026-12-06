import OMAStatements.S_mo_304145

namespace OMA.P_mo_304145

open OMA.S_mo_304145 MeasureTheory

private lemma not_memLp_const {c : ℝ} (hc : c ≠ 0) :
    ¬ MemLp (fun _ : ℝ => c) 2 (volume : Measure ℝ) := by
  simp [memLp_const_iff, hc]

private lemma fracConst_zero (c s x : ℝ) : fracConst c s x = 0 := by
  have hnum : ∀ y : ℝ, (2 * c - c - c) / |y| ^ (1 + 2 * s) = 0 := fun y => by
    rw [show 2 * c - c - c = 0 by ring, zero_div]
  simp [fracConst, hnum]

end OMA.P_mo_304145

open OMA.S_mo_304145 OMA.P_mo_304145 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s _ _
  refine ⟨not_memLp_const one_ne_zero, not_memLp_const two_ne_zero, ?_, ?_, ?_⟩
  · simp [fracConst_zero]
  · simp [fracConst_zero]
  · simp [fracConst_zero]
