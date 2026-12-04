import OMAStatements.S_mo_282319

namespace OMA.P_mo_282319

open OMA.S_mo_282319

theorem solution : ∀ (N : ℕ),
    (∑ k ∈ Finset.range N, (1:ℝ) / (((k:ℝ)+2)^2-1)) =
      3/4 - 1/(2*((N:ℝ)+1)) - 1/(2*((N:ℝ)+2)) := by
  intro N
  induction N with
  | zero =>
    simp
    norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (N : ℝ) + 3 ≠ 0 := by positivity
    have h4 : ((N : ℝ) + 2) ^ 2 - 1 = ((N : ℝ) + 1) * ((N : ℝ) + 3) := by ring
    rw [h4]
    field_simp [h1, h2, h3]
    ring

end OMA.P_mo_282319

theorem OMA.solution : type_of% @OMA.S_mo_282319.main := OMA.P_mo_282319.solution
