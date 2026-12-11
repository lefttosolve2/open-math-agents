import OMAStatements.S_mse_3557839
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3557839.main := by
  intro X S hS hX
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range N, (7 * X (n + 1) + X n) = 8 * ∑ n ∈ Finset.range N, X n + 7 * X N - 7 * X 0 := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  refine ⟨(S - 7 * 0 + 7 * X 0) / 8, ?_⟩
  have h := ((hS.sub (hX.const_mul 7)).add_const (7 * X 0)).div_const 8
  refine h.congr (fun N => ?_)
  rw [key]
  ring
