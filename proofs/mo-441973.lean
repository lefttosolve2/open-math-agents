import OMAStatements.S_mo_441973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · have h1 : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      hasDerivAt_pow 2 (0 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x - 1) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).sub_const 1
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 * (x - 1))
        ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * ((0 : ℝ) - 1) + (0 : ℝ) ^ 2 * 1) 0 :=
      h1.mul h2
    have h4 : HasDerivAt (fun x : ℝ => (0 : ℝ) ^ 2 - x ^ 2 * (x - 1))
        (-((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * ((0 : ℝ) - 1) + (0 : ℝ) ^ 2 * 1)) 0 :=
      h3.const_sub ((0 : ℝ) ^ 2)
    exact h4.congr_deriv (by norm_num)
  · have h1 : HasDerivAt (fun y : ℝ => y ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      hasDerivAt_pow 2 (0 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 - (0 : ℝ) ^ 2 * (0 - 1))
        ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      h1.sub_const ((0 : ℝ) ^ 2 * (0 - 1))
    exact h2.congr_deriv (by norm_num)
