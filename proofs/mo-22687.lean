import OMAStatements.S_mo_22687
import Mathlib

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by
  intro H
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    intro x
    simpa [pow_two] using (hasDerivAt_pow 2 x)
  have hbound : ∃ m : ℝ, ∀ x : ℝ, m ≤ (fun y : ℝ => y ^ 2) x := by
    refine ⟨0, ?_⟩
    intro x
    positivity
  have hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
      |(2 * x) - 2 * y| ≤ L * |x - y| := by
    refine ⟨2, by norm_num, ?_⟩
    intro x y
    rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul]
    norm_num
  have h := H (fun y : ℝ => y ^ 2) (fun y : ℝ => 2 * y) hderiv hbound hlip
  have hw : S_mo_22687.StrongWolfe (fun y : ℝ => y ^ 2) (fun y : ℝ => 2 * y)
      (1 / 10) (9 / 10) 1 (-(2 * 1)) (1 / 4) := by
    norm_num [S_mo_22687.StrongWolfe]
  have hc := h (1 / 10) (9 / 10) 1 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw
    (-1 / 2)
  dsimp at hc
  rcases hc with hz | ⟨a, ha, hn⟩
  · norm_num at hz
  · norm_num at hn
