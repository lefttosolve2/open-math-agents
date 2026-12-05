import OMAStatements.S_mo_271626
import Mathlib

namespace OMA.P271626

/-- Odd coordinates of a feasible point with `x 3 = 0`: each odd index follows the
choice `x (4k+5) = x (4k+7)`, which forces `x (8k+11) = x (4k+3)` and
`x (8k+15) = x (2k+1)`. -/
noncomputable def w : ℕ → ℝ
  | m =>
    if h : m < 11 then (if m = 5 ∨ m = 7 then 1 else 0)
    else if h3 : m % 8 = 3 then w ((m - 5) / 2)
    else if h7 : m % 8 = 7 then w ((m - 11) / 4)
    else if h1 : m % 8 = 1 then w ((m - 3) / 2)
    else if h5 : m % 8 = 5 then w ((m - 9) / 4)
    else 0
  termination_by m => m
  decreasing_by all_goals omega

lemma w_bd (m : ℕ) : 0 ≤ w m ∧ w m ≤ 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [w]
    split_ifs <;> first | exact ih _ (by omega) | norm_num

lemma w1 : w 1 = 0 := by rw [w]; norm_num
lemma w3 : w 3 = 0 := by rw [w]; norm_num
lemma w5 : w 5 = 1 := by rw [w]; norm_num
lemma w7 : w 7 = 1 := by rw [w]; norm_num
lemma w9 : w 9 = 0 := by rw [w]; norm_num
lemma w11 : w 11 = 0 := by
  rw [w]
  split_ifs <;> first | omega | simpa using w3

lemma L1 (k : ℕ) : w (8 * k + 11) = w (4 * k + 3) := by
  conv_lhs => rw [w]
  split_ifs <;> first | omega | (congr 1; done) | (congr 1; omega)

lemma L2 (k : ℕ) : w (8 * k + 15) = w (2 * k + 1) := by
  conv_lhs => rw [w]
  split_ifs <;> first | omega | (congr 1; done) | (congr 1; omega)

lemma L3 (k : ℕ) : w (4 * k + 5) = w (4 * k + 7) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp [w5, w7]
    · norm_num [w9, w11]
  · conv_lhs => rw [w]
    conv_rhs => rw [w]
    split_ifs <;> first | omega | (congr 1; done) | (congr 1; omega)

noncomputable def x (n : ℕ) : ℝ := if n % 2 = 1 then w n else 1 - w (n - 1)

lemma xo (m : ℕ) (h : m % 2 = 1) : x m = w m := if_pos h

lemma xe (k : ℕ) : x (2 * k + 2) = 1 - w (2 * k + 1) := by
  rw [x, if_neg (by omega)]
  congr 2

end OMA.P271626

open OMA.P271626 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271626.main) := by
  intro h
  have hf : OMA.S_mo_271626.Feasible x := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      unfold x
      split_ifs
      · exact (w_bd _).1
      · linarith [(w_bd (n + 1 - 1)).2]
    · intro k
      rw [xo (2 * k + 1) (by omega), xe]
      ring
    · rw [xo 1 (by norm_num), xo 3 (by norm_num), w1, w3]; norm_num
    · rw [xo 1 (by norm_num), xo 3 (by norm_num), xo 7 (by norm_num), w1, w3, w7]; norm_num
    · intro k
      rw [xo (4 * k + 3) (by omega), xo (4 * k + 5) (by omega), xo (4 * k + 7) (by omega),
        xo (8 * k + 11) (by omega), L1, L3]
      ring
    · intro k
      rw [xo (2 * k + 1) (by omega), xo (4 * k + 5) (by omega), xo (4 * k + 7) (by omega),
        xo (8 * k + 15) (by omega), L2, L3]
      ring
  have h3 := h x hf
  rw [xo 3 (by norm_num), w3] at h3
  norm_num at h3
