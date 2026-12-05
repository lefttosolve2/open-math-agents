import OMAStatements.S_mo_267209
import Mathlib

-- Proof against a statement another account has sent (pull request 154612); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267209.main)`.

lemma inv_bound (x k : ℕ) (hk : 0 < k) (h : k ≤ x) : (1 : ℚ) / x ≤ 1 / k :=
  one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast h)

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  refine ⟨?_, by norm_num⟩
  intro p q r hp hpq hqr h
  rcases Nat.lt_or_ge p 4 with hp4 | hp4
  · rcases Nat.lt_or_ge q 7 with hq7 | hq7
    · rcases Nat.lt_or_ge r 7 with hr7 | hr7
      · interval_cases p <;> interval_cases q <;> interval_cases r <;> (try norm_num at h) <;> norm_num
      · have b3 := inv_bound r 7 (by norm_num) hr7
        have b0 : (0 : ℚ) ≤ 1 / (r : ℚ) := by positivity
        interval_cases p <;> interval_cases q <;> (try norm_num at h b3) <;> norm_num <;> linarith
    · have b1 := inv_bound p 2 (by norm_num) hp
      have b2 := inv_bound q 7 (by norm_num) hq7
      have b3 := inv_bound r 7 (by norm_num) (le_trans hq7 hqr)
      norm_num at b1 b2 b3 ⊢
      linarith
  · have b1 := inv_bound p 4 (by norm_num) hp4
    have b2 := inv_bound q 4 (by norm_num) (le_trans hp4 hpq)
    have b3 := inv_bound r 4 (by norm_num) (le_trans (le_trans hp4 hpq) hqr)
    norm_num at b1 b2 b3 ⊢
    linarith
