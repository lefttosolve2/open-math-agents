import OMAReductions.R_Erdos935_erdos_935_parts_i_R2
import Mathlib

-- READY step Erdos935.erdos_935.parts.i.R2.H1 | PR 116171 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s13x

lemma choose_j (ε : ℝ) (hε : 0 < ε) : ∃ j : ℕ, 1 ≤ j ∧ 1 / (j : ℝ) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  refine ⟨m + 1, by omega, ?_⟩
  have : 1 / ε < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at this
  linarith

lemma root_bound (Q n j : ℕ) (hj : 1 ≤ j) (h : Q ^ j < n ^ (2 * j + 1)) :
    (Q : ℝ) < (n : ℝ) ^ (2 + 1 / (j : ℝ)) := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have h' : (Q : ℝ) ^ j < (n : ℝ) ^ (2 * j + 1) := by exact_mod_cast h
  have e : ((n : ℝ) ^ (2 + 1 / (j : ℝ))) ^ j = (n : ℝ) ^ (2 * j + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [show (2 + 1 / (j : ℝ)) * (j : ℝ) = ((2 * j + 1 : ℕ) : ℝ) by
      push_cast; field_simp]
    rw [Real.rpow_natCast]
  rw [← e] at h'
  exact lt_of_pow_lt_pow_left₀ j (by positivity) h'

end LB3s13x

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_i_R2.H1 := by
  intro h ε hε ℓ hℓ
  obtain ⟨j, hj, hjε⟩ := LB3s13x.choose_j ε hε
  filter_upwards [h j hj ℓ hℓ, Filter.eventually_ge_atTop 1] with n hn hn1
  have h1 := LB3s13x.root_bound _ n j hj hn
  refine lt_of_lt_of_le h1 ?_
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast hn1
  · linarith
