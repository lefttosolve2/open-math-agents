import OMAStatements.S_mo_45096
import Mathlib

/-! Proof. For each `n ≤ 20`, either `n! + 1` is an explicit square (`4! + 1 = 5²`, `5! + 1 = 11²`,
`7! + 1 = 71²`), or `k² < n! + 1 < (k + 1)²` for `k = ⌊√(n! + 1)⌋`, so `n! + 1` is not a square.
Each inequality is a closed numeral comparison checked by `decide`. -/

namespace OMA.P45096

/-- A number strictly between consecutive squares is not a square. -/
lemma not_sq (N k : ℕ) (h1 : k ^ 2 < N) (h2 : N < (k + 1) ^ 2) : ¬ ∃ m : ℕ, N = m ^ 2 := by
  rintro ⟨m, rfl⟩
  have a : k < m := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
  have b : m < k + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  omega

end OMA.P45096

theorem OMA.solution : type_of% @OMA.S_mo_45096.main := by
  intro n hn
  interval_cases n
  · exact iff_of_false (OMA.P45096.not_sq _ 1 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 1 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 1 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 2 (by decide) (by decide)) (by norm_num)
  · exact iff_of_true ⟨5, by decide⟩ (by norm_num)
  · exact iff_of_true ⟨11, by decide⟩ (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 26 (by decide) (by decide)) (by norm_num)
  · exact iff_of_true ⟨71, by decide⟩ (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 200 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 602 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 1904 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 6317 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 21886 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 78911 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 295259 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 1143535 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 4574143 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 18859677 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 80014834 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 348776576 (by decide) (by decide)) (by norm_num)
  · exact iff_of_false (OMA.P45096.not_sq _ 1559776268 (by decide) (by decide)) (by norm_num)
