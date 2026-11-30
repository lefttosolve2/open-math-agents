import OMAStatements.S_oeis_a215719
import Mathlib

namespace OMA.P_oeis_a215719
open OMA.S_oeis_a215719

theorem wheel_ge (i : ℕ) : 2 ≤ wheel i := by
  unfold wheel
  have h := Nat.mod_lt i (show 8 > 0 by norm_num)
  generalize i % 8 = m at h
  interval_cases m <;> simp

theorem cp23 : consecutivePrimes 2 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun r h1 h2 => by omega⟩

theorem cp35 : consecutivePrimes 3 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun r h1 h2 => ?_⟩
  interval_cases r; norm_num

theorem cp57 : consecutivePrimes 5 7 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun r h1 h2 => ?_⟩
  interval_cases r; norm_num

end OMA.P_oeis_a215719

open OMA.S_oeis_a215719 OMA.P_oeis_a215719 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215719.main) := by
  intro h
  obtain ⟨i, a, b, c, ha, -, -, hsum, -, -⟩ := h 2 3 5 7 cp23 cp35 cp57
  have hge : 2 * a ≤ ∑ j ∈ Finset.range a, wheel (i + j) := by
    calc 2 * a = ∑ j ∈ Finset.range a, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => wheel_ge _)
  omega
