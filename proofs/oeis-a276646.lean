import OMAStatements.S_oeis_a276646
import Mathlib.Tactic

open Finset OMA.S_oeis_a276646

theorem OMA.solution : type_of% @OMA.S_oeis_a276646.main := fun n hn => by
  have so (a : ℚ) (m : ℕ) : (∑ j ∈ range m, (a + j)) = m * (2 * a + m - 1) / 2 := by
    induction m with | zero => simp | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have bb (d m : ℕ) (hm : m ≤ 9 * 10 ^ d) : (∑ j ∈ range m, decimalFraction (10 ^ d + j)) ≤ (11 / 20 : ℚ) * m := by
    let b := 10 ^ d
    have hb : 0 < (b : ℚ) := by positivity
    have hs : (m : ℚ) ≤ 9 * b := by exact_mod_cast hm
    have ht (j : ℕ) (hj : j ∈ range m) : decimalFraction (b + j) = ((b : ℚ) + j) / (b * 10) := by
      have hj' := mem_range.mp hj
      have hl : Nat.log 10 (b + j) = d := Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _)
        (by rw [pow_succ]; change b + j < b * 10; change m ≤ 9 * b at hm; omega)
      simp [decimalFraction, hl, pow_succ, b]
    change (∑ j ∈ range m, decimalFraction (b + j)) ≤ _
    rw [sum_congr rfl ht, ← sum_div, so]
    exact (div_le_iff₀ (by positivity : (0 : ℚ) < b * 10)).2 <| by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) m) (sub_nonneg.mpr hs)]
  have pb (n : ℕ) : (∑ i ∈ range n, decimalFraction (i + 1)) ≤ (11 / 20 : ℚ) * n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain rfl | hn := Nat.eq_zero_or_pos n; · simp
      let b := 10 ^ Nat.log 10 n
      have hlow : b ≤ n := Nat.pow_log_le_self 10 hn.ne'
      have hhi := Nat.lt_pow_succ_log_self (b := 10) (by decide) n
      rw [pow_succ] at hhi; change n < b * 10 at hhi
      let m := n + 1 - b
      have hsp : b - 1 + m = n := by dsimp [m]; omega
      calc _ = (∑ i ∈ range (b - 1), decimalFraction (i + 1)) + ∑ j ∈ range m, decimalFraction (b + j) := by
            conv_lhs => rw [← hsp, sum_range_add]
            exact congrArg (_ + ·) (sum_congr rfl fun _ _ => congrArg _ (by omega))
        _ ≤ (11 / 20 : ℚ) * (b - 1 : ℕ) + (11 / 20 : ℚ) * m := add_le_add (ih (b - 1) (by omega)) (bb _ m (by dsimp [b, m]; omega))
        _ = _ := by rw [← mul_add, ← Nat.cast_add, hsp]
  exact (div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℚ))).2 (pb n)
