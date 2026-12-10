import Research.PeriodicFiveRuns
import Research.ManyDigitFives

namespace PeriodicFiveRuns

open Finset DecimalDigitCounts PowerSuffix

/-- A decimal precision sufficient for a pattern of the given size. -/
def precision (size m : ℕ) := 14 * (m + (Nat.log 2 size + 1))

/-- Exponential weighting makes the union bound strictly smaller than the window. -/
theorem pattern_tail_lt (size m : ℕ) :
    size * fewWays (precision size m) m < 10 ^ precision size m := by
  let n := m + (Nat.log 2 size + 1)
  let k := 14*n
  change size * fewWays k m < 10^k
  have hm : m ≤ k := by dsimp [k,n]; omega
  have hk : 2^k = 2^m * 2^(k-m) := by rw [← pow_add, Nat.add_sub_of_le hm]
  have hw : 2^(k-m) * fewWays k m ≤ 19^k := weighted_tail k m (by omega)
  have hs : size * 2^m < 2^n := calc
    _ < 2^((Nat.log 2 size)+1) * 2^m :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) size) (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_comm (Nat.log 2 size + 1)]
  have hr : 2^n * 19^k ≤ 20^k := by
    have h := Nat.pow_le_pow_left (by decide : 2*19^14 ≤ 20^14) n
    simpa only [mul_pow, ← pow_mul, k] using h
  apply Nat.lt_of_mul_lt_mul_right (a := 2^k)
  calc
    _ = (size * 2^m) * (2^(k-m) * fewWays k m) := by rw [hk]; ring
    _ ≤ (size * 2^m) * 19^k := Nat.mul_le_mul_left _ hw
    _ < 2^n * 19^k := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ ≤ 20^k := hr
    _ = _ := by rw [← mul_pow]; norm_num

/-- The precision depends only on the number of offsets and the requested digit
count. Every translate of one period contains a successful starting exponent. -/
theorem effective_pattern (S : Finset ℕ) (m start : ℕ) :
    let k := precision S.card m
    ∃ b, start ≤ b ∧ b < start + period k ∧
      ∀ q j : ℕ, j ∈ S → m ≤ fives (k+4) (3^(b+q*period k+j)) := by
  let k := precision S.card m
  apply periodic_patterns_at
  calc
    _ ≤ S.card * (10000 * fewWays k m) := exceptional_bound S k start m
    _ = (S.card * fewWays k m) * 10000 := by ring
    _ < 10^k * 10000 := Nat.mul_lt_mul_of_pos_right (pattern_tail_lt S.card m) (by decide)
    _ = 10^(k+4) := by rw [pow_add]; norm_num

theorem effective_run (L m start : ℕ) :
    let k := 14 * (m + (Nat.log 2 L + 1))
    let T := 500 * 10^k
    ∃ b, start ≤ b ∧ b < start + T ∧
      ∀ q j : ℕ, j < L → m ≤ fives (k+4) (3^(b+q*T+j)) := by
  simpa only [card_range, mem_range, precision, period] using effective_pattern (range L) m start

/-- For fixed digit demand, both the gap between successful starts and their
recurrence period are at most polynomial in the length of the requested run. -/
theorem polynomial_period (L m : ℕ) (hL : 0 < L) :
    period (precision L m) ≤ 500 * 10^(14*(m+1)) * L^47 := by
  have ha : 10^(14*Nat.log 2 L) ≤ L^47 := calc
    _ = (10^14)^Nat.log 2 L := pow_mul _ _ _
    _ ≤ (2^47)^Nat.log 2 L := Nat.pow_le_pow_left (by decide) _
    _ = (2^Nat.log 2 L)^47 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 47]
    _ ≤ L^47 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.ne_of_gt hL)) 47
  unfold period precision
  rw [show 14*(m+(Nat.log 2 L+1)) = 14*(m+1) + 14*Nat.log 2 L by omega, pow_add,
    ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ha

end PeriodicFiveRuns
