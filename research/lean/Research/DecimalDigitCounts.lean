import Mathlib

/-! Exact counts of padded decimal suffixes with a prescribed number of fives. -/

namespace DecimalDigitCounts
open Finset

/-- Count fives among the k least significant decimal digits, padding on the left with zeros. -/
def fives : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => fives k (x/10) + if x%10 = 5 then 1 else 0

@[simp] theorem fives_zero (k : ℕ) : fives k 0 = 0 := by induction k <;> simp_all [fives]

theorem fives_eq_zero_of_missing {x : ℕ} (h : 5 ∉ Nat.digits 10 x) (k : ℕ) : fives k x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases hz : x = 0
    · simp [hz]
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz),List.mem_cons] at h
    simp only [fives, if_neg (show x%10 ≠ 5 from fun e => h (Or.inl e.symm)),add_zero]
    exact ih fun he => h (Or.inr he)

theorem fives_mod (k x : ℕ) : fives k (x % 10^k) = fives k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm, fives, fives, Nat.mod_mul_right_div_self, ih,
      Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

private theorem blocks (n : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ range (n*10), f x = ∑ q ∈ range n, ∑ b ∈ range 10, f (q*10+b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ (fun q => ∑ b ∈ range 10, f (q*10+b)), ih]

private theorem at_digit (q b k : ℕ) (hb : b < 10) :
    fives (k+1) (q*10+b) = fives k q + if b = 5 then 1 else 0 := by
  simp [fives,Nat.add_comm (q*10) b,Nat.add_mul_div_right, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

private theorem count_step (k : ℕ) (F : ℕ → ℕ) :
    ∑ x ∈ range (10^(k+1)), F (fives (k+1) x) =
      9 * (∑ x ∈ range (10^k), F (fives k x)) + ∑ x ∈ range (10^k), F (fives k x + 1) := by
  rw [pow_succ, blocks, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  calc
    _ = ∑ b ∈ range 10, F (fives k q + if b = 5 then 1 else 0) := by
      apply sum_congr rfl
      intro b hb
      rw [at_digit _ _ _ (mem_range.mp hb)]
    _ = _ := by norm_num [sum_range_succ]; ring

def count (k i : ℕ) := ((range (10^k)).filter (fun x => fives k x = i)).card

theorem exact_count (k i : ℕ) : count k i = k.choose i * 9^(k-i) := by
  induction k generalizing i with
  | zero => cases i <;> simp [count,fives]
  | succ k ih =>
    have he := count_step k (fun u => if u=i then 1 else 0)
    cases i with
    | zero =>
      have step : count (k+1) 0 = 9 * count k 0 := by
        simpa only [count, Finset.card_filter, Nat.succ_ne_zero, if_false, Finset.sum_const_zero, add_zero] using he
      rw [step, ih]
      simp [pow_succ, Nat.mul_comm]
    | succ i =>
      simp only [Nat.add_right_cancel_iff] at he
      have step : count (k+1) (i+1) = 9 * count k (i+1) + count k i := by
        simpa only [count, Finset.card_filter] using he
      rw [step, ih, ih, Nat.choose_succ_succ]
      by_cases hi : i+1 ≤ k
      · have h : k-i = (k-(i+1))+1 := by omega
        rw [Nat.succ_sub_succ_eq_sub, h, pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < i+1)]
        simp

theorem few_count (k m : ℕ) :
    ((range (10^k)).filter (fun x => fives k x < m)).card =
      ∑ i ∈ range m, k.choose i * 9^(k-i) := by
  have h := sum_card_fiberwise_eq_card_filter (range (10^k)) (range m) (fives k)
  simp_rw [← exact_count]
  simpa only [mem_range, count] using h.symm

#print axioms exact_count
#print axioms few_count

end DecimalDigitCounts
