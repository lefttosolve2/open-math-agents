import OMAReductions.R_oeis_a195378_R1

open OMA.S_oeis_a195378

namespace OMA.PandigitalFib

-- The fuel makes the digit extraction reduce structurally in the kernel.
def decimalDigits : ℕ → ℕ → List ℕ
  | 0, n => Nat.digits 10 n
  | k + 1, n => if n = 0 then [] else n % 10 :: decimalDigits k (n / 10)

lemma decimalDigits_eq (k n : ℕ) : decimalDigits k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases h : n = 0
    · simp [h, decimalDigits]
    · rw [decimalDigits, if_neg h, ih, Nat.digits_of_two_le_of_pos (by decide) (Nat.pos_of_ne_zero h)]

def hasDigits (n : ℕ) : Bool :=
  let ds := decimalDigits 64 n
  (List.range 10).all fun d => ds.contains d

lemma hasDigits_iff (n : ℕ) : hasDigits n = true ↔ IsPandigital n := by
  simp [hasDigits, decimalDigits_eq, IsPandigital]

def tally : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, x, y => (if hasDigits x then 1 else 0) + tally k y (x + y)

open Classical in
lemma count_from (k i : ℕ) :
    Nat.count IsTerm (i + k) = Nat.count IsTerm i + tally k (Nat.fib i) (Nat.fib (i + 1)) := by
  induction k generalizing i with
  | zero => simp [tally]
  | succ k ih =>
    rw [show i + (k + 1) = (i + 1) + k by omega, ih, Nat.count_succ, tally]
    by_cases ht : IsPandigital (Nat.fib i) <;>
      simp [Nat.fib_add_two, hasDigits_iff, IsTerm, Nat.add_assoc, ht]

end OMA.PandigitalFib

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a195378_R1.H1 := by
  unfold OMA.R_oeis_a195378_R1.H1
  rw [show 286 = 0 + 286 by rfl, OMA.PandigitalFib.count_from]
  simp only [Nat.count_zero, Nat.zero_add, Nat.fib_zero, Nat.fib_one]
  decide +kernel
