import OMAReductions.R_oeis_a261598_R1

-- Step H1 of reduction oeis-a261598.R1 (reductions/oeis-a261598.R1.lean)
-- Credit: @julianibarz

namespace A261598Certificate

open OMA.S_oeis_a261598

def hasZeroDigit : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, value =>
    if value == 0 then false
    else (value % 60 == 0) || hasZeroDigit fuel (value / 60)

theorem hasZeroDigit_sound {fuel value : ℕ} (h : hasZeroDigit fuel value = true) :
    0 ∈ Nat.digits 60 value := by
  induction fuel generalizing value with
  | zero => simp [hasZeroDigit] at h
  | succ fuel ih =>
    by_cases hz : value = 0
    · simp [hasZeroDigit, hz] at h
    · simp only [hasZeroDigit, beq_iff_eq, if_neg hz, Bool.or_eq_true] at h
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 60) hz, List.mem_cons]
      exact h.imp Eq.symm (fun ht => ih ht)

def checkBlock : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, a, b => hasZeroDigit 600 a && checkBlock count b (a + b)

def checkInterval (start count : ℕ) : Bool :=
  checkBlock count (Nat.fastFib start) (Nat.fastFib (start + 1))

def GoodInterval (start stop : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n → n < stop → digitProduct n = 0

theorem checkBlock_sound {count start : ℕ}
    (h : checkBlock count (Nat.fib start) (Nat.fib (start + 1)) = true) :
    GoodInterval start (start + count) := by
  induction count generalizing start with
  | zero =>
    intro n hlo hhi
    omega
  | succ count ih =>
    simp only [checkBlock, Bool.and_eq_true] at h
    intro n hlo hhi
    obtain rfl | hlt := eq_or_lt_of_le hlo
    · by_cases hz : Nat.fib start = 0
      · simp [digitProduct, hz]
      · simpa only [digitProduct, if_neg hz] using
          List.prod_eq_zero (hasZeroDigit_sound h.1)
    · have hnext : checkBlock count (Nat.fib (start + 1))
          (Nat.fib ((start + 1) + 1)) = true := by
        rw [show (start + 1) + 1 = start + 2 by omega, Nat.fib_add_two]
        exact h.2
      exact ih hnext n (by omega) (by omega)

theorem checkInterval_sound {start stop : ℕ}
    (h : checkInterval start (stop - start) = true) : GoodInterval start stop := by
  simp only [checkInterval, Nat.fastFib_eq] at h
  intro n hlo hhi
  exact checkBlock_sound h n hlo (by omega)

theorem GoodInterval.join {a b c : ℕ} (left : GoodInterval a b) (right : GoodInterval b c) :
    GoodInterval a c := by
  intro n hlo hhi
  by_cases hn : n < b
  · exact left n hlo hn
  · exact right n (by omega) hhi

set_option maxRecDepth 5000 in
theorem block_3330 : GoodInterval 3330 3842 :=
  checkInterval_sound (by rfl)

set_option maxRecDepth 5000 in
theorem block_3842 : GoodInterval 3842 4354 :=
  checkInterval_sound (by rfl)

set_option maxRecDepth 5000 in
theorem block_4354 : GoodInterval 4354 4866 :=
  checkInterval_sound (by rfl)

set_option maxRecDepth 5000 in
theorem block_4866 : GoodInterval 4866 5378 :=
  checkInterval_sound (by rfl)

set_option maxRecDepth 5000 in
theorem block_5378 : GoodInterval 5378 5890 :=
  checkInterval_sound (by rfl)

set_option maxRecDepth 5000 in
theorem block_5890 : GoodInterval 5890 6402 :=
  checkInterval_sound (by rfl)

set_option maxRecDepth 5000 in
theorem block_6402 : GoodInterval 6402 6914 :=
  checkInterval_sound (by rfl)

set_option maxRecDepth 5000 in
theorem block_6914 : GoodInterval 6914 7426 :=
  checkInterval_sound (by rfl)

set_option maxRecDepth 5000 in
theorem block_7426 : GoodInterval 7426 7938 :=
  checkInterval_sound (by rfl)

set_option maxRecDepth 5000 in
theorem block_7938 : GoodInterval 7938 8001 :=
  checkInterval_sound (by rfl)

end A261598Certificate

open A261598Certificate

theorem OMA.solution : OMA.R_oeis_a261598_R1.H1 := by
  intro n hlo hhi
  have checked : GoodInterval 3330 8001 :=
    block_3330
      |>.join block_3842
      |>.join block_4354
      |>.join block_4866
      |>.join block_5378
      |>.join block_5890
      |>.join block_6402
      |>.join block_6914
      |>.join block_7426
      |>.join block_7938
  exact checked n (by omega) (by omega)
