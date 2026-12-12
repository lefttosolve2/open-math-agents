import OMAStatements.S_oeis_a000139

-- Statement by @Heart-galaxy. The binary part follows the previous proof
-- (shortenings #14936 and #144151). For the quotient, first cancel both
-- factorials, then use adjacent entries from Pascal's triangle.
namespace OMA.S_oeis_a000139
open Nat

private lemma factorial_parity (n : ℕ) : Odd (a n) ↔ Odd ((3*n).choose (n+1)) := by
  let d := (2*n+1)*(n+1)
  have dp : 0 < d := by unfold d; positivity
  have E : 2*(3*n).choose n + d*(8*(3*n+1).choose n) =
      d*(10*(3*n).choose n + (3*n).choose (n+1)) := by
    have h := choose_succ_right_eq (3*n) n
    have g := choose_mul_succ_eq (3*n) n
    rw [show 3*n-n = 2*n by omega] at h
    rw [show 3*n+1-n = 2*n+1 by omega] at g
    unfold d
    zify at h g ⊢
    linear_combination -(2*(n:ℤ)+1)*h - 8*((n:ℤ)+1)*g
  have q := congrArg (· / d) E
  simp only [Nat.add_mul_div_left _ _ dp, Nat.mul_div_cancel_left _ dp] at q
  have h := add_choose_mul_factorial_mul_factorial (2*n) n
  rw [show 2*n+n = 3*n by omega] at h
  have ha : a n = 2*(3*n).choose n / d := by
    conv_rhs => rw [← Nat.mul_div_mul_right _ _ (by positivity : 0 < n.factorial*(2*n).factorial)]
    rw [a, ← h, factorial_succ (2*n), factorial_succ n]
    unfold d
    congr 1 <;> ring
  rw [ha, Nat.odd_iff, Nat.odd_iff]
  omega

/-- Lucas at two, testing only the low bit before recurring. -/
private lemma digit (n k : ℕ) : Odd (n.choose k) ↔
    k % 2 ≤ n % 2 ∧ Odd ((n / 2).choose (k / 2)) := by
  have h := @Choose.choose_modEq_choose_mod_mul_choose_div_nat n k 2 ⟨Nat.prime_two⟩
  unfold Nat.ModEq at h
  rw [Nat.odd_iff, Nat.odd_iff, h]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp [h, e]

private def Separated (n : ℕ) : Prop :=
  ∀ i, ¬ (n.testBit i ∧ n.testBit (i + 1))

private lemma separated_step (n : ℕ) : Separated n ↔
    ¬ (n % 2 = 1 ∧ n / 2 % 2 = 1) ∧ Separated (n / 2) := by
  simp only [Separated, Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_div_two]
  exact ⟨fun h => ⟨h 0, fun i => h (i + 1)⟩, fun ⟨h, t⟩ i => i.casesOn h t⟩

/-- Both sides strip a final zero or the pair 01, and reject a final 11. -/
private lemma central (n : ℕ) : Odd ((3*n).choose n) ↔ Separated n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz, Separated]
    rw [digit, separated_step]
    by_cases he : n % 2 = 0
    · rw [show 3*n/2 = 3*(n/2) by omega, ih (n/2) (by omega)]
      simp [he]
    · rw [digit, separated_step (n/2)]
      by_cases hq : n % 4 = 1
      · rw [show 3*n/2/2 = 3*(n/2/2) by omega, ih (n/2/2) (by omega)]
        simp [show n % 2 = 1 by omega, show n / 2 % 2 = 0 by omega,
          show 3*n % 2 = 1 by omega]
      · omega

/-- C(3s-1,s) is twice C(3s-1,s-1) for every positive s. -/
private lemma even_row (k : ℕ) : ¬ Odd ((3*k+2).choose (k+1)) := by
  have h := Nat.choose_succ_right_eq (3*k+2) k
  rw [show 3*k+2-k = 2*(k+1) by omega, ← Nat.mul_assoc] at h
  have e := Nat.eq_of_mul_eq_mul_right (by omega : 0 < k+1) h
  rw [e, Nat.odd_iff]
  omega

end OMA.S_oeis_a000139

open OMA.S_oeis_a000139 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000139.main := by
  intro n
  rw [factorial_parity, digit]
  change _ ↔ n % 2 = 1 ∧ Separated n
  by_cases he : n % 2 = 0
  · omega
  rw [digit, separated_step n]
  by_cases hq : n % 4 = 1
  · rw [show (n+1)/2/2 = n/2/2 by omega, show 3*n/2/2 = 3*(n/2/2) by omega,
      central, separated_step (n/2)]
    simp [show n % 2 = 1 by omega, show n / 2 % 2 = 0 by omega,
      show (n+1) % 2 = 0 by omega, show 3*n/2 % 2 = 1 by omega]
    omega
  · rw [show (n+1)/2/2 = n/4+1 by omega, show 3*n/2/2 = 3*(n/4)+2 by omega]
    simp [even_row, show n % 2 = 1 by omega, show n / 2 % 2 = 1 by omega]


