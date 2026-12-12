import OMAReductions.R_OeisA100474_conjecture_R1_H1_R1

-- Step OeisA100474.conjecture.R1.H1.R1.H1: hypothesis H1 of reduction OeisA100474.conjecture.R1.H1.R1
-- Credit: @para1lel
-- H1 := ∀ n : ℕ, n > 2 → n % 2 = 1 → ¬ (a n).Prime

/-
The parity observation is from the parent reduction (PR 258154). Since the
recurrence subtracts in ℕ, we first compare consecutive products. Every
factor increases and the new block has one additional prime, at least 5.
This both justifies the parity subtraction and excludes the even prime 2.
-/
open OeisA100474 Finset

namespace PrimeBlocks

private def start (n : ℕ) := triangular (n+1) - 1

private lemma advance (n : ℕ) : start (n+1) = start n + (n+2) := by
  unfold start triangular
  have h : (n+1)*(n+1+1) = n*(n+3)+2 := by ring
  rw [show (n+1+1)*(n+1+1+1) = (n+1)*(n+1+1) + 2*(n+2) by ring,
    Nat.add_mul_div_left _ _ (by decide), h]
  omega

private noncomputable def block (n : ℕ) :=
  ∏ i ∈ range (n+2), Nat.nth Nat.Prime (start n + i)

private lemma recurrence (n : ℕ) : a (n+2) = block n - a (n+1) := by
  rw [a]
  change (∏ i ∈ Ico (start n) (start (n+1)), Nat.nth Nat.Prime i) - a (n+1) = _
  rw [prod_Ico_eq_prod_range, advance, Nat.add_sub_cancel_left]
  rfl

private lemma next_block (n : ℕ) : 5 * block n ≤ block (n+1) := by
  have h := advance n
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  unfold block
  rw [Nat.mul_comm 5, show n+1+2 = n+2+1 by omega, prod_range_succ _ (n+2)]
  apply Nat.mul_le_mul
  · exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => mono.monotone (by omega))
  · have := Nat.add_two_le_nth_prime (start (n+1) + (n+2))
    omega

private lemma next_odd (n : ℕ) : Odd (block (n+1)) := by
  suffices h : ∀ m : ℕ, Odd (∏ i ∈ range m, Nat.nth Nat.Prime (start (n+1) + i)) from h _
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ]
    apply ih.mul
    apply (Nat.prime_nth_prime _).odd_of_ne_two
    have := Nat.add_two_le_nth_prime (start (n+1) + m)
    have := advance n
    omega

private lemma parity (n : ℕ) : 3 ≤ a (n+2) ∧ a (n+2) % 2 = (n+1) % 2 := by
  induction n with
  | zero => rw [a_2]; decide
  | succ n ih =>
    have hle : a (n+2) ≤ block n := by rw [recurrence]; exact Nat.sub_le _ _
    have growth := next_block n
    have odd := Nat.odd_iff.mp (next_odd n)
    rw [recurrence (n+1), show n+1+1 = n+2 by rfl]
    omega

end PrimeBlocks

theorem OMA.solution : OMA.R_OeisA100474_conjecture_R1_H1_R1.H1 := by
  intro n hn ho hp
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  have := PrimeBlocks.parity k
  rcases hp.eq_two_or_odd with h | h <;> omega

