import OMAStatements.S_oeis_a374006
import Mathlib

/-!
The number `c` of primes below `n` is `Nat.count Nat.Prime n`, and `count p a ≤ b ↔ a ≤ nth p b`
for an infinite predicate. The product identity is the splitting of a product over
`range (c + n)` followed by an exact division by a positive product.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a374006.main := by
  intro n
  show (∀ i : ℕ, n ≤ Nat.nth Nat.Prime i ↔ ((Finset.range n).filter Nat.Prime).card ≤ i) ∧
    (∏ i ∈ Finset.range n, Nat.nth Nat.Prime (((Finset.range n).filter Nat.Prime).card + i)) =
      (∏ i ∈ Finset.range (((Finset.range n).filter Nat.Prime).card + n), Nat.nth Nat.Prime i) /
      (∏ i ∈ Finset.range ((Finset.range n).filter Nat.Prime).card, Nat.nth Nat.Prime i)
  constructor
  · intro i
    rw [← Nat.count_eq_card_filter_range, Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime]
  · rw [Finset.prod_range_add]
    exact (Nat.mul_div_cancel_left _
      (Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos)).symm
