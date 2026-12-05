import OMAStatements.S_oeis_a102396
import Mathlib

open OMA.S_oeis_a102396

private theorem step (k : ℕ) :
    J (k + 1) = 2 * J k + 1 - 2 * ((k % 2 : ℕ) : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change J (k + 2) = 2 * J (k + 1) + 1 - 2 * (((k + 1) % 2 : ℕ) : ℤ)
    rw [J]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a102396.main := by
  intro n
  refine ⟨weight n, ?_⟩
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    have hw : weight (n.bit b) = (if b then weight n + 1 else weight n) := by
      rw [weight, Nat.binaryRec_eq b n (Or.inl rfl)]
      rfl
    rw [a, Nat.binaryRec_eq b n (Or.inl rfl), hw]
    change (if b then 2 * a n + 1 - 2 * ((weight n % 2 : ℕ) : ℤ) else a n) =
      J (if b then weight n + 1 else weight n)
    cases b
    · simpa using ih
    · simp only [if_true, ih, step]
