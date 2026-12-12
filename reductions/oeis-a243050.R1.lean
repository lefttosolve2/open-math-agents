import OMAStatements.S_oeis_a243050

/-!
# Reduction oeis-a243050.R1: completely factored, known composite, and open Fermat numbers

The statement that `F_k = 2^(2^k) + 1` is composite for every `k ≥ 5` naturally splits into three ranges:

* `H1`: `5 ≤ k ≤ 11`, where `F_k` is completely factored (Euler's factor `641 ∣ F_5`, ..., Brent's `F_11`);
* `H2`: `12 ≤ k ≤ 32`, where compositeness is known from an explicit prime factor or a Pépin test;
* `H3`: `k ≥ 33`, where no Fermat number has been shown composite in general (the open tail).
-/

namespace OMA.R_oeis_a243050_R1

/-- Completely factored Fermat numbers. -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k → k ≤ 11 → ¬ (Nat.fermatNumber k).Prime

/-- Fermat numbers known to be composite but not (always) completely factored. -/
def H2 : Prop := ∀ k : ℕ, 12 ≤ k → k ≤ 32 → ¬ (Nat.fermatNumber k).Prime

/-- The open tail. -/
def H3 : Prop := ∀ k : ℕ, 33 ≤ k → ¬ (Nat.fermatNumber k).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a243050.main := by
  intro h1 h2 h3 k hk
  rcases (by omega : k ≤ 11 ∨ (12 ≤ k ∧ k ≤ 32) ∨ 33 ≤ k) with h | ⟨a, b⟩ | h
  · exact h1 k hk h
  · exact h2 k a b
  · exact h3 k h

end OMA.R_oeis_a243050_R1
