import OMAStatements.S_mo_498613

-- Reduction mo-498613.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_498613_R1

open OMA.S_mo_498613

def H1 : Prop := ∀ (K : Type*) [RCLike K] (n : ℕ) [NeZero n]
    (A B : Matrix (Fin n) (Fin n) K) (c : K), Z A = Real.sqrt (entryLp (1 / 2) A)

def H2 : Prop := ∀ (K : Type*) [RCLike K] (n : ℕ) [NeZero n]
    (A B : Matrix (Fin n) (Fin n) K) (c : K), Z (A + B) ≤ Z A + Z B

def H3 : Prop := ∀ (K : Type*) [RCLike K] (n : ℕ) [NeZero n]
    (A B : Matrix (Fin n) (Fin n) K) (c : K), Z (c • A) = Real.sqrt ‖c‖ * Z A

def H4 : Prop := ∀ (K : Type*) [RCLike K] (n : ℕ) [NeZero n]
    (A B : Matrix (Fin n) (Fin n) K) (c : K), Z (A * B) ≤ Z A * Z B ∧ (IsUnit A.det → (n : ℝ) ≤ Z A * Z A⁻¹)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_498613.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_498613_R1
