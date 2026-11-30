import FormalConjectures.OEIS.«228425»

/-!
Split Zhi-Wei Sun's polygonal-number prime-sum characterization (OEIS A228425, Conjecture 2)
into uniqueness (only k in {3, 39, 99} can work) and Goldbach-type existence for k in {3, 39, 99}.
-/

namespace OMA.R_OeisA228425_conjecture_2_R1

def H1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    (∀ n : ℕ, 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)) →
    k = 3 ∨ k = 39 ∨ k = 99

def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    (k = 3 ∨ k = 39 ∨ k = 99) →
    ∀ n : ℕ, 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)

theorem main : H1 → H2 → type_of% @OeisA228425.conjecture_2 := by
  intro h1 h2 k hk
  exact ⟨h1 k hk, h2 k hk⟩

end OMA.R_OeisA228425_conjecture_2_R1
