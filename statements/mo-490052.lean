import Mathlib

namespace OMA.S_mo_490052

def Thick (T : Set ℚ) : Prop :=
  (0 : ℚ) ∉ T ∧ ∀ F : Finset ℚ, 0 ∉ F →
    ∃ a : ℚ, a ≠ 0 ∧ ∀ x ∈ F, x * a ∈ T

def IP (r : ℕ) (S : Set ℚ) : Prop :=
  ∃ a : Fin r → ℚ, ∀ I : Finset (Fin r), I.Nonempty → (∑ i ∈ I, a i) ∈ S

def prefixProducts {k : ℕ} : List (Fin k → Set ℚ) → Set ℚ
  | [] => {1}
  | row :: tail => {z | z = 1 ∨ ∃ c x, x ∈ row c ∧
      ∃ y ∈ prefixProducts tail, z = x * y}

def compatible {k : ℕ} (r : ℕ) (T : Fin k → Set ℚ) :
    List (Fin k → Set ℚ) → Prop
  | [] => True
  | row :: tail => (∀ c, IP r (row c) ∧ row c ⊆ T c ∧
      ∀ x ∈ row c, ∀ y ∈ prefixProducts tail, x * y ∈ T c) ∧ compatible r T tail

theorem main : ∀ (k r N : ℕ) (T : Fin k → Set ℚ), (∀ c, Thick (T c)) →
    ∃ rows : List (Fin k → Set ℚ), rows.length = N ∧ compatible r T rows := by
  sorry

end OMA.S_mo_490052
