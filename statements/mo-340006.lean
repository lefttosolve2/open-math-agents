import Mathlib

namespace OMA.S_mo_340006

def differences {p : ℕ} (A : Finset (ZMod p)) : Set (ZMod p) :=
  {d | ∃ a ∈ A, ∃ b ∈ A, a - b = d}

def pairSum {p : ℕ} (A : Finset (ZMod p)) (v : ZMod p) : Finset (ZMod p) :=
  (A ×ˢ A).image fun a => v * a.1 + a.2

def tripleSum {p : ℕ} (A : Finset (ZMod p)) (v : ZMod p) : Finset (ZMod p) :=
  (A ×ˢ (A ×ˢ A)).image fun a => v ^ 2 * a.1 + v * a.2.1 + a.2.2

def initialSegment (p k : ℕ) : Finset (ZMod p) :=
  (Finset.range (2 ^ k)).image fun (n : ℕ) => (n : ZMod p)

/-- Exact full-size criteria for the two sumsets. For intervals of power-of-two
size, the size hypothesis and order-three hypothesis can fail to give full
size for two summands, and always fail for three summands if the interval has
at least two elements. -/
theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (v : ZMod p), v ≠ 0 →
      ((pairSum A v).card = A.card ^ 2 ↔
        ∀ x ∈ differences A, ∀ y ∈ differences A, v * x + y = 0 → x = 0 ∧ y = 0) ∧
      ((tripleSum A v).card = A.card ^ 3 ↔
        ∀ x ∈ differences A, ∀ y ∈ differences A, ∀ z ∈ differences A,
          v ^ 2 * x + v * y + z = 0 → x = 0 ∧ y = 0 ∧ z = 0)) ∧
    (∃ (p k : ℕ) (_ : Fact p.Prime) (v : ZMod p), 2 ^ (2 * k) < p ∧
      orderOf v = 3 ∧ (pairSum (initialSegment p k) v).card < (2 ^ k) ^ 2) ∧
    (∀ (p k : ℕ) [Fact p.Prime] (v : ZMod p), 0 < k → 2 ^ (3 * k) < p →
      orderOf v = 3 → (tripleSum (initialSegment p k) v).card < (2 ^ k) ^ 3) := by
  sorry

end OMA.S_mo_340006
