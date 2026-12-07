import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1
import Mathlib.Tactic

/-!
# Beal's Conjecture (`r = 4`): Exponent Split of `R3.H1.R1.H2.R1.H1` into `(3, 4, 4)`, `(4, p, 4)`, and `(p, q, 4)`

Splits `BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H1` (`a^i + b^j ≠ c^4` with `i < j` in `{4} ∪ {odd primes}`) into three disjoint sub-walls:
* `H1`: The exact signature `(3, 4, 4)` (`a^3 + b^4 ≠ c^4`), closed unconditionally in the accompanying proof `H1.lean` via the Eisenstein Euclidean domain `ℤ[ω]` and Euler's `X^3 + Y^3 ≠ 2 Z^3` descent.
* `H2`: Signature `(4, j, 4)` with `j ≥ 5` an odd prime (`a^4 + b^j ≠ c^4`), retaining full coprimality and mod-16 invariants.
* `H3`: Signature `(i, j, 4)` with odd primes `i < j` (`a^i + b^j ≠ c^4`), retaining full coprimality, parity, and mod-16 invariants.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1

/-- Signature `(3, 4, 4)`: `a^3 + b^4 ≠ c^4` for coprime positive `a, b, c`. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a ^ 3 + b ^ 4 ≠ c ^ 4

/-- Signature `(4, j, 4)` with `j ≥ 5` an odd prime (`a^4 + b^j ≠ c^4`). -/
def H2 : Prop :=
  ∀ a b c j : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    j.Prime → Odd j → 5 ≤ j →
    (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → b % 16 = 15) →
    (Even a → b % 16 = 1) →
    a ^ 4 + b ^ j ≠ c ^ 4

/-- Signature `(i, j, 4)` with odd primes `i < j` (`a^i + b^j ≠ c^4`). -/
def H3 : Prop :=
  ∀ a b c i j : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i.Prime ∧ Odd i) → (j.Prime ∧ Odd j) → i < j →
    (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → 8 ∣ a + b) →
    (Even a → i ≠ 3 → b % 16 = 1) →
    (Even b → a % 16 = 1) →
    a ^ i + b ^ j ≠ c ^ 4

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 a b c i j ha hb hc hab hi hj hij hcop hge hsplit hpar hmod8 _ h16c4 _ h16a h16b _
  rcases hj with rfl | ⟨hjp, hjodd⟩
  · have hi3 : i = 3 := hsplit.1 rfl
    subst hi3
    exact h1 a b c ha hb hc hab
  · rcases hi with rfl | ⟨hip, hiodd⟩
    · have h5 : j.Prime ∧ 5 ≤ j := hsplit.2 rfl
      exact h2 a b c j ha hb hc hab hjp hjodd h5.2 hcop hge hpar
        (fun hce => h16c4 hce rfl) (fun hae => h16a hae (by omega) hjodd)
    · exact h3 a b c i j ha hb hc hab ⟨hip, hiodd⟩ ⟨hjp, hjodd⟩ hij hcop hge hpar
        (fun hce => (hmod8 hce).2.2 hiodd hjodd)
        (fun hae hi3 => h16a hae hi3 hjodd)
        (fun hbe => h16b hbe hiodd)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1
