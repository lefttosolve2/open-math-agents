import OMAReductions.R_mo_297783_R1_H1_R1

/-!
Separate the multiplier three from the remaining prime multipliers.
-/

namespace OMA.R_mo_297783_R1_H1_R1_H1_R1

open OMA.S_mo_297783

/-- Every large prime in the close range for multiplier three has a visit. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 8 ≤ p → p ≤ 3 * (p.primeCounting + 1) →
    ∃ t, 2*p < t ∧ t < 3*p ∧ sieve t = 3

/-- The close range for prime multipliers at least five. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ q →
    4 * (q - 1) ≤ p → p ≤ q * (p.primeCounting + 1) →
    ∃ t, (q-1)*p < t ∧ t < q*p ∧ sieve t = q

theorem main : H1 → H2 → OMA.R_mo_297783_R1_H1_R1.H1 := by
  intro three rest p q hp hq hq3 hlarge hclose
  by_cases h : q = 3
  · subst q
    exact three p hp hlarge hclose
  · have hq4 : q ≠ 4 := fun he => (by decide : ¬ (4 : ℕ).Prime) (he ▸ hq)
    exact rest p q hp hq (by omega) hlarge hclose

end OMA.R_mo_297783_R1_H1_R1_H1_R1
