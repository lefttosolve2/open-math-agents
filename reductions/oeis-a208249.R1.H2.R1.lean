import OMAReductions.R_oeis_a208249_R1

/-!
# Reducing Sun's dyadic interval conjecture to gaps after certified prime sandwiches

For a prime whose two neighbours are practical (a sandwich of the first kind in
Zhi-Wei Sun's terminology, OEIS A210479), the gap condition below asks for a
subsequent sandwich strictly before twice that prime. Witnesses persist when
the left endpoint increases by one until it reaches the current witness.
The finite interval is covered by 64 explicitly certified primes.
-/

namespace OMA.R_oeis_a208249_R1_H2_R1

open OMA.S_oeis_a208249 (IsPractical)

/-- All dyadic intervals from the original open tail up to the final certified witness. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → n < 27880659393143898113 →
  ∃ p : ℕ, n < p ∧ p < 2*n ∧ p.Prime ∧ IsPractical (p-1) ∧ IsPractical (p+1)

/-- Above the certified range, one only needs to bound gaps after prime sandwiches. -/
def H2 : Prop := ∀ p : ℕ, 27880659393143898113 ≤ p → p.Prime ∧ IsPractical (p-1) ∧ IsPractical (p+1) →
  ∃ q : ℕ, p < q ∧ q < 2*p ∧ q.Prime ∧ IsPractical (q-1) ∧ IsPractical (q+1)

theorem main : H1 → H2 → OMA.R_oeis_a208249_R1.H2 := by
  intro finite next n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 27880659393143898113
    · exact finite n hn hsmall
    · obtain ⟨p, hlo, hhi, hp⟩ := ih (n-1) (by omega) (by omega)
      by_cases he : p = n
      · subst p
        exact next n (by omega) hp
      · exact ⟨p, by omega, by omega, hp⟩

end OMA.R_oeis_a208249_R1_H2_R1
