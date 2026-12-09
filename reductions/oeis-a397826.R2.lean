import OMAStatements.S_oeis_a397826

-- Credit: @sunidhiashtekar
namespace OMA.R_oeis_a397826_R2
open OMA.S_oeis_a397826

/-- Coverage for labels having at least two distinct prime divisors. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ m ∧ q ∣ m ∧ p ≠ q) →
  ∃ i, b i = m

/-- Coverage for labels supported on one prime, including every positive power of a prime. -/
def H2 : Prop := ∀ m p : ℕ, 2 ≤ m → p.Prime → (∀ q : ℕ, q.Prime → q ∣ m → q = p) →
  ∃ i, b i = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397826.main := by
  intro mixed single m hm
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  by_cases h : ∀ q : ℕ, q.Prime → q ∣ m → q = p
  · exact single m p hm hp h
  · push Not at h
    obtain ⟨q,hq,hd,hne⟩ := h
    exact mixed m hm ⟨p,q,hp,hq,m.minFac_dvd,hd,Ne.symm hne⟩

end OMA.R_oeis_a397826_R2
