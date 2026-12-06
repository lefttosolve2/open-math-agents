import OMAReductions.R_Erdos456_erdos_456_parts_iii_R1_H2_R1

/-! Explicit totient witnesses below 8ℓ + 1 for the two prime divisors of 8ℓ. -/

-- Credit: @manolosake
-- uses note #1347339
-- The split and the first witness also appear in @pankajarm's note.

private lemma triple_totient (ℓ : ℕ) (hl : 3 ≤ ℓ) (hp : (2 * ℓ + 1).Prime) :
    Nat.totient (3 * (2 * ℓ + 1)) = 4 * ℓ := by
  have hc : Nat.Coprime 3 (2 * ℓ + 1) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  rw [Nat.totient_mul hc, Nat.totient_prime Nat.prime_three, Nat.totient_prime hp]
  omega

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1.H1 := by
  intro ℓ hℓ hl hp _ r hr hd
  rcases hr.dvd_mul.mp hd with h8 | h
  · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 3 from h8)
    have he := ((Nat.dvd_prime Nat.prime_two).mp hr2).resolve_left hr.ne_one
    subst r
    refine ⟨3 * (2 * ℓ + 1), by omega, by omega, ?_⟩
    rw [triple_totient ℓ hl hp, show 8 * ℓ / 2 = 4 * ℓ by omega]
  · have he := ((Nat.dvd_prime hℓ).mp h).resolve_left hr.ne_one
    subst r
    refine ⟨16, by decide, by omega, ?_⟩
    rw [Nat.mul_div_cancel _ hℓ.pos]
    decide
