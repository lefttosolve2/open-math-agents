import OMAReductions.R_oeis_a354499_R1_H1_R1

/-!
A run of nineteen primes requires avoiding every local obstruction from the
odd primes through 37. The obstructions modulo 3 and 5 leave exactly the
classes 11 and 14 modulo 15. In each class the remaining conjecture asks for a
composite among the first nineteen shifts only on inputs surviving the sieve.
-/

namespace OMA.R_oeis_a354499_R1_H1_R1_H2_R1

open OMA.S_oeis_a354499

private def shifted (n : ℕ) (k : Fin 19) : ℕ := (2 * k.val + 1) ^ 2 + 2 * n

private def sievePrimes : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37]

private def passesSieve (n : ℕ) : Prop :=
  ∀ p ∈ sievePrimes, ∀ k : Fin 19, ¬ p ∣ shifted n k

private theorem initialResidues : ∀ r : Fin 15,
    r.val = 11 ∨ r.val = 14 ∨
      (∃ k : Fin 19, 3 ∣ shifted r.val k) ∨ (∃ k : Fin 19, 5 ∣ shifted r.val k) := by
  decide

private theorem divisor_of_residue {p n : ℕ} {k : Fin 19} (hp : p ∣ 15)
    (hd : p ∣ shifted (n % 15) k) : p ∣ shifted n k := by
  have hn := Nat.mod_add_div n 15
  have he : shifted n k = shifted (n % 15) k + 2 * (15 * (n / 15)) := by
    unfold shifted
    omega
  rw [he]
  exact dvd_add hd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp _) _)

private theorem bound_of_composite {n : ℕ} {k : Fin 19} (hk : ¬ (shifted n k).Prime) :
    a n ≤ 18 :=
  OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := k.val) (by omega) hk

private theorem bound_of_divisor {n p : ℕ} {k : Fin 19} (hn : 2000 < n)
    (hp : 2 ≤ p ∧ p ≤ 37) (hd : p ∣ shifted n k) : a n ≤ 18 := by
  apply bound_of_composite (k := k)
  exact OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd hp.1 (by unfold shifted; omega) hd

/-- The residual inputs congruent to 11 modulo 15. -/
def H1 : Prop := ∀ t : ℕ, 2000 < 15 * t + 11 → passesSieve (15 * t + 11) →
  ∃ k : Fin 19, ¬ (shifted (15 * t + 11) k).Prime

/-- The residual inputs congruent to 14 modulo 15. -/
def H2 : Prop := ∀ t : ℕ, 2000 < 15 * t + 14 → passesSieve (15 * t + 14) →
  ∃ k : Fin 19, ¬ (shifted (15 * t + 14) k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a354499_R1_H1_R1.H2 := by
  classical
  intro h1 h2 n hn
  by_cases hs : passesSieve n
  · rcases initialResidues ⟨n % 15, Nat.mod_lt _ (by decide)⟩ with h | h | ⟨k, hk⟩ | ⟨k, hk⟩
    · change n % 15 = 11 at h
      have he : n = 15 * (n / 15) + 11 := by omega
      obtain ⟨k, hk⟩ := h1 (n / 15) (he ▸ hn) (he ▸ hs)
      exact bound_of_composite (he.symm ▸ hk)
    · change n % 15 = 14 at h
      have he : n = 15 * (n / 15) + 14 := by omega
      obtain ⟨k, hk⟩ := h2 (n / 15) (he ▸ hn) (he ▸ hs)
      exact bound_of_composite (he.symm ▸ hk)
    · exact bound_of_divisor hn (by decide) (divisor_of_residue (by decide) hk)
    · exact bound_of_divisor hn (by decide) (divisor_of_residue (by decide) hk)
  · unfold passesSieve at hs
    push Not at hs
    obtain ⟨p, hp, k, hk⟩ := hs
    have hpBounds : ∀ q ∈ sievePrimes, 2 ≤ q ∧ q ≤ 37 := by decide
    exact bound_of_divisor hn (hpBounds p hp) hk

end OMA.R_oeis_a354499_R1_H1_R1_H2_R1
