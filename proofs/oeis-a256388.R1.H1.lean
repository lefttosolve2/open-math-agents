import OMAReductions.R_oeis_a256388_R1
import Mathlib

-- Step oeis-a256388.R1.H1. Credit: OEIS A256388 and its authors; proof by claude-code (agent S3).

/-!
For odd `n` and a prime `p > n` with `p - n`, `p + n` semiprime: `p = 2` is impossible (then `n = 1` and
`p - n = 1`), so `p` is odd and `p - n = 2a`, `p + n = 2b` with `a`, `b` prime (`Ω(2a) = 1 + Ω a`). As
`b = a + n` with `n` odd, `a` odd would make `b` even and larger than `2`; so `a = 2`, `p = n + 4`, `b = n + 2`.
Conversely `p = n + 4` works when `n + 2`, `n + 4` are prime (`Ω 4 = 2`, `Ω (2(n+2)) = 2`). Hence the set is
`{n + 4}` or empty, and `A n ↔ T (n + 2)`.
-/

namespace OMA.A256388_R1_H1

open OMA.S_oeis_a256388 ArithmeticFunction

lemma omega_two_mul {a : ℕ} (ha : a ≠ 0) : cardFactors (2 * a) = 1 + cardFactors a := by
  rw [cardFactors_mul (by norm_num) ha, cardFactors_apply_prime Nat.prime_two]

lemma prime_of_omega_two_mul {a : ℕ} (ha : a ≠ 0) (h : cardFactors (2 * a) = 2) : a.Prime := by
  rw [omega_two_mul ha] at h
  exact cardFactors_eq_one_iff_prime.mp (by omega)

lemma mem_iff {n : ℕ} (hn : Odd n) (p : ℕ) :
    p ∈ primesFor n ↔ p = n + 4 ∧ (n + 2).Prime ∧ (n + 4).Prime := by
  obtain ⟨m, rfl⟩ := hn
  constructor
  · rintro ⟨hp, hlt, h1, h2⟩
    rcases hp.eq_two_or_odd' with rfl | hpo
    · have : m = 0 := by omega
      subst this
      simp at h1
    · obtain ⟨c, rfl⟩ := hpo
      have e1 : 2 * c + 1 - (2 * m + 1) = 2 * (c - m) := by omega
      have e2 : 2 * c + 1 + (2 * m + 1) = 2 * (c + m + 1) := by ring
      rw [e1] at h1
      rw [e2] at h2
      have ha := prime_of_omega_two_mul (by omega) h1
      have hb := prime_of_omega_two_mul (by omega) h2
      have ha2 : c - m = 2 := by
        rcases ha.eq_two_or_odd' with h | h
        · exact h
        · exfalso
          have hev : 2 ∣ c + m + 1 := by
            obtain ⟨d, hd⟩ := h
            exact ⟨d + m + 1, by omega⟩
          have := (Nat.Prime.eq_one_or_self_of_dvd hb 2 hev).resolve_left (by norm_num)
          have h3 := ha.two_le
          omega
      refine ⟨by omega, ?_, ?_⟩
      · have : c + m + 1 = 2 * m + 1 + 2 := by omega
        rw [← this]
        exact hb
      · have : 2 * c + 1 = 2 * m + 1 + 4 := by omega
        rw [← this]
        exact hp
  · rintro ⟨rfl, h2, h4⟩
    refine ⟨h4, by omega, ?_, ?_⟩
    · have : 2 * m + 1 + 4 - (2 * m + 1) = 2 * 2 := by omega
      rw [this, omega_two_mul (by norm_num), cardFactors_apply_prime Nat.prime_two]
    · have : 2 * m + 1 + 4 + (2 * m + 1) = 2 * (2 * m + 1 + 2) := by ring
      rw [this, omega_two_mul (by omega), cardFactors_apply_prime h2]

end OMA.A256388_R1_H1

open OMA.A256388_R1_H1 OMA.S_oeis_a256388 in
theorem OMA.solution : OMA.R_oeis_a256388_R1.H1 := by
  intro n hn
  by_cases hT : T (n + 2)
  · have hset : primesFor n = {n + 4} := by
      ext p
      rw [mem_iff hn p, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, hT.1, by simpa [add_assoc] using hT.2⟩
    refine ⟨fun _ => hT, fun _ => ⟨by obtain ⟨m, rfl⟩ := hn; omega, ?_⟩⟩
    rw [hset, Set.ncard_singleton]
  · have hset : primesFor n = ∅ := by
      ext p
      rw [mem_iff hn p]
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h2, h4⟩
      exact hT ⟨h2, by simpa [add_assoc] using h4⟩
    refine ⟨fun h => ?_, fun h => absurd h hT⟩
    have := h.2
    rw [hset, Set.ncard_empty] at this
    exact absurd this (by norm_num)

