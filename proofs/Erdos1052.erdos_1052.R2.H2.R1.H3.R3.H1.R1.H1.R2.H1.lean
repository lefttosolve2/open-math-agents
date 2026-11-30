import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R2
import Mathlib

-- Two distinct primes dividing 2^a+1 multiply to at most 2^a+1, but each has p^2 > 2^a+1,
-- so at most one prime of S lies in the large Fermat-root regime: M1 = 1.

theorem erdos1052_large_root_card_le_one (a : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (S.filter (fun p => 2 ^ a + 1 < p ^ 2 ∧ p ∣ 2 ^ a + 1 ∧
        2 ^ (a.factorization 2 + 1) ∣ p - 1)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [Finset.mem_filter] at hp hq
  obtain ⟨hpS, hplt, hpd, -⟩ := hp
  obtain ⟨hqS, hqlt, hqd, -⟩ := hq
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes (hS p hpS) (hS q hqS)).mpr hne
  have hle : p * q ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) (hcop.mul_dvd_of_dvd_of_dvd hpd hqd)
  rcases le_total p q with h | h
  · have : p ^ 2 ≤ p * q := by rw [sq]; exact Nat.mul_le_mul_left p h
    omega
  · have : q ^ 2 ≤ p * q := by rw [sq]; exact Nat.mul_le_mul_right q h
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R2.H1 := by
  intro c _ _ _ _
  refine ⟨1, fun a S => ?_⟩
  intro b u _ _ _ hSp _ _
  exact erdos1052_large_root_card_le_one a S (fun p hp => (hSp p hp).1)
