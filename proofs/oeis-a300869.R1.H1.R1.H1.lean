import OMAReductions.R_oeis_a300869_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a300869_R1_H1_R1.H1 := by
  intro q b hq hq2 hb he hp
  rw [OMA.R_oeis_a300869_R1.S_two] at he hp ⊢
  have hsum : (∑ i ∈ Finset.range (b + 1), (2 : ℕ) ^ i) + 1 = 2 ^ (b + 1) := by
    simpa only [mul_one, show (1 : ℕ) + 1 = 2 from rfl] using
      (geom_sum_mul_add (1 : ℕ) (b + 1))
  have hm : mersenne (b + 1) = 1 + q + q ^ 2 := by
    unfold mersenne
    omega
  have hprime : (b + 1).Prime := Nat.Prime.of_mersenne (hm.symm ▸ hp)
  have hodd := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
  let k := b / 2
  have hb2 : b = k + k := by
    dsimp [k]
    omega
  have hk : 2 ≤ k := by omega
  let t : ℕ := 2 ^ k
  have ht : 4 ≤ t := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have hpow : 2 ^ (b + 1) = 2 * t ^ 2 := by
    rw [pow_succ, hb2, pow_add]
    change t * t * 2 = 2 * t ^ 2
    ring
  have hquad : q * (q + 1) + 2 = 2 * t ^ 2 := by
    rw [← hpow, ← hsum, ← he]
    ring
  have hprod : (t - 1) * (t + 1) + 1 = t ^ 2 := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
    rw [hu, show 1 + u - 1 = u by omega]
    ring
  have hprod2 : 2 * ((t - 1) * (t + 1)) + 2 = 2 * t ^ 2 := by
    rw [← hprod]
    ring
  have hdiv : q ∣ 2 * ((t - 1) * (t + 1)) := ⟨q + 1, by omega⟩
  have hqgt : 2 < q := by have := hq.two_le; omega
  have hnot : ¬ q ∣ 2 := fun h => (not_le_of_gt hqgt) (Nat.le_of_dvd (by decide) h)
  have hsplit := hq.dvd_mul.mp ((hq.dvd_mul.mp hdiv).resolve_left hnot)
  have hqt : q ≤ t + 1 := by
    rcases hsplit with h | h
    · exact (Nat.le_of_dvd (by omega) h).trans (by omega)
    · exact Nat.le_of_dvd (by omega) h
  have hmono : q * (q + 1) ≤ (t + 1) * (t + 2) := Nat.mul_le_mul hqt (by omega)
  have htBound : t ≤ 4 := by
    by_contra! h5
    have hmul := Nat.mul_le_mul_right t (show 5 ≤ t by omega)
    nlinarith only [hquad, hmono, hmul, h5]
  have ht4 : t = 4 := le_antisymm htBound ht
  rw [ht4] at hquad
  nlinarith only [hquad]
