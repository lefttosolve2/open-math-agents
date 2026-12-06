import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1
import Mathlib

/-! The replacement `11 * m ↦ 10 * m` is the case `p = 11` of the totient-preserving
replacement in `proofs/oeis-a014197.R1.H1.R1.H1.lean`. -/

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H3 := by
  intro x hx _ h8 _ h5 h11 h121
  obtain ⟨m, rfl⟩ := h11
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hx)
  have h11m : ¬ 11 ∣ m := by
    intro hd
    exact h121 (by simpa only [pow_two] using Nat.mul_dvd_mul_left 11 hd)
  have h2 : 2 ∣ 11 * m := dvd_trans (by decide : 2 ∣ 8) h8
  have h10x : 10 ∣ 11 * m :=
    (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
  have h10m : 10 ∣ m := (by decide : Nat.Coprime 10 11).dvd_of_dvd_mul_left h10x
  have hy : 10 * m < 11 * m := Nat.mul_lt_mul_of_pos_right (by decide) hm
  refine ⟨10 * m, Nat.mul_pos (by decide) hm, hy.ne, ?_⟩
  calc
    (10 * m).totient = 10 * m.totient :=
      OMA.R_oeis_a014197_R1_H1_R1_H2_R1.tot_mul_sub 10 m (by decide) hm.ne'
        (Nat.primeFactors_mono h10m hm.ne')
    _ = (11 * m).totient :=
      (Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 11) h11m).symm
