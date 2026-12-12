import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1.H1 := by
  intro a u d ha hu hd hud
  obtain ⟨m, rfl⟩ := hud
  have hm : Odd m := (Nat.odd_mul.mp hd).2
  obtain ⟨q, hq⟩ : a + 1 ∣ a ^ u + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow a 1 hu
    simpa using h
  obtain ⟨t, ht⟩ : a ^ u + 1 ∣ a ^ (u * m) + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow (a ^ u) 1 hm
    simpa [pow_mul] using h
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; simp at hq
    · exact h
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at ht; simp at ht
    · exact h
  have h1 : (a ^ u + 1) / (a + 1) = q := by
    rw [hq]; exact Nat.mul_div_cancel_left q (Nat.succ_pos a)
  have h2 : (a ^ (u * m) + 1) / (a + 1) = q * t := by
    rw [ht, hq, Nat.mul_assoc]; exact Nat.mul_div_cancel_left (q * t) (Nat.succ_pos a)
  refine ⟨t, htpos, ?_, ?_⟩
  · rw [h1]; exact hqpos
  · rw [h1, h2]
