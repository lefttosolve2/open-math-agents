import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1

-- Source of the construction and tot_mul_sub: reductions/oeis-a014197.R1.H1.R1.H2.R1.lean
-- SPDX-License-Identifier: Apache-2.0

open OMA.R_oeis_a014197_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H1 := by
  intro x hx _ h8 _ h5
  obtain ⟨k, rfl⟩ := h8
  let m := 2 * k
  have hk : 0 < k := Nat.pos_of_ne_zero (fun hz ↦ by simp [hz] at hx)
  have hm : 0 < m := Nat.mul_pos (by decide : 0 < 2) hk
  have hx' : 8 * k = 4 * m := by simp [m, ← Nat.mul_assoc]
  rw [hx'] at h5 ⊢
  have h5m : ¬ 5 ∣ m := fun h ↦ h5 (h.trans (dvd_mul_left m 4))
  have hfac : (4 : ℕ).primeFactors ⊆ m.primeFactors := by
    change ((2 : ℕ) ^ (1 + 1)).primeFactors ⊆ m.primeFactors
    rw [Nat.primeFactors_pow_succ]
    exact Nat.primeFactors_mono (dvd_mul_right 2 k) hm.ne'
  refine ⟨5 * m, Nat.mul_pos (by decide) hm, ?_, ?_⟩
  · intro heq
    exact h5 (heq ▸ dvd_mul_right 5 m)
  · rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) h5m,
    tot_mul_sub 4 m (by decide) hm.ne' hfac]
