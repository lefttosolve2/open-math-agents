import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro k u M C T hM hMT hT A D P i hi
  let n (t : ℕ) := M * (t + 1) - 1 - i
  let S (t : ℕ) := P.filter fun p => p ∣ n t
  have point (t : ℕ) (ht : t ∈ A) :
      (∑ p ∈ S t, Nat.log 2 p) ≤ 3 * Nat.log 2 T := by
    have htT := mem_range.mp (mem_filter.mp ht).1
    have hiK := mem_range.mp hi
    have low : M ≤ M * (t + 1) := by simp [Nat.mul_add]
    have pos : 0 < n t := by dsimp [n]; omega
    have sub : S t ⊆ (n t).primeFactors := by
      intro p hp
      obtain ⟨hP, hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hP).2.1, hd, pos.ne'⟩
    have bound : 2 ^ (∑ p ∈ S t, Nat.log 2 p) ≤ n t := by
      rw [← prod_pow_eq_pow_sum]
      apply le_trans (b := ∏ p ∈ S t, p)
      · exact prod_le_prod' fun p hp => Nat.pow_log_le_self 2
          (Nat.prime_of_mem_primeFactors (sub hp)).ne_zero
      · exact Nat.le_of_dvd pos ((prod_dvd_prod_of_subset _ _ _ sub).trans
          (Nat.prod_primeFactors_dvd _))
    have size : n t ≤ T * T := (Nat.sub_le ..).trans ((Nat.sub_le ..).trans
      (Nat.mul_le_mul hMT (by omega : t + 1 ≤ T)))
    have ltPow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
    have sq := Nat.mul_self_lt_mul_self ltPow
    rw [← pow_add] at sq
    have expLt := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
      (lt_of_le_of_lt (bound.trans size) sq)
    have := Nat.log_pos (by decide : 1 < 2) hT
    omega
  calc
    _ = ∑ p ∈ P, ∑ t ∈ A, if p ∣ n t then Nat.log 2 p else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter]
      simp [D, n, Nat.mul_comm]
    _ = ∑ t ∈ A, ∑ p ∈ S t, Nat.log 2 p := by
      rw [sum_comm]
      simp only [S, sum_filter]
    _ ≤ ∑ t ∈ A, 3 * Nat.log 2 T := sum_le_sum point
    _ = _ := by simp [Nat.mul_comm]
