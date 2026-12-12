import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1

/-!
# Step `oeis-a014197.R1.H1.R1.H2.R1.H1`

When `8 ∣ x` and `5 ∤ x`, taking `y = 5 * (x / 4)` gives `φ(y) = 4 * φ(x / 4) = φ(x)` with `y ≠ x`.
-/

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H1 := by
  intro x hx hd h8 hP h5
  clear hd hP
  obtain ⟨w, rfl⟩ := h8
  have hw : 0 < w := by omega
  have h5_2w : ¬ 5 ∣ 2 * w := fun h =>
    h5 (dvd_mul_of_dvd_right ((Nat.prime_five.dvd_mul.mp h).resolve_left (by norm_num)) 8)
  refine ⟨10 * w, by omega, by omega, ?_⟩
  have hsub : (4 : ℕ).primeFactors ⊆ (2 * w).primeFactors := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp4 : p ∣ 2 ^ 2 := by simpa using Nat.dvd_of_mem_primeFactors hp
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hp4)
    subst hp2
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 w, by omega⟩
  have h_lhs : (10 * w).totient = 4 * (2 * w).totient := by
    rw [show 10 * w = 5 * (2 * w) by ring,
        Nat.totient_mul_of_prime_of_not_dvd Nat.prime_five h5_2w]
  have h_rhs : (8 * w).totient = 4 * (2 * w).totient := by
    rw [show 8 * w = 4 * (2 * w) by ring,
        OMA.R_oeis_a014197_R1_H1_R1_H2_R1.tot_mul_sub 4 (2 * w) (by norm_num) (by omega) hsub]
  rw [h_lhs, h_rhs]
