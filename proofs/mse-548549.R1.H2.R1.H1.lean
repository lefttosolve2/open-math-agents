import OMAReductions.R_mse_548549_R1_H2_R1

open OMA.S_mse_548549 OMA.R_mse_548549_R1_H2_R1 Nat

theorem OMA.solution : OMA.R_mse_548549_R1_H2_R1.H1 := by
  intro B
  let T := (9 * B.factorial).totient
  have hT : 0 < T := totient_pos.mpr (by positivity)
  refine ⟨T, hT, fun k hk d hd ↦ ?_⟩
  let v := ddd d (k * T - 1)
  let p := v.minFac
  have hd0 : 0 < d := by rcases hd with rfl | rfl | rfl <;> decide
  have hp : p.Prime := minFac_prime (by have := two_le_value hd0 (k * T - 1); omega)
  by_contra! hle
  have hcop : Coprime 10 p := by
    refine ((coprime_iff_gcd_eq_one.mpr ?_).coprime_dvd_left (minFac_dvd v)).symm
    rw [(last_digit d _).gcd_eq]
    rcases hd with rfl | rfl | rfl <;> decide
  obtain ⟨j, hj⟩ := dvd_mul_of_dvd_right (totient_dvd_of_dvd (mul_dvd_mul_left 9 (dvd_factorial hp.pos hle))) k
  have hdvd : p ∣ ∑ i ∈ Finset.range (k * T), 10 ^ i := by
    apply modEq_zero_iff_dvd.mp
    apply ModEq.mul_left_cancel' (by decide : (9 : ℕ) ≠ 0)
    apply ModEq.add_right_cancel' 1
    have hpow : (10 : ℕ) ^ (k * T) ≡ 1 [MOD 9 * p] := by
      rw [hj, pow_mul]
      simpa using (ModEq.pow_totient (coprime_mul_iff_right.mpr ⟨by decide, hcop⟩)).pow j
    have hgeom : 9 * (∑ i ∈ Finset.range (k * T), (10 : ℕ) ^ i) + 1 = 10 ^ (k * T) := by
      simpa only [Nat.mul_comm 9, reduceAdd] using geom_sum_mul_add (9 : ℕ) _
    simpa [hgeom] using hpow
  have hv : v = 1 + d * ∑ i ∈ Finset.range (k * T), 10 ^ i := by
    simp [v, ddd, Nat.sub_add_cancel (Nat.mul_pos hk hT)]
  exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hdvd d)).mp (hv ▸ (minFac_dvd v : p ∣ v)))
