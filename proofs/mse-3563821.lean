import OMAStatements.S_mse_3563821

open scoped ArithmeticFunction.sigma

private theorem scaled_sigma (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    b * σ 1 a ≤ σ 1 (a*b) := by
  let e : ℕ ↪ ℕ := ⟨fun d => b*d, fun _ _ h => Nat.eq_of_mul_eq_mul_left hb h⟩
  have hs : a.divisors.map e ⊆ (a*b).divisors := by
    intro n hn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.1 hn
    have hdvd := (Nat.mem_divisors.1 hd).1
    apply Nat.mem_divisors.2
    refine ⟨?_, (Nat.mul_pos ha hb).ne'⟩
    change b*d ∣ a*b
    simpa [mul_comm] using Nat.mul_dvd_mul_left b hdvd
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
  calc
    (∑ d ∈ a.divisors, b*d) = ∑ d ∈ a.divisors.map e, d := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset hs

theorem OMA.solution : type_of% @OMA.S_mse_3563821.main := by
  intro p k m hp hmod hm hperf hd
  have power_part (r : ℕ) (hr : r.Prime) (hn : r ≠ p) (h : r ∣ p^k*m^2) : r ∣ m := by
    rcases hr.dvd_mul.1 h with h' | h'
    · exact False.elim (hn ((Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow h')))
    · exact hr.dvd_of_dvd_pow h'
  have h3 : 3 ∣ m := power_part 3 (by decide) (by omega) (dvd_trans (by decide : 3 ∣ 105) hd)
  have h7 : 7 ∣ m := power_part 7 (by decide) (by omega) (dvd_trans (by decide : 7 ∣ 105) hd)
  have h21 : 21 ∣ m := (show Nat.Coprime 3 7 by decide).mul_dvd_of_dvd_of_dvd h3 h7
  have h441 : 441 ∣ p^k*m^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h21 2) _
  have h5 : 5 ∣ p^k*m^2 := dvd_trans (by decide : 5 ∣ 105) hd
  have h2205 : 2205 ∣ p^k*m^2 :=
    (show Nat.Coprime 5 441 by decide).mul_dvd_of_dvd_of_dvd h5 h441
  obtain ⟨b,hb⟩ := h2205
  have hpos : 0 < p^k*m^2 := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hm _)
  have hbpos : 0 < b := by omega
  have hbound := scaled_sigma 2205 b (by decide) hbpos
  have hs : σ 1 2205 = 4446 := by
    rw [ArithmeticFunction.sigma_one_apply]
    decide +kernel
  rw [hb, ← mul_assoc] at hperf
  rw [hs] at hbound
  omega