import OMAReductions.R_oeis_a309132_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a309132_R1_H2_R1.H2 := by
  intro k p _ hp hpd
  have frac : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
      ∃ a : ℤ, (∑ q ∈ T, (1 : ℚ) / q) * ((∏ q ∈ T, q : ℕ) : ℚ) = a := by
    intro T hT
    refine ⟨∑ q ∈ T, ((∏ r ∈ T.erase q, r : ℕ) : ℤ), ?_⟩
    rw [Finset.sum_mul, Int.cast_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have h0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hT q hq).ne_zero
    rw [← Finset.mul_prod_erase T (fun r => r) hq, Nat.cast_mul, Int.cast_natCast,
      one_div, inv_mul_cancel_left₀ h0]
  have dend : ∀ (x : ℚ) (D : ℕ) (a : ℤ), D ≠ 0 → x * (D : ℚ) = a → x.den ∣ D := by
    intro x D a hD h
    have hD' : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    have : x = Rat.divInt a (D : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff hD']
      exact h
    have h2 := Rat.den_dvd a (D : ℤ)
    rw [← this] at h2
    exact Int.natCast_dvd_natCast.mp h2
  have prodne : ∀ (T : Finset ℕ), (∀ q ∈ T, q.Prime) → (∏ q ∈ T, q) ≠ 0 := by
    intro T hT
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => (hT q hq).ne_zero)
  have notdvd : ∀ (p : ℕ), p.Prime → ∀ (T : Finset ℕ), (∀ q ∈ T, q.Prime) → p ∉ T →
      ¬ p ∣ ∏ q ∈ T, q := by
    intro p hp T hT hpT h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq hp (hT q hq)).mp hpq] at hpT
    exact hpT hq
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  let S := (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  have hS : ∀ q ∈ S, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  have hB : bernoulli (2 * k) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / q := by
    rw [hz]
    simp only [S]
    ring
  have mem : p ∈ S := by
    by_contra hmem
    obtain ⟨a, ha⟩ := frac S hS
    have h : bernoulli (2 * k) * ((∏ q ∈ S, q : ℕ) : ℚ) =
        ((z * ((∏ q ∈ S, q : ℕ) : ℤ) - a : ℤ) : ℚ) := by
      rw [hB, sub_mul, ha, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    exact notdvd p hp S hS hmem (hpd.trans (dend _ _ _ (prodne S hS) h))
  let T := S.erase p
  have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_of_mem_erase hq)
  have hpT : p ∉ T := Finset.notMem_erase _ _
  let D := ∏ q ∈ T, q
  have hD : D ≠ 0 := prodne T hT
  have hpD : ¬ p ∣ D := notdvd p hp T hT hpT
  obtain ⟨a, ha⟩ := frac T hT
  let y : ℤ := z * (D : ℤ) - a
  let N : ℤ := y * (p : ℤ) - (D : ℤ)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hBD : bernoulli (2 * k) * ((p : ℚ) * (D : ℚ)) = (N : ℚ) := by
    rw [hB, ← Finset.add_sum_erase S (fun q => (1 : ℚ) / q) mem]
    change ((z : ℚ) - (1 / (p : ℚ) + ∑ q ∈ T, (1 : ℚ) / q)) * ((p : ℚ) * (D : ℚ)) = (N : ℚ)
    have e : ((z : ℚ) - (1 / (p : ℚ) + ∑ q ∈ T, (1 : ℚ) / q)) * ((p : ℚ) * (D : ℚ)) =
        ((z : ℚ) * D - (∑ q ∈ T, (1 : ℚ) / q) * D) * p - D := by
      field_simp
      ring
    rw [e, ha]
    simp only [N, y, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have hden : (bernoulli (2 * k)).den ∣ p * D := by
    refine dend _ _ N (mul_ne_zero hp.ne_zero hD) ?_
    rw [Nat.cast_mul]
    exact hBD
  obtain ⟨b, hb⟩ := hpd
  have hbD : b ∣ D := by
    rw [hb] at hden
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos hden
  have hpb : ¬ p ∣ b := fun h => hpD (h.trans hbD)
  refine ⟨b, hb, hpb, ?_⟩
  have h1 : (bernoulli (2 * k)).num * ((p : ℤ) * (D : ℤ)) = N * ((p : ℤ) * (b : ℤ)) := by
    have h2 : ((bernoulli (2 * k)).num : ℚ) = bernoulli (2 * k) * ((p : ℚ) * (b : ℚ)) := by
      rw [← Rat.mul_den_eq_num (bernoulli (2 * k)), hb, Nat.cast_mul]
    have h3 : ((bernoulli (2 * k)).num : ℚ) * ((p : ℚ) * (D : ℚ)) =
        (N : ℚ) * ((p : ℚ) * (b : ℚ)) := by
      rw [h2, ← hBD]
      ring
    exact_mod_cast h3
  have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have h4 : (D : ℤ) * ((bernoulli (2 * k)).num + (b : ℤ)) = (p : ℤ) * (y * (b : ℤ)) := by
    have h5 : (bernoulli (2 * k)).num * (D : ℤ) = N * (b : ℤ) := by
      apply mul_left_cancel₀ hpz
      linear_combination h1
    simp only [N] at h5
    linear_combination h5
  have h6 : (p : ℤ) ∣ (D : ℤ) * ((bernoulli (2 * k)).num + (b : ℤ)) := by
    rw [h4]
    exact dvd_mul_right _ _
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h6 with h | h
  · exact absurd (Int.natCast_dvd_natCast.mp h) hpD
  · exact h
