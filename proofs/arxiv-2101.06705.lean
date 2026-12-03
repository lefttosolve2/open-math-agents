import OMAStatements.S_arxiv_2101_06705

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06705.main := by
  intro S m hm
  ext a
  simp only [Set.mem_setOf_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨t, f, hf, htf, ha⟩
    have hprod : (t + (f : ℤ)) * (t - (f : ℤ)) = 4 * (m : ℤ) := by linarith
    have hdvd2 : (2 : ℤ) ∣ (t + (f : ℤ)) * (t - (f : ℤ)) := ⟨2 * (m : ℤ), by linarith⟩
    have hdvd_plus : (2 : ℤ) ∣ (t + (f : ℤ)) := by
      rcases Int.prime_two.dvd_or_dvd hdvd2 with h | h
      · exact h
      · rcases h with ⟨k, hk⟩
        exact ⟨k + (f : ℤ), by linarith⟩
    have hdvd_minus : (2 : ℤ) ∣ (t - (f : ℤ)) := by
      rcases hdvd_plus with ⟨k, hk⟩
      exact ⟨k - (f : ℤ), by linarith⟩
    rcases hdvd_plus with ⟨u, hu⟩
    rcases hdvd_minus with ⟨v, hv⟩
    have huv_prod : u * v = (m : ℤ) := by
      have h4 : 4 * (u * v) = 4 * (m : ℤ) := by
        calc
          4 * (u * v) = (2 * u) * (2 * v) := by ring
          _ = (t + (f : ℤ)) * (t - (f : ℤ)) := by rw [← hu, ← hv]
          _ = 4 * (m : ℤ) := hprod
      omega
    have huv_ne : u ≠ v := by omega
    have hdenom : ((t : ℚ) - (f : ℚ)) ≠ 0 := by
      intro h0
      have : t - (f : ℤ) = 0 := by exact_mod_cast h0
      nlinarith
    have ha_uv : a = (u : ℚ) / (v : ℚ) := by
      have ht1 : (t : ℚ) + (f : ℚ) = 2 * (u : ℚ) := by exact_mod_cast hu
      have ht2 : (t : ℚ) - (f : ℚ) = 2 * (v : ℚ) := by exact_mod_cast hv
      have hv0 : (v : ℚ) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at ht2
        exact hdenom ht2
      rw [ha, ht1, ht2]
      field_simp [hv0]
    by_cases hu0 : 0 < u
    · have hv0 : 0 < v := by nlinarith
      refine ⟨u.toNat, v.toNat, by omega, by omega, by omega, ?_, ?_⟩
      · have hz : (m : ℤ) = (u.toNat : ℤ) * (v.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg (le_of_lt hu0), Int.toNat_of_nonneg (le_of_lt hv0)]
          exact huv_prod.symm
        exact_mod_cast hz
      · rw [ha_uv]
        have h1 : ((u.toNat : ℕ) : ℚ) = (u : ℚ) := by
          have : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (le_of_lt hu0)
          exact_mod_cast this
        have h2 : ((v.toNat : ℕ) : ℚ) = (v : ℚ) := by
          have : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (le_of_lt hv0)
          exact_mod_cast this
        rw [h1, h2]
    · have hu_neg : u < 0 := by
        by_contra h
        have hu_eq : u = 0 := by omega
        rw [hu_eq, zero_mul] at huv_prod
        omega
      have hv_neg : v < 0 := by nlinarith
      refine ⟨(-u).toNat, (-v).toNat, by omega, by omega, by omega, ?_, ?_⟩
      · have hz : (m : ℤ) = ((-u).toNat : ℤ) * ((-v).toNat : ℤ) := by
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
          nlinarith
        exact_mod_cast hz
      · rw [ha_uv]
        have h1 : (((-u).toNat : ℕ) : ℚ) = -(u : ℚ) := by
          have : ((-u).toNat : ℤ) = -u := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have h2 : (((-v).toNat : ℕ) : ℚ) = -(v : ℚ) := by
          have : ((-v).toNat : ℤ) = -v := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [h1, h2, neg_div_neg_eq]
  · rintro ⟨d₁, d₂, hd₁, hd₂, hne, hm_eq, ha⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨-((d₁ : ℤ) + (d₂ : ℤ)), d₂ - d₁, by omega, ?_, ?_⟩
      · have hcast : ((d₂ - d₁ : ℕ) : ℤ) = (d₂ : ℤ) - (d₁ : ℤ) := Int.ofNat_sub (le_of_lt hlt)
        have hmz : (m : ℤ) = (d₁ : ℤ) * (d₂ : ℤ) := by exact_mod_cast hm_eq
        rw [hcast, hmz]
        ring
      · have hcast : ((d₂ - d₁ : ℕ) : ℚ) = (d₂ : ℚ) - (d₁ : ℚ) := Nat.cast_sub (le_of_lt hlt)
        have hd₂q : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [ha, hcast]
        push_cast
        have hnum : -((d₁ : ℚ) + (d₂ : ℚ)) + ((d₂ : ℚ) - (d₁ : ℚ)) = (-2) * (d₁ : ℚ) := by ring
        have hden : -((d₁ : ℚ) + (d₂ : ℚ)) - ((d₂ : ℚ) - (d₁ : ℚ)) = (-2) * (d₂ : ℚ) := by ring
        rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
    · refine ⟨(d₁ : ℤ) + (d₂ : ℤ), d₁ - d₂, by omega, ?_, ?_⟩
      · have hcast : ((d₁ - d₂ : ℕ) : ℤ) = (d₁ : ℤ) - (d₂ : ℤ) := Int.ofNat_sub (le_of_lt hgt)
        have hmz : (m : ℤ) = (d₁ : ℤ) * (d₂ : ℤ) := by exact_mod_cast hm_eq
        rw [hcast, hmz]
        ring
      · have hcast : ((d₁ - d₂ : ℕ) : ℚ) = (d₁ : ℚ) - (d₂ : ℚ) := Nat.cast_sub (le_of_lt hgt)
        have hd₂q : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [ha, hcast]
        push_cast
        have hnum : (d₁ : ℚ) + (d₂ : ℚ) + ((d₁ : ℚ) - (d₂ : ℚ)) = 2 * (d₁ : ℚ) := by ring
        have hden : (d₁ : ℚ) + (d₂ : ℚ) - ((d₁ : ℚ) - (d₂ : ℚ)) = 2 * (d₂ : ℚ) := by ring
        rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
