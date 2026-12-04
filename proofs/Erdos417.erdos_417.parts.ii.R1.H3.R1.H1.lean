import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1.H1 := by
  rintro ⟨M, hM, hN⟩
  dsimp only
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  refine ⟨(M : ℝ)⁻¹, inv_pos.mpr hMpos, ?_⟩
  rw [Filter.frequently_atTop]
  intro B
  obtain ⟨n, hnB, hn1, hcard⟩ := hN (Nat.ceil (max B 1))
  refine ⟨(n : ℝ), ?_, ?_⟩
  · have h1 : B ≤ max B 1 := le_max_left B 1
    have h2 : max B 1 ≤ (Nat.ceil (max B 1) : ℝ) := Nat.le_ceil (max B 1)
    have h3 : (Nat.ceil (max B 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnB
    linarith
  · have hD : ∀ m : ℕ,
        Nat.totient '' {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ (m : ℝ)} =
          (((Finset.Icc 1 m).image Nat.totient : Finset ℕ) : Set ℕ) := by
      intro m
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_Icc,
        Set.mem_Icc, Nat.cast_le]
    have hDn : Nat.totient '' {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ (n : ℝ)} =
        (((Finset.Icc 1 n).image Nat.totient : Finset ℕ) : Set ℕ) := hD n
    have hD2n : Nat.totient '' {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ 2 * (n : ℝ)} =
        (((Finset.Icc 1 (2 * n)).image Nat.totient : Finset ℕ) : Set ℕ) := by
      have hcast : (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      exact hD (2 * n)
    have hset :
        (({k : ℕ | (k : ℝ) ≤ (n : ℝ)} ∩
            Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ 2 * (n : ℝ)}) \
            Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ (n : ℝ)}) ∩
          {k : ℕ | (n : ℝ) / 2 < (k : ℝ)} =
        (((((Finset.Icc 1 (2 * n)).image Nat.totient) \
            ((Finset.Icc 1 n).image Nat.totient)).filter
            (fun k => n < 2 * k ∧ k ≤ n) : Finset ℕ) : Set ℕ) := by
      rw [hDn, hD2n]
      ext k
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_sdiff, Nat.cast_le]
      have hhalf : (n : ℝ) / 2 < (k : ℝ) ↔ n < 2 * k := by
        constructor
        · intro h
          have h' : (n : ℝ) < ((2 * k : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast h'
        · intro h
          have h' : (n : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at h'
          linarith
      rw [hhalf]
      tauto
    rw [hset, hDn, Set.ncard_coe_finset, Set.ncard_coe_finset]
    have hpos_nat : 0 < ((Finset.Icc 1 n).image Nat.totient).card :=
      Finset.card_pos.mpr ⟨Nat.totient 1,
        Finset.mem_image_of_mem Nat.totient (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)⟩
    have hSpos : (0 : ℝ) < (((Finset.Icc 1 n).image Nat.totient).card : ℝ) := by
      exact_mod_cast hpos_nat
    have hcardR :
        (((Finset.Icc 1 n).image Nat.totient).card : ℝ) ≤
          (M : ℝ) *
            (((((Finset.Icc 1 (2 * n)).image Nat.totient) \
              ((Finset.Icc 1 n).image Nat.totient)).filter
              (fun k => n < 2 * k ∧ k ≤ n)).card : ℝ) := by
      exact_mod_cast hcard
    rw [inv_eq_one_div, div_le_div_iff₀ hMpos hSpos]
    linarith
