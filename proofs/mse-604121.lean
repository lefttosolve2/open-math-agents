import OMAStatements.S_mse_604121

namespace OMA.Proof_mse_604121

private lemma den_div_natCast_le (p m : ℕ) (hm : 0 < m) : ((p : ℚ) / (m : ℚ)).den ≤ m := by
  have h1 : (p : ℚ) / (m : ℚ) = Rat.divInt (p : ℤ) (m : ℤ) := by
    rw [← Rat.intCast_div_eq_divInt, Int.cast_natCast, Int.cast_natCast]
  rw [h1]
  exact Nat.le_of_dvd hm (Int.natCast_dvd_natCast.mp (Rat.den_dvd (p : ℤ) (m : ℤ)))

private lemma dirichlet_approx (α : ℝ) (hα : 3 ≤ α) (K : ℕ) (hK : 0 < K) :
    ∃ k p : ℕ, 1 ≤ k ∧ k ≤ K ∧ |(p : ℝ) - (k : ℝ) * α| < 1 / (K : ℝ) := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let bin : Fin (K + 1) → Fin K := fun i =>
    ⟨Int.toNat ⌊(K : ℝ) * Int.fract ((i : ℝ) * α)⌋, by
      have h0 : 0 ≤ (K : ℝ) * Int.fract ((i : ℝ) * α) :=
        mul_nonneg hKr.le (Int.fract_nonneg _)
      have hlt : (K : ℝ) * Int.fract ((i : ℝ) * α) < (K : ℝ) := by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hKr
      have hfl0 : 0 ≤ ⌊(K : ℝ) * Int.fract ((i : ℝ) * α)⌋ := Int.floor_nonneg.mpr h0
      have hflt : ⌊(K : ℝ) * Int.fract ((i : ℝ) * α)⌋ < (K : ℤ) := by
        exact Int.floor_lt.mpr (by simpa using hlt)
      omega⟩
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by
    simp
  obtain ⟨a, b, hab, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  suffices h : ∀ i j : Fin (K + 1), i < j → bin i = bin j →
      ∃ k p : ℕ, 1 ≤ k ∧ k ≤ K ∧ |(p : ℝ) - (k : ℝ) * α| < 1 / (K : ℝ) by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact h a b hlt hbin
    · exact h b a hgt hbin.symm
  intro i j hij hbij
  let k : ℕ := (j : ℕ) - (i : ℕ)
  have hk1 : 1 ≤ k := by omega
  have hkK : k ≤ K := by omega
  let z : ℤ := ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋
  have hdiff_eq : (z : ℝ) - (k : ℝ) * α =
      Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α) := by
    have hkcast : (k : ℝ) = (j : ℝ) - (i : ℝ) := by
      have hij' : (i : ℕ) ≤ (j : ℕ) := le_of_lt hij
      rw [Nat.cast_sub hij']
    simp only [z, Int.cast_sub, hkcast, Int.fract]
    ring
  have hbin_val : ⌊(K : ℝ) * Int.fract ((i : ℝ) * α)⌋ =
      ⌊(K : ℝ) * Int.fract ((j : ℝ) * α)⌋ := by
    have hi0 : 0 ≤ ⌊(K : ℝ) * Int.fract ((i : ℝ) * α)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hKr.le (Int.fract_nonneg _))
    have hj0 : 0 ≤ ⌊(K : ℝ) * Int.fract ((j : ℝ) * α)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hKr.le (Int.fract_nonneg _))
    have hval : (bin i).1 = (bin j).1 := congrArg Fin.val hbij
    dsimp [bin] at hval
    omega
  set B : ℤ := ⌊(K : ℝ) * Int.fract ((i : ℝ) * α)⌋
  have hi_lo : (B : ℝ) ≤ (K : ℝ) * Int.fract ((i : ℝ) * α) := Int.floor_le _
  have hi_hi : (K : ℝ) * Int.fract ((i : ℝ) * α) < (B : ℝ) + 1 := Int.lt_floor_add_one _
  have hj_lo : (B : ℝ) ≤ (K : ℝ) * Int.fract ((j : ℝ) * α) := by
    rw [hbin_val]
    exact Int.floor_le _
  have hj_hi : (K : ℝ) * Int.fract ((j : ℝ) * α) < (B : ℝ) + 1 := by
    rw [hbin_val]
    exact Int.lt_floor_add_one _
  have hKdiff_abs : |(K : ℝ) * ((z : ℝ) - (k : ℝ) * α)| < 1 := by
    rw [hdiff_eq, mul_sub, abs_lt]
    constructor <;> linarith
  have hdiff_lt : |(z : ℝ) - (k : ℝ) * α| < 1 / (K : ℝ) := by
    rw [abs_mul, abs_of_pos hKr] at hKdiff_abs
    exact (lt_div_iff₀' hKr).mpr hKdiff_abs
  have hz_pos : 0 < z := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h1K : 1 / (K : ℝ) ≤ 1 := by
      rw [div_le_one hKr]
      exact_mod_cast hK
    have hlow : -(1 / (K : ℝ)) < (z : ℝ) - (k : ℝ) * α := (abs_lt.mp hdiff_lt).1
    have hzreal : (0 : ℝ) < (z : ℝ) := by nlinarith
    exact Int.cast_pos.mp hzreal
  refine ⟨k, z.toNat, hk1, hkK, ?_⟩
  have hzp : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    have hzeq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_pos.le
    exact_mod_cast hzeq
  rwa [hzp]

end OMA.Proof_mse_604121

theorem OMA.solution : type_of% @OMA.S_mse_604121.main := by
  intro c hc
  let m : ℕ := Nat.ceil (5 / c) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hmr_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hm_gt : 5 / c < (m : ℝ) := by
    have h1 : 5 / c ≤ (Nat.ceil (5 / c) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (Nat.ceil (5 / c) : ℝ) + 1 := by
      push_cast [m]
      rfl
    linarith
  have hpi_bound : (Real.pi + 1) / (m : ℝ) < c := by
    have h5c : 5 / (m : ℝ) < c := by
      rw [div_lt_iff₀ hmr_pos]
      have := (div_lt_iff₀ hc).mp hm_gt
      linarith
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hnum : (Real.pi + 1) / (m : ℝ) < 5 / (m : ℝ) := by
      exact div_lt_div_of_pos_right (by linarith) hmr_pos
    exact hnum.trans h5c
  refine ⟨m, ?_⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  let S : Set ℚ := {q : ℚ | q.den ≤ m ∧ |(q : ℝ) * Real.sin (q : ℝ)| < c}
  change ∀ q ∈ S, q ≤ B at hB
  by_cases hcomm : ∃ k p : ℕ, 1 ≤ k ∧ (p : ℝ) = (k : ℝ) * ((m : ℝ) * Real.pi)
  · rcases hcomm with ⟨k, p, hk1, hkp⟩
    let r : ℕ := max (Nat.ceil (B : ℝ) + 1) 1
    have hr1 : 1 ≤ r := le_max_right _ _
    have hBr : (B : ℝ) < (r : ℝ) := by
      have h1 : (B : ℝ) ≤ (Nat.ceil (B : ℝ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (B : ℝ) : ℝ) + 1 ≤ (r : ℝ) := by
        exact_mod_cast le_max_left (Nat.ceil (B : ℝ) + 1) 1
      linarith
    let q : ℚ := ((r * p : ℕ) : ℚ) / (m : ℚ)
    have hq_mem : q ∈ S := by
      refine ⟨OMA.Proof_mse_604121.den_div_natCast_le (r * p) m hm_pos, ?_⟩
      have hq_real : (q : ℝ) = ((r * k : ℕ) : ℝ) * Real.pi := by
        push_cast [q]
        rw [hkp]
        field_simp [hmr_pos.ne']
      have hsin0 : Real.sin (q : ℝ) = 0 := by
        rw [hq_real]
        have h0 := Real.sin_sub_nat_mul_pi (((r * k : ℕ) : ℝ) * Real.pi) (r * k)
        rw [sub_self, Real.sin_zero] at h0
        have hneg : ((-1 : ℝ) ^ (r * k)) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp h0.symm).resolve_left hneg
      simp [hsin0, hc]
    have hq_gt : B < q := by
      rw [← Rat.cast_lt (K := ℝ)]
      have hq_real : (q : ℝ) = (r : ℝ) * (k : ℝ) * Real.pi := by
        push_cast [q]
        rw [hkp]
        field_simp [hmr_pos.ne']
      have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hkpi : (1 : ℝ) ≤ (k : ℝ) * Real.pi := by nlinarith
      have hr_le : (r : ℝ) ≤ (r : ℝ) * ((k : ℝ) * Real.pi) := le_mul_of_one_le_right hr0.le hkpi
      linarith [hq_real, hBr, hr_le]
    exact (not_le_of_gt hq_gt) (hB q hq_mem)
  · push Not at hcomm
    let N : ℕ := max (Nat.ceil (B : ℝ) + 1) 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hBN : (B : ℝ) < (N : ℝ) := by
      have h1 : (B : ℝ) ≤ (Nat.ceil (B : ℝ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (B : ℝ) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast le_max_left (Nat.ceil (B : ℝ) + 1) 1
      linarith
    let T : Finset (ℕ × ℕ) := Finset.Icc 1 N ×ˢ Finset.range (4 * m * N + 2)
    have hT_ne : T.Nonempty := by
      refine ⟨(1, 0), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩, ?_⟩⟩
      exact Finset.mem_range.mpr (Nat.succ_pos _)
    let gaps : Finset ℝ :=
      T.image (fun kp => |(kp.2 : ℝ) - (kp.1 : ℝ) * ((m : ℝ) * Real.pi)|)
    have hgaps_ne : gaps.Nonempty := hT_ne.image _
    let δ₀ : ℝ := gaps.min' hgaps_ne
    have hδ₀_pos : 0 < δ₀ := by
      have hmem := gaps.min'_mem hgaps_ne
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨⟨k₀, p₀⟩, hk₀T, hk₀eq⟩
      have hk₀1 : 1 ≤ k₀ := (Finset.mem_Icc.mp (Finset.mem_product.mp hk₀T).1).1
      dsimp only [δ₀]
      rw [← hk₀eq, abs_pos, sub_ne_zero]
      exact hcomm k₀ p₀ hk₀1
    let δ : ℝ := min 1 δ₀
    have hδ_pos : 0 < δ := lt_min one_pos hδ₀_pos
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le : ∀ k p : ℕ, 1 ≤ k → k ≤ N → p < 4 * m * N + 2 →
        δ ≤ |(p : ℝ) - (k : ℝ) * ((m : ℝ) * Real.pi)| := by
      intro k p hk1 hkN hp
      have hmem : |(p : ℝ) - (k : ℝ) * ((m : ℝ) * Real.pi)| ∈ gaps := by
        refine Finset.mem_image.mpr ⟨(k, p), Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk1, hkN⟩, Finset.mem_range.mpr hp⟩, rfl⟩
      exact le_trans (min_le_right _ _) (Finset.min'_le _ _ hmem)
    let K : ℕ := max N (Nat.ceil (1 / δ) + 1)
    have hK_pos : 0 < K := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right N _)
    have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have h1K_lt_δ : 1 / (K : ℝ) < δ := by
      have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / δ) : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast le_max_right N (Nat.ceil (1 / δ) + 1)
      have h3 : 1 / δ < (K : ℝ) := by linarith
      rw [div_lt_iff₀ hKr]
      have h4 := (div_lt_iff₀ hδ_pos).mp h3
      linarith
    have hα3 : 3 ≤ (m : ℝ) * Real.pi := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    obtain ⟨k, p, hk1, hkK, happrox⟩ :=
      OMA.Proof_mse_604121.dirichlet_approx ((m : ℝ) * Real.pi) hα3 K hK_pos
    have hlt1 : |(p : ℝ) - (k : ℝ) * ((m : ℝ) * Real.pi)| < 1 :=
      lt_of_lt_of_le (lt_trans happrox h1K_lt_δ) hδ_le1
    have hNk : N < k := by
      by_contra! hkN
      have hp_lt : p < 4 * m * N + 2 := by
        have hpr1 : (p : ℝ) < (k : ℝ) * ((m : ℝ) * Real.pi) + 1 := by
          linarith [(abs_lt.mp hlt1).2]
        have hkNr : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hm_pi : (m : ℝ) * Real.pi ≤ (m : ℝ) * 4 := by nlinarith
        have hkm_pi : (k : ℝ) * ((m : ℝ) * Real.pi) ≤ (N : ℝ) * ((m : ℝ) * 4) :=
          mul_le_mul hkNr hm_pi (by positivity) (by positivity)
        have hpr2 : (p : ℝ) < ((4 * m * N + 2 : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast hpr2
      have hbad := hδ_le k p hk1 hkN hp_lt
      linarith [lt_trans happrox h1K_lt_δ]
    let q : ℚ := (p : ℚ) / (m : ℚ)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have hkNr : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hlow : (k : ℝ) * ((m : ℝ) * Real.pi) - 1 < (p : ℝ) := by
        linarith [(abs_lt.mp hlt1).1]
      have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      push_cast at hkNr
      nlinarith
    have hq_mem : q ∈ S := by
      refine ⟨OMA.Proof_mse_604121.den_div_natCast_le p m hm_pos, ?_⟩
      have hq_nonneg : 0 ≤ (q : ℝ) := by
        push_cast [q]
        exact div_nonneg hp_pos.le hmr_pos.le
      have hq_pos : 0 < (q : ℝ) := by
        push_cast [q]
        exact div_pos hp_pos hmr_pos
      have hsin_eq : |Real.sin (q : ℝ)| = |Real.sin ((q : ℝ) - (k : ℝ) * Real.pi)| := by
        rw [Real.sin_sub_nat_mul_pi (q : ℝ) k, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul]
      have hsin_le : |Real.sin (q : ℝ)| < (1 / (K : ℝ)) / (m : ℝ) := by
        rw [hsin_eq]
        refine lt_of_le_of_lt Real.abs_sin_le_abs ?_
        have hsub : (q : ℝ) - (k : ℝ) * Real.pi =
            ((p : ℝ) - (k : ℝ) * ((m : ℝ) * Real.pi)) / (m : ℝ) := by
          push_cast [q]
          field_simp [hmr_pos.ne']
        rw [hsub, abs_div, abs_of_pos hmr_pos]
        exact div_lt_div_of_pos_right happrox hmr_pos
      have hmul1 : |(q : ℝ) * Real.sin (q : ℝ)| < (q : ℝ) * ((1 / (K : ℝ)) / (m : ℝ)) := by
        rw [abs_mul, abs_of_nonneg hq_nonneg]
        exact mul_lt_mul_of_pos_left hsin_le hq_pos
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk1)
      have h1K_le_1k : 1 / (K : ℝ) ≤ 1 / (k : ℝ) := by
        exact one_div_le_one_div_of_le hk_pos (by exact_mod_cast hkK)
      have hp_ub : (p : ℝ) ≤ (k : ℝ) * ((m : ℝ) * Real.pi + 1) := by
        have h1 : (p : ℝ) < (k : ℝ) * ((m : ℝ) * Real.pi) + 1 := by
          linarith [(abs_lt.mp hlt1).2]
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith
      have hq_ub : (q : ℝ) ≤ (k : ℝ) * ((m : ℝ) * Real.pi + 1) / (m : ℝ) := by
        push_cast [q]
        exact div_le_div_of_nonneg_right hp_ub hmr_pos.le
      have hmul2 : (q : ℝ) * ((1 / (K : ℝ)) / (m : ℝ)) ≤
          ((k : ℝ) * ((m : ℝ) * Real.pi + 1) / (m : ℝ)) * ((1 / (k : ℝ)) / (m : ℝ)) := by
        refine mul_le_mul hq_ub (div_le_div_of_nonneg_right h1K_le_1k hmr_pos.le)
          (div_nonneg (one_div_nonneg.mpr hKr.le) hmr_pos.le) ?_
        positivity
      have hsimp : ((k : ℝ) * ((m : ℝ) * Real.pi + 1) / (m : ℝ)) * ((1 / (k : ℝ)) / (m : ℝ)) =
          ((m : ℝ) * Real.pi + 1) / ((m : ℝ) * (m : ℝ)) := by
        field_simp [hk_pos.ne', hmr_pos.ne']
      have hpi_le : ((m : ℝ) * Real.pi + 1) / ((m : ℝ) * (m : ℝ)) ≤ (Real.pi + 1) / (m : ℝ) := by
        have hnum : (m : ℝ) * Real.pi + 1 ≤ (m : ℝ) * (Real.pi + 1) := by linarith
        calc
          ((m : ℝ) * Real.pi + 1) / ((m : ℝ) * (m : ℝ))
              ≤ ((m : ℝ) * (Real.pi + 1)) / ((m : ℝ) * (m : ℝ)) :=
            div_le_div_of_nonneg_right hnum (mul_nonneg hmr_pos.le hmr_pos.le)
          _ = (Real.pi + 1) / (m : ℝ) := by
            field_simp [hmr_pos.ne']
      exact hmul1.trans_le (hmul2.trans (hsimp.symm ▸ hpi_le)) |>.trans hpi_bound
    have hq_gt : B < q := by
      rw [← Rat.cast_lt (K := ℝ)]
      have hkNr : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hlow : (k : ℝ) * ((m : ℝ) * Real.pi) - 1 < (p : ℝ) := by
        linarith [(abs_lt.mp hlt1).1]
      have hNm_lt_p : (N : ℝ) * (m : ℝ) < (p : ℝ) := by
        push_cast at hkNr
        nlinarith
      have hN_lt_q : (N : ℝ) < (q : ℝ) := by
        push_cast [q]
        exact (lt_div_iff₀ hmr_pos).mpr hNm_lt_p
      exact hBN.trans hN_lt_q
    exact (not_le_of_gt hq_gt) (hB q hq_mem)
