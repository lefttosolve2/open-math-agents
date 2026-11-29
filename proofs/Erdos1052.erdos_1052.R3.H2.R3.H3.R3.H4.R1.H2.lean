import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1

/-- Chord bound for the convex function `(1 + x) ^ k` on `[0, 1]`. -/
theorem OMA.Erdos1052Gap.chord (k : ℕ) (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) ^ k ≤ 1 + (2 ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2k : (1:ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hxx : x * x ≤ x := by nlinarith
    have hstep := mul_le_mul_of_nonneg_right ih (by linarith : (0:ℚ) ≤ 1 + x)
    rw [pow_succ, pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2k) (sub_nonneg.mpr hxx)]

/-- Products of at most `B` factors `1 + 1/q` that stay below a bound `c` stay below it by a
uniform margin. -/
theorem OMA.Erdos1052Gap.gap (B : ℕ) : ∀ c : ℚ, ∃ δ : ℚ, 0 < δ ∧
    ∀ (s : Finset ℕ) (q : ℕ → ℕ), s.card ≤ B → (∀ i ∈ s, 0 < q i) →
      ∏ i ∈ s, (1 + ((q i : ℚ))⁻¹) < c → ∏ i ∈ s, (1 + ((q i : ℚ))⁻¹) ≤ c - δ := by
  induction B with
  | zero =>
    intro c
    rcases le_or_gt c 1 with hc | hc
    · refine ⟨1, one_pos, fun s q hs _ hP => ?_⟩
      have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hs0] at hP
      simp at hP
      linarith
    · refine ⟨c - 1, by linarith, fun s q hs _ _ => ?_⟩
      have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hs0]
      simp
  | succ B ih =>
    intro c
    rcases le_or_gt c 1 with hc | hc
    · refine ⟨1, one_pos, fun s q hs hq hP => ?_⟩
      have h1 : (1:ℚ) ≤ ∏ i ∈ s, (1 + ((q i : ℚ))⁻¹) :=
        Finset.one_le_prod fun i _ => by
          have : (0:ℚ) ≤ ((q i : ℚ))⁻¹ := by positivity
          linarith
      linarith
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (2:ℚ) ^ (B + 2) / (c - 1) < M + 1 :=
      ⟨⌈(2:ℚ) ^ (B + 2) / (c - 1)⌉₊, by
        have := Nat.le_ceil ((2:ℚ) ^ (B + 2) / (c - 1)); linarith⟩
    choose δf hδpos hδ using fun v : ℕ => ih (c / (1 + ((v : ℚ))⁻¹))
    obtain ⟨v0, -, hv0min⟩ : ∃ v0 ∈ Finset.range (M + 1),
        ∀ v ∈ Finset.range (M + 1), δf v0 ≤ δf v :=
      Finset.exists_min_image _ δf ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    refine ⟨min (δf v0) ((c - 1) / 2), lt_min (hδpos v0) (by linarith),
      fun s q hs hq hP => ?_⟩
    have hmin1 : min (δf v0) ((c - 1) / 2) ≤ δf v0 := min_le_left _ _
    have hmin2 : min (δf v0) ((c - 1) / 2) ≤ (c - 1) / 2 := min_le_right _ _
    by_cases hsmall : ∃ i ∈ s, q i ≤ M
    · obtain ⟨i, hi, hqi⟩ := hsmall
      have hsplit : ∏ j ∈ s, (1 + ((q j : ℚ))⁻¹)
          = (1 + ((q i : ℚ))⁻¹) * ∏ j ∈ s.erase i, (1 + ((q j : ℚ))⁻¹) :=
        (Finset.mul_prod_erase s (fun j => 1 + ((q j : ℚ))⁻¹) hi).symm
      rw [hsplit] at hP ⊢
      have hinv : (0:ℚ) ≤ ((q i : ℚ))⁻¹ := by positivity
      have hvpos : (0:ℚ) < 1 + ((q i : ℚ))⁻¹ := by linarith
      have hP' : ∏ j ∈ s.erase i, (1 + ((q j : ℚ))⁻¹) < c / (1 + ((q i : ℚ))⁻¹) := by
        rw [lt_div_iff₀ hvpos, mul_comm]; exact hP
      have hcard' : (s.erase i).card ≤ B := by rw [Finset.card_erase_of_mem hi]; omega
      have hle := hδ (q i) (s.erase i) q hcard' (fun j hj => hq j (Finset.mem_of_mem_erase hj)) hP'
      have hmin : δf v0 ≤ δf (q i) := hv0min (q i) (Finset.mem_range.mpr (by omega))
      have hdpos := hδpos (q i)
      have hcv : (1 + ((q i : ℚ))⁻¹) * (c / (1 + ((q i : ℚ))⁻¹)) = c := by field_simp
      have key : (1 + ((q i : ℚ))⁻¹) * ∏ j ∈ s.erase i, (1 + ((q j : ℚ))⁻¹)
          ≤ c - (1 + ((q i : ℚ))⁻¹) * δf (q i) := by
        calc (1 + ((q i : ℚ))⁻¹) * ∏ j ∈ s.erase i, (1 + ((q j : ℚ))⁻¹)
            ≤ (1 + ((q i : ℚ))⁻¹) * (c / (1 + ((q i : ℚ))⁻¹) - δf (q i)) :=
              mul_le_mul_of_nonneg_left hle hvpos.le
          _ = (1 + ((q i : ℚ))⁻¹) * (c / (1 + ((q i : ℚ))⁻¹)) - (1 + ((q i : ℚ))⁻¹) * δf (q i) := by
              ring
          _ = c - (1 + ((q i : ℚ))⁻¹) * δf (q i) := by rw [hcv]
      have h3 : δf (q i) ≤ (1 + ((q i : ℚ))⁻¹) * δf (q i) := by nlinarith
      linarith
    · push_neg at hsmall
      have hxle : ∀ i ∈ s, (1 + ((q i : ℚ))⁻¹) ≤ 1 + 1 / ((M : ℚ) + 1) := by
        intro i hi
        have hMq : (M : ℚ) + 1 ≤ q i := by exact_mod_cast hsmall i hi
        have : ((q i : ℚ))⁻¹ ≤ 1 / ((M : ℚ) + 1) := by
          rw [one_div]; exact inv_anti₀ (by positivity) hMq
        linarith
      have hprod : ∏ i ∈ s, (1 + ((q i : ℚ))⁻¹) ≤ (1 + 1 / ((M : ℚ) + 1)) ^ s.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun i _ => by positivity) hxle
      have hMpos : (0:ℚ) < (M : ℚ) + 1 := by positivity
      have hx0 : (0:ℚ) ≤ 1 / ((M : ℚ) + 1) := by positivity
      have hx1 : 1 / ((M : ℚ) + 1) ≤ 1 := by
        rw [div_le_one hMpos]
        have : (0:ℚ) ≤ M := Nat.cast_nonneg M
        linarith
      have hmono : (1 + 1 / ((M : ℚ) + 1)) ^ s.card ≤ (1 + 1 / ((M : ℚ) + 1)) ^ (B + 1) :=
        pow_le_pow_right₀ (by linarith) hs
      have hch := OMA.Erdos1052Gap.chord (B + 1) (1 / ((M : ℚ) + 1)) hx0 hx1
      have hM' : (2:ℚ) ^ (B + 1) * (1 / ((M : ℚ) + 1)) < (c - 1) / 2 := by
        rw [div_lt_iff₀ (by linarith : (0:ℚ) < c - 1)] at hM
        rw [mul_one_div, div_lt_iff₀ hMpos]
        have h22 : (2:ℚ) ^ (B + 2) = 2 * 2 ^ (B + 1) := by ring
        nlinarith
      have hexp : (2 ^ (B + 1) - 1) * (1 / ((M : ℚ) + 1)) ≤ 2 ^ (B + 1) * (1 / ((M : ℚ) + 1)) := by
        nlinarith
      linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1.H2 := by
  intro B
  obtain ⟨δ, hδ, h⟩ := OMA.Erdos1052Gap.gap B 2
  refine ⟨⌈1 / δ⌉₊, fun s q hs hq hP => ?_⟩
  have h1 := h s q hs hq hP
  have hc := Nat.le_ceil (1 / δ)
  have hD : 1 / ((⌈1 / δ⌉₊ : ℚ) + 1) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have h1' : δ * (1 / δ) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hc hδ.le]
  linarith
