import OMAStatements.S_mo_249889

namespace OMA.P_mo_249889

open OMA.S_mo_249889

private noncomputable def tailSum (p : ℝ) (n e : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc e (n + e),
    ((n + e).choose i : ℝ) * (1 - p) ^ i * p ^ (n + e - i)

private lemma tailSum_eq_range (p : ℝ) (n e : ℕ) :
    tailSum p n e =
      ∑ j ∈ Finset.range (n + 1),
        ((n + e).choose j : ℝ) * (1 - p) ^ (n + e - j) * p ^ j := by
  unfold tailSum
  refine Finset.sum_nbij (fun i => n + e - i) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ h
    rcases Finset.mem_Icc.mp hi₁ with ⟨_, h2⟩
    rcases Finset.mem_Icc.mp hi₂ with ⟨_, h4⟩
    dsimp only at h
    omega
  · intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine ⟨n + e - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
    have hsub : n + e - (n + e - i) = i := by omega
    have hch : (n + e).choose i = (n + e).choose (n + e - i) := (Nat.choose_symm h2).symm
    rw [hsub, hch]

private lemma tailSum_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n e : ℕ) :
    0 ≤ tailSum p n e := by
  unfold tailSum
  apply Finset.sum_nonneg
  intro i _
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

private lemma tailSum_succ_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n e : ℕ) :
    tailSum p n (e + 1) ≤ tailSum p n e := by
  rw [tailSum_eq_range, tailSum_eq_range]
  have hsplit :
      ∑ j ∈ Finset.range (n + 1),
          ((n + (e + 1)).choose j : ℝ) * (1 - p) ^ (n + (e + 1) - j) * p ^ j
      = (∑ j ∈ Finset.range (n + 1),
            ((n + e).choose j : ℝ) * (1 - p) ^ (n + e + 1 - j) * p ^ j) +
        (∑ j ∈ Finset.range n,
            ((n + e).choose j : ℝ) * (1 - p) ^ (n + e - j) * p ^ (j + 1)) := by
    rw [Finset.sum_range_succ']
    have h0 : ((n + (e + 1)).choose 0 : ℝ) * (1 - p) ^ (n + (e + 1) - 0) * p ^ 0 =
        ((n + e).choose 0 : ℝ) * (1 - p) ^ (n + e + 1 - 0) * p ^ 0 := by
      simp [Nat.add_assoc]
    have hrest :
        ∑ k ∈ Finset.range n,
            ((n + (e + 1)).choose (k + 1) : ℝ) * (1 - p) ^ (n + (e + 1) - (k + 1)) * p ^ (k + 1)
        = (∑ k ∈ Finset.range n,
              ((n + e).choose (k + 1) : ℝ) * (1 - p) ^ (n + e + 1 - (k + 1)) * p ^ (k + 1)) +
          (∑ k ∈ Finset.range n,
              ((n + e).choose k : ℝ) * (1 - p) ^ (n + e - k) * p ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hne : n + (e + 1) = (n + e) + 1 := by omega
      have hsub2 : n + e + 1 - (k + 1) = n + e - k := by omega
      rw [hne, Nat.choose_succ_succ, Nat.cast_add, hsub2]
      ring
    rw [h0, hrest]
    conv_rhs => rw [Finset.sum_range_succ']
    ring
  have hone :
      ∑ j ∈ Finset.range (n + 1),
          ((n + e).choose j : ℝ) * (1 - p) ^ (n + e - j) * p ^ j
      = (∑ j ∈ Finset.range (n + 1),
            ((n + e).choose j : ℝ) * (1 - p) ^ (n + e + 1 - j) * p ^ j) +
        (∑ j ∈ Finset.range (n + 1),
            ((n + e).choose j : ℝ) * (1 - p) ^ (n + e - j) * p ^ (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : n + e + 1 - j = (n + e - j) + 1 := by omega
    rw [hexp, pow_succ, pow_succ]
    ring
  rw [hsplit, hone]
  have hlast :
      ∑ j ∈ Finset.range (n + 1),
          ((n + e).choose j : ℝ) * (1 - p) ^ (n + e - j) * p ^ (j + 1) =
      (∑ j ∈ Finset.range n,
          ((n + e).choose j : ℝ) * (1 - p) ^ (n + e - j) * p ^ (j + 1)) +
      ((n + e).choose n : ℝ) * (1 - p) ^ (n + e - n) * p ^ (n + 1) :=
    Finset.sum_range_succ _ n
  have hterm : 0 ≤ ((n + e).choose n : ℝ) * (1 - p) ^ (n + e - n) * p ^ (n + 1) := by
    have h1p : 0 ≤ 1 - p := by linarith
    positivity
  linarith

private lemma tailSum_anti {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Antitone (tailSum p n) :=
  antitone_nat_of_succ_le (fun e => tailSum_succ_le hp0 hp1 n e)

private lemma charge_eq_tailSum (a b p : ℝ) (n e : ℕ) :
    charge a b p n e = b * tailSum p n e / (((e : ℝ) + a) * ((e : ℝ) + (n : ℝ))) := rfl

private lemma charge_nonneg {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n L e : ℕ} (hLn : 0 < L + n) (he : L ≤ e) : 0 ≤ charge a b p n e := by
  rw [charge_eq_tailSum]
  have ht : 0 ≤ tailSum p n e := tailSum_nonneg hp0 hp1 n e
  have h1 : (0 : ℝ) < (e : ℝ) + a := by positivity
  have h2 : (0 : ℝ) < (e : ℝ) + (n : ℝ) := by
    have : (0 : ℝ) < ((e + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    push_cast at this
    exact this
  positivity

private lemma charge_anti {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n L e₁ e₂ : ℕ} (hLn : 0 < L + n) (he₁ : L ≤ e₁) (hle : e₁ ≤ e₂) :
    charge a b p n e₂ ≤ charge a b p n e₁ := by
  rw [charge_eq_tailSum, charge_eq_tailSum]
  have ht₂ : 0 ≤ tailSum p n e₂ := tailSum_nonneg hp0 hp1 n e₂
  have ht_le : tailSum p n e₂ ≤ tailSum p n e₁ := tailSum_anti hp0 hp1 n hle
  have hnum : b * tailSum p n e₂ ≤ b * tailSum p n e₁ :=
    mul_le_mul_of_nonneg_left ht_le hb.le
  have hd1_pos : (0 : ℝ) < ((e₁ : ℝ) + a) * ((e₁ : ℝ) + (n : ℝ)) := by
    have h1 : (0 : ℝ) < (e₁ : ℝ) + a := by positivity
    have h2 : (0 : ℝ) < (e₁ : ℝ) + (n : ℝ) := by
      have : (0 : ℝ) < ((e₁ + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      push_cast at this
      exact this
    positivity
  have hd_le : ((e₁ : ℝ) + a) * ((e₁ : ℝ) + (n : ℝ)) ≤ ((e₂ : ℝ) + a) * ((e₂ : ℝ) + (n : ℝ)) := by
    have he_le : (e₁ : ℝ) ≤ (e₂ : ℝ) := Nat.cast_le.mpr hle
    have h1 : (e₁ : ℝ) + a ≤ (e₂ : ℝ) + a := by linarith
    have h2 : (e₁ : ℝ) + (n : ℝ) ≤ (e₂ : ℝ) + (n : ℝ) := by linarith
    have h1p : (0 : ℝ) ≤ (e₁ : ℝ) + a := by positivity
    have h2p : (0 : ℝ) ≤ (e₁ : ℝ) + (n : ℝ) := by positivity
    exact mul_le_mul h1 h2 h2p (by linarith)
  have ht₁ : 0 ≤ tailSum p n e₁ := tailSum_nonneg hp0 hp1 n e₁
  exact div_le_div₀ (by positivity) hnum hd1_pos hd_le

private lemma exists_grid_approx {k U m : ℕ} (hk : 0 < k) (hmU : m ≤ U) :
    ∃ r ∈ grid k (Nat.log 2 U + 1), m ≤ r ∧ k * r ≤ (k + 1) * m := by
  by_cases hsmall : m ≤ 2 * k + 1
  · refine ⟨m, ?_, le_rfl, Nat.mul_le_mul_right m (Nat.le_succ k)⟩
    unfold grid
    refine Finset.mem_image.mpr ⟨(0, m), ?_, by simp⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · push Not at hsmall
    let i := Nat.log 2 (m / k)
    have hmk_pos : 0 < m / k := Nat.div_pos (by omega) hk
    have hpow_le : 2 ^ i ≤ m / k := Nat.pow_log_le_self 2 (by omega)
    have hpow_gt : m / k < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by omega) (m / k)
    have h2i_pos : 0 < 2 ^ i := by positivity
    have hi_le : i ≤ Nat.log 2 U := by
      apply Nat.log_mono_right
      exact (Nat.div_le_self m k).trans hmU
    let q := m / 2 ^ i
    let r := 2 ^ i * (q + 1)
    have hm_lt : m < k * 2 ^ (i + 1) := by
      have h1 : m < k * (m / k + 1) := by
        have := Nat.lt_div_mul_add hk (a := m)
        linarith [Nat.mul_comm (m / k) k]
      have h2 : m / k + 1 ≤ 2 ^ (i + 1) := hpow_gt
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left k h2)
    have hq_lt : q < 2 * k := by
      rw [Nat.div_lt_iff_lt_mul h2i_pos]
      have hpow_eq : k * 2 ^ (i + 1) = 2 * k * 2 ^ i := by ring
      omega
    refine ⟨r, ?_, ?_, ?_⟩
    · unfold grid
      refine Finset.mem_image.mpr ⟨(i, q + 1), ?_, rfl⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · have hdm : m = 2 ^ i * q + m % 2 ^ i := (Nat.div_add_mod m (2 ^ i)).symm
      have hrem : m % 2 ^ i < 2 ^ i := Nat.mod_lt m h2i_pos
      have : r = 2 ^ i * q + 2 ^ i := by ring
      omega
    · have h1 : r ≤ m + 2 ^ i := by
        have hdm : 2 ^ i * q ≤ m := Nat.mul_div_le m (2 ^ i)
        have : r = 2 ^ i * q + 2 ^ i := by ring
        omega
      have h2 : k * 2 ^ i ≤ m := by
        calc k * 2 ^ i ≤ k * (m / k) := Nat.mul_le_mul_left k hpow_le
          _ ≤ m := Nat.mul_div_le m k
      calc k * r ≤ k * (m + 2 ^ i) := Nat.mul_le_mul_left k h1
        _ = k * m + k * 2 ^ i := Nat.mul_add k m (2 ^ i)
        _ ≤ k * m + m := Nat.add_le_add_left h2 (k * m)
        _ = (k + 1) * m := by ring

end OMA.P_mo_249889

theorem OMA.solution : type_of% @OMA.S_mo_249889.main := by
  intro a b p s c n L k ha hb hp0 hp1 hs hLn hk
  dsimp only
  set F := OMA.S_mo_249889.cost a b p s c n
  set U := L + ⌊OMA.S_mo_249889.charge a b p n L / s⌋₊
  set d := Nat.log 2 U + 1
  have hgt : ∀ e > U, F L < F e := by
    intro e he
    have heL : L ≤ e := by omega
    have hce_nonneg : 0 ≤ OMA.S_mo_249889.charge a b p n e :=
      OMA.P_mo_249889.charge_nonneg ha hb hp0 hp1 hLn heL
    have hfl : OMA.S_mo_249889.charge a b p n L / s < (⌊OMA.S_mo_249889.charge a b p n L / s⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hdiff : ((⌊OMA.S_mo_249889.charge a b p n L / s⌋₊ : ℝ) + 1) ≤ (e : ℝ) - (L : ℝ) := by
      have hnat : L + ⌊OMA.S_mo_249889.charge a b p n L / s⌋₊ + 1 ≤ e := by omega
      have hcast : ((L + ⌊OMA.S_mo_249889.charge a b p n L / s⌋₊ + 1 : ℕ) : ℝ) ≤ (e : ℝ) :=
        Nat.cast_le.mpr hnat
      push_cast at hcast
      linarith
    have hmul : OMA.S_mo_249889.charge a b p n L < s * ((e : ℝ) - (L : ℝ)) := by
      have h1 : OMA.S_mo_249889.charge a b p n L / s < (e : ℝ) - (L : ℝ) := lt_of_lt_of_le hfl hdiff
      linarith [(div_lt_iff₀ hs).mp h1]
    change OMA.S_mo_249889.charge a b p n L + s * (L : ℝ) + c <
      OMA.S_mo_249889.charge a b p n e + s * (e : ℝ) + c
    linarith
  have hmin : ∃ m ∈ Finset.Icc L U, ∀ e ≥ L, F m ≤ F e := by
    have hne : (Finset.Icc L U).Nonempty := ⟨L, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩⟩
    obtain ⟨m, hm, hmin_icc⟩ := Finset.exists_min_image (Finset.Icc L U) F hne
    refine ⟨m, hm, ?_⟩
    intro e he
    by_cases heU : e ≤ U
    · exact hmin_icc e (Finset.mem_Icc.mpr ⟨he, heU⟩)
    · have hL_icc : L ∈ Finset.Icc L U := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩
      exact (hmin_icc L hL_icc).trans (hgt e (by omega)).le
  have hcard : (OMA.S_mo_249889.grid k d).card ≤ (d + 1) * (2 * k + 2) := by
    unfold OMA.S_mo_249889.grid
    calc (((Finset.range (d + 1)) ×ˢ (Finset.range (2 * k + 2))).image
            (fun ij => 2 ^ ij.1 * ij.2)).card
        ≤ ((Finset.range (d + 1)) ×ˢ (Finset.range (2 * k + 2))).card := Finset.card_image_le
      _ = (d + 1) * (2 * k + 2) := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  refine ⟨hmin, hgt, hcard, ?_⟩
  obtain ⟨m, hm, hopt⟩ := hmin
  rcases Finset.mem_Icc.mp hm with ⟨hLm, hmU⟩
  obtain ⟨r, hr_grid, hmr, hkr⟩ := OMA.P_mo_249889.exists_grid_approx hk hmU
  refine ⟨r, hr_grid, hLm.trans hmr, ?_⟩
  intro e he
  have hchr : OMA.S_mo_249889.charge a b p n r ≤ OMA.S_mo_249889.charge a b p n m :=
    OMA.P_mo_249889.charge_anti ha hb hp0 hp1 hLn hLm hmr
  have hcm0 : 0 ≤ OMA.S_mo_249889.charge a b p n m :=
    OMA.P_mo_249889.charge_nonneg ha hb hp0 hp1 hLn hLm
  have hr_real : (r : ℝ) ≤ (1 + 1 / (k : ℝ)) * (m : ℝ) := by
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hcast : ((k * r : ℕ) : ℝ) ≤ (((k + 1) * m : ℕ) : ℝ) := Nat.cast_le.mpr hkr
    push_cast at hcast
    have h1 : (k : ℝ) * (r : ℝ) ≤ (k : ℝ) * ((1 + 1 / (k : ℝ)) * (m : ℝ)) := by
      have : (k : ℝ) * (1 + 1 / (k : ℝ)) = (k : ℝ) + 1 := by field_simp
      nlinarith
    exact le_of_mul_le_mul_left h1 hkR
  have hfac_ge : (1 : ℝ) ≤ 1 + 1 / (k : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    linarith
  have hstep1 : F r - c ≤ (1 + 1 / (k : ℝ)) * (F m - c) := by
    have hFr : F r - c = OMA.S_mo_249889.charge a b p n r + s * (r : ℝ) := by
      dsimp [F, OMA.S_mo_249889.cost]; ring
    have hFm : F m - c = OMA.S_mo_249889.charge a b p n m + s * (m : ℝ) := by
      dsimp [F, OMA.S_mo_249889.cost]; ring
    rw [hFr, hFm]
    have hsr : s * (r : ℝ) ≤ (1 + 1 / (k : ℝ)) * (s * (m : ℝ)) := by
      calc s * (r : ℝ) ≤ s * ((1 + 1 / (k : ℝ)) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hr_real hs.le
        _ = (1 + 1 / (k : ℝ)) * (s * (m : ℝ)) := by ring
    nlinarith
  have hstep2 : F m - c ≤ F e - c := by linarith [hopt e he]
  exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
