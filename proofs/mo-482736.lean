import OMAStatements.S_mo_482736

namespace OMA.X_mo_482736

open OMA.S_mo_482736 Filter

lemma char (a b : ℤ) : IsPisot2 a b ↔ a ≤ b ∧ b ≤ -a - 2 := by
  constructor
  · rintro ⟨x₁, x₂, h1, h2, h⟩
    have h0 := h 0
    have h1' := h 1
    have hx2 : x₂ = ((-(a : ℝ) - x₁ : ℝ) : ℂ) := by
      push_cast; linear_combination h1' - h0
    have hy : |(-(a : ℝ) - x₁)| < 1 := by
      rw [hx2, Complex.norm_real, Real.norm_eq_abs] at h2; exact h2
    have hb : (b : ℝ) = x₁ * (-(a : ℝ) - x₁) := by
      have : ((b : ℝ) : ℂ) = ((x₁ * (-(a : ℝ) - x₁) : ℝ) : ℂ) := by
        rw [hx2] at h0; push_cast at h0 ⊢; linear_combination h0
      exact_mod_cast this
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    have i1 : ((1 + a + b : ℤ) : ℝ) < 0 := by push_cast; nlinarith
    have i2 : (0 : ℝ) < ((1 - a + b : ℤ) : ℝ) := by push_cast; nlinarith
    have j1 : 1 + a + b < 0 := by exact_mod_cast i1
    have j2 : 0 < 1 - a + b := by exact_mod_cast i2
    omega
  · rintro ⟨hab, hba⟩
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (a : ℝ) ^ 2 - 4 * b := ⟨_, rfl⟩
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hba' : (b : ℝ) ≤ -a - 2 := by exact_mod_cast hba
    have ha : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
    have hDl : ((a : ℝ) + 2) ^ 2 < D := by rw [hD]; nlinarith
    have hDu : D < (2 - (a : ℝ)) ^ 2 := by rw [hD]; nlinarith
    have hD0 : 0 ≤ D := le_trans (sq_nonneg _) hDl.le
    obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = Real.sqrt D := ⟨_, rfl⟩
    have hr : r ^ 2 = D := by rw [hrdef]; exact Real.sq_sqrt hD0
    have hr0 : 0 ≤ r := by rw [hrdef]; exact Real.sqrt_nonneg D
    have hr1 : -(a : ℝ) - 2 < r := by nlinarith
    have hr2 : r < 2 - (a : ℝ) := by nlinarith
    have hr3 : 2 + (a : ℝ) < r := by nlinarith
    refine ⟨(-(a : ℝ) + r) / 2, (((-(a : ℝ) - r) / 2 : ℝ) : ℂ), by linarith, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    · intro z
      have e1 : (-(a : ℝ) + r) / 2 + (-(a : ℝ) - r) / 2 = -(a : ℝ) := by ring
      have e2 : (-(a : ℝ) + r) / 2 * ((-(a : ℝ) - r) / 2) = b := by
        linear_combination (-1 / 4 : ℝ) * hr + (-1 / 4 : ℝ) * hD
      have e1c : ((((-(a : ℝ) + r) / 2 : ℝ)) : ℂ) + (((-(a : ℝ) - r) / 2 : ℝ) : ℂ) = -(a : ℂ) := by
        exact_mod_cast e1
      have e2c : ((((-(a : ℝ) + r) / 2 : ℝ)) : ℂ) * (((-(a : ℝ) - r) / 2 : ℝ) : ℂ) = (b : ℂ) := by
        exact_mod_cast e2
      linear_combination z * e1c - e2c

noncomputable def F (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ioo (-(M : ℤ)) 0 ×ˢ Finset.Ioo (-(M : ℤ)) M).filter (fun p => p.1 ≤ p.2 ∧ p.2 ≤ -p.1 - 2)

lemma set_eq (M : ℕ) :
    {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ IsPisot2 p.1 p.2} = (F M : Set (ℤ × ℤ)) := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, char, F, Finset.coe_filter, Finset.mem_product, Finset.mem_Ioo,
    abs_lt]
  omega

lemma card_F (M : ℕ) : (F M).card = ∑ a ∈ Finset.Ioo (-(M : ℤ)) 0, (-2 * a - 1).toNat := by
  rw [F, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_Ioo] at ha
  rw [← Finset.card_filter]
  have : (Finset.Ioo (-(M : ℤ)) M).filter (fun b => a ≤ b ∧ b ≤ -a - 2) = Finset.Icc a (-a - 2) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc]; omega
  simp only at this ⊢
  rw [this, Int.card_Icc]
  congr 1; ring

lemma sum_eq (N : ℕ) : ∑ a ∈ Finset.Ioo (-((N + 1 : ℕ) : ℤ)) 0, (-2 * a - 1).toNat = N ^ 2 := by
  induction N with
  | zero =>
    apply Finset.sum_eq_zero; intro i hi; simp only [Finset.mem_Ioo] at hi; push_cast at hi; omega
  | succ N ih =>
    have : Finset.Ioo (-((N + 1 + 1 : ℕ) : ℤ)) 0 =
        insert (-((N + 1 : ℕ) : ℤ)) (Finset.Ioo (-((N + 1 : ℕ) : ℤ)) 0) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ioo]; push_cast; omega
    rw [this, Finset.sum_insert (by simp), ih]
    have : (-2 * (-((N + 1 : ℕ) : ℤ)) - 1).toNat = 2 * N + 1 := by push_cast; omega
    rw [this]; ring

lemma ncard_eq (N : ℕ) :
    Set.ncard {p : ℤ × ℤ | |p.1| < ((N + 1 : ℕ) : ℤ) ∧ |p.2| < ((N + 1 : ℕ) : ℤ) ∧
      IsPisot2 p.1 p.2} = N ^ 2 := by
  rw [set_eq, Set.ncard_coe_finset, card_F, sum_eq]

end OMA.X_mo_482736

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_482736.main := by
  show Filter.Tendsto _ _ _
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun N : ℕ => (2 * (N : ℝ) + 1)) atTop atTop := by
    apply Filter.tendsto_atTop_add_const_right
    exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have h2 := tendsto_inv_atTop_zero.comp h1
  have h3 : Tendsto (fun N : ℕ => ((1 - (2 * (N : ℝ) + 1)⁻¹) / 2) ^ 2) atTop
      (nhds (((1 - 0) / 2) ^ 2)) :=
    ((tendsto_const_nhds.sub h2).div_const 2).pow 2
  norm_num at h3
  refine h3.congr fun N => ?_
  rw [OMA.X_mo_482736.ncard_eq N]
  have e : (2 * (((N + 1 : ℕ) : ℝ)) - 1) = 2 * N + 1 := by push_cast; ring
  rw [e]
  have hx : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  have e2 : 1 - (2 * (N : ℝ) + 1)⁻¹ = 2 * N / (2 * N + 1) := by
    field_simp; ring
  rw [e2, div_div, div_pow]
  push_cast
  rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hx two_ne_zero)) (pow_ne_zero 2 hx)]
  ring
