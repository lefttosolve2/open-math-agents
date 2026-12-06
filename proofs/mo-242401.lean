import OMAStatements.S_mo_242401

/-!
# Disproof of mo-242401

Source: https://mathoverflow.net/questions/242401
Credit: @kent234535

We refute the conjectured lower bound `c₀ * M₀(F) ^ c₁ ≤ |D(F)|` at `d = 2`:
- If `c₁ ≠ 2`, rescaling `F_t(x, y) = t (x^2 + y^2)` (`t > 0`) gives `M₀(F_t) = t` and
  `|D(F_t)| = 4 t^2`, contradicting `c₀ * t ^ c₁ ≤ 4 * t ^ 2` for `t = (c₀ / 8) ^ (1 / (2 - c₁))`
  (when `c₁ < 2`) or `t = (8 / c₀) ^ (1 / (c₁ - 2))` (when `c₁ > 2`).
- If `c₁ = 2`, taking `F_k(x, y) = x^2 + k y^2` (`k ∈ ℕ`, `k ≥ 1`) gives `|D(F_k)| = 4 k`
  while `M₀(F_k) ≥ k`, contradicting `c₀ * k^2 ≤ 4 * k` for `k > 4 / c₀`.
-/

open OMA.S_mo_242401

namespace OMA.P_mo_242401

private lemma disc_two (a₀ : ℂ) (α : Fin 2 → ℂ) :
    binaryFormDisc a₀ α = a₀ ^ 2 * (α 0 - α 1) ^ 2 := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [binaryFormDisc, Fin.prod_univ_two, h0, h1]

private lemma norm_sq_int_sub_sqrt (w z : ℤ) {k : ℝ} (hk : 0 ≤ k) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖((w : ℤ) : ℂ) - ((s : ℂ) * Complex.I * (Real.sqrt k : ℂ)) * ((z : ℤ) : ℂ)‖ ^ 2 =
      (w : ℝ) ^ 2 + k * (z : ℝ) ^ 2 := by
  have hsq : ‖((w : ℤ) : ℂ) - ((s : ℂ) * Complex.I * (Real.sqrt k : ℂ)) * ((z : ℤ) : ℂ)‖ ^ 2 =
      Complex.normSq (((w : ℤ) : ℂ) - ((s : ℂ) * Complex.I * (Real.sqrt k : ℂ)) * ((z : ℤ) : ℂ)) := by
    rw [Complex.normSq_eq_norm_sq]
  rw [hsq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  rcases hs with rfl | rfl <;> ring_nf <;> rw [Real.sq_sqrt hk] <;> ring

private lemma mahler_lower_bound {t k : ℝ} (ht : 0 < t) (hk : 1 ≤ k)
    (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    t * k ≤ mahlerMeasureTransform (t : ℂ)
      ![Complex.I * (Real.sqrt k : ℂ), -Complex.I * (Real.sqrt k : ℂ)] A := by
  have hk0 : 0 ≤ k := by linarith
  have hdet : (A.1 0 0) * (A.1 1 1) - (A.1 0 1) * (A.1 1 0) ≠ 0 := by
    have hu : IsUnit A.1.det := A.det.isUnit
    rw [Matrix.det_fin_two] at hu
    exact hu.ne_zero
  have hcd : A.1 1 0 ≠ 0 ∨ A.1 1 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hdet
    simp [h.1, h.2]
  have hfactor : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      Real.sqrt k ≤ max
        ‖((A.1 0 0 : ℤ) : ℂ) - ((s : ℂ) * Complex.I * (Real.sqrt k : ℂ)) * ((A.1 1 0 : ℤ) : ℂ)‖
        ‖((A.1 0 1 : ℤ) : ℂ) - ((s : ℂ) * Complex.I * (Real.sqrt k : ℂ)) * ((A.1 1 1 : ℤ) : ℂ)‖ := by
    intro s hs
    rcases hcd with hc | hd
    · apply le_max_of_le_left
      have hc1 : (1 : ℝ) ≤ (A.1 1 0 : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ |(A.1 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
        nlinarith [sq_abs (A.1 1 0 : ℝ)]
      have hsq : k ≤ ‖((A.1 0 0 : ℤ) : ℂ) - ((s : ℂ) * Complex.I * (Real.sqrt k : ℂ)) * ((A.1 1 0 : ℤ) : ℂ)‖ ^ 2 := by
        rw [norm_sq_int_sub_sqrt _ _ hk0 s hs]
        nlinarith [sq_nonneg (A.1 0 0 : ℝ)]
      exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩
    · apply le_max_of_le_right
      have hd1 : (1 : ℝ) ≤ (A.1 1 1 : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ |(A.1 1 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hd
        nlinarith [sq_abs (A.1 1 1 : ℝ)]
      have hsq : k ≤ ‖((A.1 0 1 : ℤ) : ℂ) - ((s : ℂ) * Complex.I * (Real.sqrt k : ℂ)) * ((A.1 1 1 : ℤ) : ℂ)‖ ^ 2 := by
        rw [norm_sq_int_sub_sqrt _ _ hk0 s hs]
        nlinarith [sq_nonneg (A.1 0 1 : ℝ)]
      exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩
  have h0 := hfactor 1 (Or.inl rfl)
  have h1 := hfactor (-1) (Or.inr rfl)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul] at h0 h1
  have h1' : Real.sqrt k ≤
      max ‖((A.1 0 0 : ℤ) : ℂ) - -Complex.I * (Real.sqrt k : ℂ) * ((A.1 1 0 : ℤ) : ℂ)‖
          ‖((A.1 0 1 : ℤ) : ℂ) - -Complex.I * (Real.sqrt k : ℂ) * ((A.1 1 1 : ℤ) : ℂ)‖ := by
    simpa only [neg_mul] using h1
  have hprod : k ≤
      max ‖((A.1 0 0 : ℤ) : ℂ) - Complex.I * (Real.sqrt k : ℂ) * ((A.1 1 0 : ℤ) : ℂ)‖
          ‖((A.1 0 1 : ℤ) : ℂ) - Complex.I * (Real.sqrt k : ℂ) * ((A.1 1 1 : ℤ) : ℂ)‖ *
      max ‖((A.1 0 0 : ℤ) : ℂ) - -Complex.I * (Real.sqrt k : ℂ) * ((A.1 1 0 : ℤ) : ℂ)‖
          ‖((A.1 0 1 : ℤ) : ℂ) - -Complex.I * (Real.sqrt k : ℂ) * ((A.1 1 1 : ℤ) : ℂ)‖ := by
    calc k = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk0).symm
    _ ≤ _ := mul_le_mul h0 h1' (Real.sqrt_nonneg k) (le_trans (Real.sqrt_nonneg k) h0)
  rw [mahlerMeasureTransform, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left hprod ht.le

lemma inf_mahler_ge {t k : ℝ} (ht : 0 < t) (hk : 1 ≤ k) :
    t * k ≤ infMahlerMeasure (t : ℂ)
      ![Complex.I * (Real.sqrt k : ℂ), -Complex.I * (Real.sqrt k : ℂ)] := by
  apply le_csInf
  · exact ⟨_, 1, rfl⟩
  · rintro m ⟨A, rfl⟩
    exact mahler_lower_bound ht hk A

lemma inf_mahler_unit_eq {t : ℝ} (ht : 0 < t) :
    infMahlerMeasure (t : ℂ) ![Complex.I * (Real.sqrt 1 : ℂ), -Complex.I * (Real.sqrt 1 : ℂ)] = t := by
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro m ⟨A, rfl⟩
      exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => le_max_of_le_left (norm_nonneg _))
    · refine ⟨1, ?_⟩
      simp [mahlerMeasureTransform, Fin.prod_univ_two, Complex.norm_real, Real.norm_of_nonneg ht.le]
  · simpa using inf_mahler_ge ht (le_refl 1)

lemma disc_norm_eq {t k : ℝ} (ht : 0 < t) (hk : 0 ≤ k) :
    ‖binaryFormDisc (t : ℂ) ![Complex.I * (Real.sqrt k : ℂ), -Complex.I * (Real.sqrt k : ℂ)]‖ =
      4 * t ^ 2 * k := by
  rw [disc_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsub : Complex.I * (Real.sqrt k : ℂ) - -Complex.I * (Real.sqrt k : ℂ) =
      (2 : ℂ) * Complex.I * (Real.sqrt k : ℂ) := by ring
  rw [hsub]
  have hsq : ((2 : ℂ) * Complex.I * (Real.sqrt k : ℂ)) ^ 2 = ((-4 * k : ℝ) : ℂ) := by
    calc ((2 : ℂ) * Complex.I * (Real.sqrt k : ℂ)) ^ 2
        = 4 * Complex.I ^ 2 * ((Real.sqrt k : ℂ) ^ 2) := by ring
    _ = 4 * (-1) * ((Real.sqrt k ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    _ = ((-4 * k : ℝ) : ℂ) := by rw [Real.sq_sqrt hk]; push_cast; ring
  rw [hsq, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ht.le, Real.norm_of_nonpos (by linarith)]
  ring

lemma disc_ne_zero {t k : ℝ} (ht : 0 < t) (hk : 0 < k) :
    binaryFormDisc (t : ℂ) ![Complex.I * (Real.sqrt k : ℂ), -Complex.I * (Real.sqrt k : ℂ)] ≠ 0 := by
  intro h
  have hn := disc_norm_eq ht hk.le
  rw [h, norm_zero] at hn
  nlinarith [sq_pos_of_pos ht]

end OMA.P_mo_242401

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242401.main) := by
  intro h
  obtain ⟨c₀, c₁, hc₀, hc₁, hbound⟩ := h 2 (le_refl 2)
  rcases lt_trichotomy c₁ 2 with hlt | heq | hgt
  · let p : ℝ := 2 - c₁
    have hp : 0 < p := sub_pos.mpr hlt
    let t : ℝ := (c₀ / 8) ^ (1 / p)
    have ht : 0 < t := Real.rpow_pos_of_pos (by linarith) _
    have hb := hbound (t : ℂ) ![Complex.I * (Real.sqrt 1 : ℂ), -Complex.I * (Real.sqrt 1 : ℂ)]
      (OMA.P_mo_242401.disc_ne_zero ht one_pos)
    rw [OMA.P_mo_242401.inf_mahler_unit_eq ht, OMA.P_mo_242401.disc_norm_eq ht zero_le_one, mul_one] at hb
    have htp : t ^ p = c₀ / 8 := by
      dsimp [t]
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hp.ne', Real.rpow_one]
    have ht2 : t ^ (2 : ℝ) = t ^ c₁ * (c₀ / 8) := by
      calc t ^ (2 : ℝ) = t ^ (c₁ + p) := by dsimp [p]; ring_nf
      _ = t ^ c₁ * t ^ p := Real.rpow_add ht c₁ p
      _ = t ^ c₁ * (c₀ / 8) := by rw [htp]
    have ht2' : t ^ (2 : ℕ) = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
    rw [ht2', ht2] at hb
    have htc : 0 < t ^ c₁ := Real.rpow_pos_of_pos ht c₁
    nlinarith
  · subst heq
    obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (4 / c₀))
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := (le_max_left 1 (4 / c₀)).trans hk.le
    have hk4 : 4 / c₀ < (k : ℝ) := (le_max_right 1 (4 / c₀)).trans_lt hk
    have hk0 : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
    let α : Fin 2 → ℂ := ![Complex.I * (Real.sqrt (k : ℝ) : ℂ), -Complex.I * (Real.sqrt (k : ℝ) : ℂ)]
    have hb := hbound (1 : ℂ) α (OMA.P_mo_242401.disc_ne_zero one_pos hk0)
    have hm : (k : ℝ) ≤ infMahlerMeasure (1 : ℂ) α := by
      have h' := OMA.P_mo_242401.inf_mahler_ge one_pos hk1
      simpa only [Complex.ofReal_one, one_mul] using h'
    have hd : ‖binaryFormDisc (1 : ℂ) α‖ = 4 * (k : ℝ) := by
      have h' := OMA.P_mo_242401.disc_norm_eq one_pos hk0.le
      rw [Complex.ofReal_one] at h'
      linarith
    rw [hd] at hb
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_natCast] at hb
    have hpow : (k : ℝ) ^ 2 ≤ infMahlerMeasure (1 : ℂ) α ^ 2 := by nlinarith
    have hsq : c₀ * (k : ℝ) ^ 2 ≤ 4 * (k : ℝ) := by nlinarith
    have h4 : 4 < c₀ * (k : ℝ) := (div_lt_iff₀' hc₀).mp hk4
    nlinarith
  · let p : ℝ := c₁ - 2
    have hp : 0 < p := sub_pos.mpr hgt
    let t : ℝ := (8 / c₀) ^ (1 / p)
    have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
    have hb := hbound (t : ℂ) ![Complex.I * (Real.sqrt 1 : ℂ), -Complex.I * (Real.sqrt 1 : ℂ)]
      (OMA.P_mo_242401.disc_ne_zero ht one_pos)
    rw [OMA.P_mo_242401.inf_mahler_unit_eq ht, OMA.P_mo_242401.disc_norm_eq ht zero_le_one, mul_one] at hb
    have htp : t ^ p = 8 / c₀ := by
      dsimp [t]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
    have htc : t ^ c₁ = t ^ (2 : ℝ) * (8 / c₀) := by
      calc t ^ c₁ = t ^ ((2 : ℝ) + p) := by dsimp [p]; ring_nf
      _ = t ^ (2 : ℝ) * t ^ p := Real.rpow_add ht 2 p
      _ = t ^ (2 : ℝ) * (8 / c₀) := by rw [htp]
    have ht2 : t ^ (2 : ℕ) = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
    rw [htc, ← ht2] at hb
    have hmul : c₀ * (t ^ 2 * (8 / c₀)) = 8 * t ^ 2 := by
      field_simp
    rw [hmul] at hb
    nlinarith [sq_pos_of_pos ht]
