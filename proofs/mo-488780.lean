import OMAStatements.S_mo_488780

namespace OMA_mo_488780

open OMA.S_mo_488780 Filter Topology

/-! ### Section 1: Basic properties of `cubicMap` and `metricWeight` -/

private lemma metricWeight_eq (z : ℂ) : metricWeight z = ‖z ^ 2 - 1‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold metricWeight
  simp only [sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im]
  ring

private lemma metricWeight_nonneg (z : ℂ) : 0 ≤ metricWeight z := by
  rw [metricWeight_eq]
  exact sq_nonneg _

private lemma sqrt_metricWeight_eq (z : ℂ) : Real.sqrt (metricWeight z) = ‖z ^ 2 - 1‖ := by
  rw [metricWeight_eq, Real.sqrt_sq (norm_nonneg _)]

private lemma metricWeight_eq_zero (z : ℂ) : metricWeight z = 0 ↔ z = 1 ∨ z = -1 := by
  rw [metricWeight_eq, sq_eq_zero_iff, norm_eq_zero]
  have hfac : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma cubicMap_re (z : ℂ) :
    (cubicMap z).re = z.re ^ 3 / 3 - z.re * z.im ^ 2 - z.re := by
  unfold cubicMap
  have h3 : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  rw [h3, Complex.sub_re, Complex.div_ofReal_re]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
  ring

private lemma cubicMap_im (z : ℂ) :
    (cubicMap z).im = z.im * (z.re ^ 2 - z.im ^ 2 / 3 - 1) := by
  unfold cubicMap
  have h3 : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  rw [h3, Complex.sub_im, Complex.div_ofReal_im]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
  ring

private lemma cubicMap_neg (z : ℂ) : cubicMap (-z) = -cubicMap z := by
  unfold cubicMap
  ring

private lemma cubicMap_one : cubicMap 1 = -((2 / 3 : ℝ) : ℂ) := by
  unfold cubicMap
  norm_num

private lemma cubicMap_neg_one : cubicMap (-1) = ((2 / 3 : ℝ) : ℂ) := by
  rw [cubicMap_neg, cubicMap_one, neg_neg]

private lemma cubicMap_sub_two_thirds (z : ℂ) :
    cubicMap z - ((2 / 3 : ℝ) : ℂ) = (z + 1) ^ 2 * (z - 2) / 3 := by
  unfold cubicMap
  push_cast
  ring

private lemma cubicMap_add_two_thirds (z : ℂ) :
    cubicMap z + ((2 / 3 : ℝ) : ℂ) = (z - 1) ^ 2 * (z + 2) / 3 := by
  unfold cubicMap
  push_cast
  ring

private lemma cubicMap_eq_iff (z₁ z₂ : ℂ) :
    cubicMap z₁ = cubicMap z₂ ↔ z₁ = z₂ ∨ z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 = 3 := by
  constructor
  · intro h
    have h0 : (z₁ - z₂) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 - 3) = 0 := by
      have : 3 * (cubicMap z₁ - cubicMap z₂) = (z₁ - z₂) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 - 3) := by
        unfold cubicMap; ring
      rw [← this, h, sub_self, mul_zero]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · rintro (rfl | h)
    · rfl
    · have : 3 * (cubicMap z₁ - cubicMap z₂) = (z₁ - z₂) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 - 3) := by
        unfold cubicMap; ring
      rw [h, sub_self, mul_zero] at this
      have hsub : cubicMap z₁ - cubicMap z₂ = 0 := by
        rcases mul_eq_zero.mp this with h3 | hs
        · norm_num at h3
        · exact hs
      exact sub_eq_zero.mp hsub

private lemma hasDerivAt_cubicMap (z : ℂ) : HasDerivAt cubicMap (z ^ 2 - 1) z := by
  unfold cubicMap
  have h1 : HasDerivAt (fun w : ℂ => w ^ 3) (3 * z ^ 2) z := by
    simpa [Nat.cast_ofNat] using hasDerivAt_pow 3 z
  have h2 : HasDerivAt (fun w : ℂ => w ^ 3 / 3) ((3 * z ^ 2) / 3) z := h1.div_const 3
  have h3 : HasDerivAt (fun w : ℂ => w ^ 3 / 3 - w) ((3 * z ^ 2) / 3 - 1) z :=
    h2.sub (hasDerivAt_id z)
  convert h3 using 1
  ring

private lemma continuous_cubicMap : Continuous cubicMap :=
  ((continuous_pow 3).div_const 3).sub continuous_id

private lemma cubicMap_norm_ge (z : ℂ) : ‖z‖ ^ 3 / 3 - ‖z‖ ≤ ‖cubicMap z‖ := by
  unfold cubicMap
  have h1 : ‖z ^ 3 / 3‖ - ‖z‖ ≤ ‖z ^ 3 / 3 - z‖ := norm_sub_norm_le _ _
  have h2 : ‖z ^ 3 / 3‖ = ‖z‖ ^ 3 / 3 := by
    rw [norm_div, norm_pow]
    norm_num
  linarith

/-! ### Section 2: The six closed half-plane regions `P 0 .. P 5` and `invPiece` -/

private def P : Fin 6 → Set ℂ
  | 0 => {z | z.re ≤ 0 ∧ 0 ≤ z.im ∧ 1 ≤ z.re ^ 2 - z.im ^ 2 / 3}
  | 1 => {z | z.re ≤ 0 ∧ z.im ≤ 0 ∧ 1 ≤ z.re ^ 2 - z.im ^ 2 / 3}
  | 2 => {z | 0 ≤ z.im ∧ z.re ^ 2 - z.im ^ 2 / 3 ≤ 1}
  | 3 => {z | z.im ≤ 0 ∧ z.re ^ 2 - z.im ^ 2 / 3 ≤ 1}
  | 4 => {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ 1 ≤ z.re ^ 2 - z.im ^ 2 / 3}
  | 5 => {z | 0 ≤ z.re ∧ z.im ≤ 0 ∧ 1 ≤ z.re ^ 2 - z.im ^ 2 / 3}

private def H : Fin 6 → Set ℂ
  | 0 => {w | 0 ≤ w.im}
  | 1 => {w | w.im ≤ 0}
  | 2 => {w | w.im ≤ 0}
  | 3 => {w | 0 ≤ w.im}
  | 4 => {w | 0 ≤ w.im}
  | 5 => {w | w.im ≤ 0}

private def negIdx : Fin 6 → Fin 6
  | 0 => 5
  | 1 => 4
  | 2 => 3
  | 3 => 2
  | 4 => 1
  | 5 => 0

private lemma isClosed_P (k : Fin 6) : IsClosed (P k) := by
  have hre : Continuous (fun z : ℂ => z.re) := Complex.continuous_re
  have him : Continuous (fun z : ℂ => z.im) := Complex.continuous_im
  have hhyp : Continuous (fun z : ℂ => z.re ^ 2 - z.im ^ 2 / 3) :=
    (hre.pow 2).sub ((him.pow 2).div_const 3)
  fin_cases k <;> simp only [P]
  · exact (isClosed_le hre continuous_const).inter
      ((isClosed_le continuous_const him).inter (isClosed_le continuous_const hhyp))
  · exact (isClosed_le hre continuous_const).inter
      ((isClosed_le him continuous_const).inter (isClosed_le continuous_const hhyp))
  · exact (isClosed_le continuous_const him).inter (isClosed_le hhyp continuous_const)
  · exact (isClosed_le him continuous_const).inter (isClosed_le hhyp continuous_const)
  · exact (isClosed_le continuous_const hre).inter
      ((isClosed_le continuous_const him).inter (isClosed_le continuous_const hhyp))
  · exact (isClosed_le continuous_const hre).inter
      ((isClosed_le him continuous_const).inter (isClosed_le continuous_const hhyp))

private lemma mem_P_pieceIdx (z : ℂ) : z ∈ P (pieceIdx z) := by
  unfold pieceIdx
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨h2, le_of_lt h1⟩
  · exact ⟨le_of_not_ge h2, le_of_lt h1⟩
  · exact ⟨h3, h4, le_of_not_gt h1⟩
  · exact ⟨h3, le_of_not_ge h4, le_of_not_gt h1⟩
  · exact ⟨le_of_not_ge h3, h5, le_of_not_gt h1⟩
  · exact ⟨le_of_not_ge h3, le_of_not_ge h5, le_of_not_gt h1⟩

private lemma fin6_eq (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

private lemma fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma neg_mem_P_iff (k : Fin 6) (z : ℂ) : -z ∈ P (negIdx k) ↔ z ∈ P k := by
  fin_cases k <;> simp only [P, negIdx, Set.mem_ofPred_eq, Complex.neg_re, Complex.neg_im,
    neg_sq, neg_nonneg, neg_nonpos]

private lemma cubicMap_mem_H (k : Fin 6) {z : ℂ} (hz : z ∈ P k) : cubicMap z ∈ H k := by
  fin_cases k <;> simp only [P, H, Set.mem_ofPred_eq] at hz ⊢ <;> rw [cubicMap_im]
  · exact mul_nonneg hz.2.1 (by linarith [hz.2.2])
  · exact mul_nonpos_of_nonpos_of_nonneg hz.2.1 (by linarith [hz.2.2])
  · exact mul_nonpos_of_nonneg_of_nonpos hz.1 (by linarith [hz.2])
  · exact mul_nonneg_of_nonpos_of_nonpos hz.1 (by linarith [hz.2])
  · exact mul_nonneg hz.2.1 (by linarith [hz.2.2])
  · exact mul_nonpos_of_nonpos_of_nonneg hz.2.1 (by linarith [hz.2.2])

private lemma neg_one_mem_P0 : (-1 : ℂ) ∈ P 0 := by simp [P]
private lemma neg_one_mem_P1 : (-1 : ℂ) ∈ P 1 := by simp [P]
private lemma neg_one_mem_P2 : (-1 : ℂ) ∈ P 2 := by simp [P]
private lemma neg_one_mem_P3 : (-1 : ℂ) ∈ P 3 := by simp [P]
private lemma one_mem_P2 : (1 : ℂ) ∈ P 2 := by simp [P]
private lemma one_mem_P3 : (1 : ℂ) ∈ P 3 := by simp [P]
private lemma one_mem_P4 : (1 : ℂ) ∈ P 4 := by simp [P]
private lemma one_mem_P5 : (1 : ℂ) ∈ P 5 := by simp [P]

private lemma cubicMap_injOn_P (k : Fin 6) : Set.InjOn cubicMap (P k) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  rcases (cubicMap_eq_iff z₁ z₂).mp hEq with h | hquad
  · exact h
  · have hre : z₁.re ^ 2 + z₁.re * z₂.re + z₂.re ^ 2 -
        (z₁.im ^ 2 + z₁.im * z₂.im + z₂.im ^ 2) = 3 := by
      have := congr_arg Complex.re hquad
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.re_ofNat] at this
      linarith
    have him : (2 * z₁.re + z₂.re) * z₁.im + (z₁.re + 2 * z₂.re) * z₂.im = 0 := by
      have := congr_arg Complex.im hquad
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.im_ofNat] at this
      linarith
    have hle_neg1 : ∀ {x y : ℝ}, x ≤ 0 → 1 ≤ x ^ 2 - y ^ 2 / 3 → x ≤ -1 := fun {x y} hx hh => by
      nlinarith only [hx, hh, sq_nonneg y]
    have hge_one : ∀ {x y : ℝ}, 0 ≤ x → 1 ≤ x ^ 2 - y ^ 2 / 3 → 1 ≤ x := fun {x y} hx hh => by
      nlinarith only [hx, hh, sq_nonneg y]
    have hxy : z₁.re = z₂.re ∧ z₁.im = z₂.im := by
      rcases fin6_eq k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [P, Set.mem_ofPred_eq] at hz₁ hz₂
      · have hx1 := hle_neg1 hz₁.1 hz₁.2.2
        have hx2 := hle_neg1 hz₂.1 hz₂.2.2
        have ht1 : (2 * z₁.re + z₂.re) * z₁.im ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hz₁.2.1
        have ht2 : (z₁.re + 2 * z₂.re) * z₂.im ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hz₂.2.1
        have hy1 : z₁.im = 0 := by nlinarith only [him, ht1, ht2, hx1, hx2, hz₁.2.1]
        have hy2 : z₂.im = 0 := by nlinarith only [him, ht1, ht2, hx1, hx2, hz₂.2.1]
        exact ⟨by nlinarith only [hre, hx1, hx2, hy1, hy2], by linarith⟩
      · have hx1 := hle_neg1 hz₁.1 hz₁.2.2
        have hx2 := hle_neg1 hz₂.1 hz₂.2.2
        have ht1 : 0 ≤ (2 * z₁.re + z₂.re) * z₁.im :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) hz₁.2.1
        have ht2 : 0 ≤ (z₁.re + 2 * z₂.re) * z₂.im :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) hz₂.2.1
        have hy1 : z₁.im = 0 := by nlinarith only [him, ht1, ht2, hx1, hx2, hz₁.2.1]
        have hy2 : z₂.im = 0 := by nlinarith only [him, ht1, ht2, hx1, hx2, hz₂.2.1]
        exact ⟨by nlinarith only [hre, hx1, hx2, hy1, hy2], by linarith⟩
      · have hsq : z₁.re ^ 2 + z₁.re * z₂.re + z₂.re ^ 2 ≤ 3 / 2 * (z₁.re ^ 2 + z₂.re ^ 2) := by
          nlinarith only [sq_nonneg (z₁.re - z₂.re)]
        have hysum : z₁.im ^ 2 / 2 + z₁.im * z₂.im + z₂.im ^ 2 / 2 ≤ 0 := by
          linarith [hre, hsq, hz₁.2, hz₂.2]
        have hy1 : z₁.im = 0 := by nlinarith only [hysum, hz₁.1, hz₂.1]
        have hy2 : z₂.im = 0 := by nlinarith only [hysum, hz₁.1, hz₂.1]
        exact ⟨by nlinarith only [hre, hz₁.2, hz₂.2, hy1, hy2, sq_nonneg (z₁.re - z₂.re)],
          by linarith⟩
      · have hsq : z₁.re ^ 2 + z₁.re * z₂.re + z₂.re ^ 2 ≤ 3 / 2 * (z₁.re ^ 2 + z₂.re ^ 2) := by
          nlinarith only [sq_nonneg (z₁.re - z₂.re)]
        have hysum : z₁.im ^ 2 / 2 + z₁.im * z₂.im + z₂.im ^ 2 / 2 ≤ 0 := by
          linarith [hre, hsq, hz₁.2, hz₂.2]
        have hy1 : z₁.im = 0 := by nlinarith only [hysum, hz₁.1, hz₂.1]
        have hy2 : z₂.im = 0 := by nlinarith only [hysum, hz₁.1, hz₂.1]
        exact ⟨by nlinarith only [hre, hz₁.2, hz₂.2, hy1, hy2, sq_nonneg (z₁.re - z₂.re)],
          by linarith⟩
      · have hx1 := hge_one hz₁.1 hz₁.2.2
        have hx2 := hge_one hz₂.1 hz₂.2.2
        have ht1 : 0 ≤ (2 * z₁.re + z₂.re) * z₁.im := mul_nonneg (by linarith) hz₁.2.1
        have ht2 : 0 ≤ (z₁.re + 2 * z₂.re) * z₂.im := mul_nonneg (by linarith) hz₂.2.1
        have hy1 : z₁.im = 0 := by nlinarith only [him, ht1, ht2, hx1, hx2, hz₁.2.1]
        have hy2 : z₂.im = 0 := by nlinarith only [him, ht1, ht2, hx1, hx2, hz₂.2.1]
        exact ⟨by nlinarith only [hre, hx1, hx2, hy1, hy2], by linarith⟩
      · have hx1 := hge_one hz₁.1 hz₁.2.2
        have hx2 := hge_one hz₂.1 hz₂.2.2
        have ht1 : (2 * z₁.re + z₂.re) * z₁.im ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hz₁.2.1
        have ht2 : (z₁.re + 2 * z₂.re) * z₂.im ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hz₂.2.1
        have hy1 : z₁.im = 0 := by nlinarith only [him, ht1, ht2, hx1, hx2, hz₁.2.1]
        have hy2 : z₂.im = 0 := by nlinarith only [him, ht1, ht2, hx1, hx2, hz₂.2.1]
        exact ⟨by nlinarith only [hre, hx1, hx2, hy1, hy2], by linarith⟩
    exact Complex.ext hxy.1 hxy.2

/-- Real surjectivity helpers for `cubicMap` on the real axis and hyperbola branches. -/
private lemma exists_real_cubic_le (r : ℝ) (hr : r ≤ 2 / 3) :
    ∃ x : ℝ, x ≤ -1 ∧ x ^ 3 / 3 - x = r := by
  have hcont : Continuous (fun x : ℝ => x ^ 3 / 3 - x) :=
    ((continuous_pow 3).div_const 3).sub continuous_id
  let M : ℝ := min (-3) (r - 2)
  have hMle : M ≤ -1 := le_trans (min_le_left _ _) (by norm_num)
  have hMval : M ^ 3 / 3 - M ≤ r := by
    have hM3 : M ≤ -3 := min_le_left _ _
    have hMr : M ≤ r - 2 := min_le_right _ _
    have hMsq : 9 ≤ M ^ 2 := by nlinarith
    nlinarith
  have h1val : ((-1 : ℝ) ^ 3 / 3 - (-1 : ℝ)) = 2 / 3 := by norm_num
  have hmem : r ∈ Set.Icc (M ^ 3 / 3 - M) ((-1 : ℝ) ^ 3 / 3 - (-1 : ℝ)) := ⟨hMval, by linarith⟩
  obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc hMle hcont.continuousOn hmem
  exact ⟨x, hxIcc.2, hxeq⟩

private lemma exists_real_cubic_Icc (r : ℝ) (hr1 : -(2 / 3) ≤ r) (hr2 : r ≤ 2 / 3) :
    ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ x ^ 3 / 3 - x = r := by
  have hcont : Continuous (fun x : ℝ => -(x ^ 3 / 3 - x)) :=
    (((continuous_pow 3).div_const 3).sub continuous_id).neg
  have hmem : -r ∈ Set.Icc (-((-1 : ℝ) ^ 3 / 3 - (-1 : ℝ))) (-((1 : ℝ) ^ 3 / 3 - (1 : ℝ))) := by
    constructor <;> norm_num <;> linarith
  obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    hcont.continuousOn hmem
  exact ⟨x, hxIcc.1, hxIcc.2, by linarith⟩

private lemma exists_hyp_left_ge (r : ℝ) (hr : 2 / 3 ≤ r) :
    ∃ x : ℝ, x ≤ -1 ∧ x * (2 - 8 / 3 * x ^ 2) = r := by
  have hcont : Continuous (fun x : ℝ => -(x * (2 - 8 / 3 * x ^ 2))) :=
    (continuous_id.mul (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).neg
  let M : ℝ := min (-2) (-r - 2)
  have hMle : M ≤ -1 := le_trans (min_le_left _ _) (by norm_num)
  have hMval : r ≤ M * (2 - 8 / 3 * M ^ 2) := by
    have hM2 : M ≤ -2 := min_le_left _ _
    have hMr : M ≤ -r - 2 := min_le_right _ _
    have hMsq : 4 ≤ M ^ 2 := by nlinarith
    nlinarith
  have hmem : -r ∈ Set.Icc (-(M * (2 - 8 / 3 * M ^ 2))) (-((-1 : ℝ) * (2 - 8 / 3 * (-1 : ℝ) ^ 2)))
    := by
    constructor <;> norm_num <;> linarith
  obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc hMle hcont.continuousOn hmem
  exact ⟨x, hxIcc.2, by linarith⟩

open Classical Polynomial in
/-- Every `w` with `0 < w.im` has three distinct roots of `cubicMap z = w`, one in each of
`P 0`, `P 3`, `P 4`. -/
private lemma cubicMap_surj_pos_im (w : ℂ) (hw : 0 < w.im) :
    (∃ z ∈ P 0, cubicMap z = w) ∧ (∃ z ∈ P 3, cubicMap z = w) ∧ (∃ z ∈ P 4, cubicMap z = w) := by
  let p : ℂ[X] := X ^ 3 - C 3 * X - C (3 * w)
  have hdeg : p.natDegree = 3 := by
    have h1 : (X ^ 3 - C (3 : ℂ) * X : ℂ[X]).natDegree = 3 := by
      have : (X ^ 3 : ℂ[X]).natDegree = 3 := natDegree_X_pow 3
      have hlt : (C (3 : ℂ) * X : ℂ[X]).natDegree < (X ^ 3 : ℂ[X]).natDegree := by
        rw [this, natDegree_C_mul (by norm_num : (3 : ℂ) ≠ 0), natDegree_X]; norm_num
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, this]
    have hlt2 : (C (3 * w) : ℂ[X]).natDegree < (X ^ 3 - C (3 : ℂ) * X : ℂ[X]).natDegree := by
      rw [h1, natDegree_C]; norm_num
    rw [show p = (X ^ 3 - C (3 : ℂ) * X) - C (3 * w) from rfl,
      natDegree_sub_eq_left_of_natDegree_lt hlt2, h1]
  have hlead : p.leadingCoeff = 1 := by
    have h1 : (X ^ 3 - C (3 : ℂ) * X : ℂ[X]).Monic := by
      apply Monic.sub_of_left (monic_X_pow 3)
      rw [degree_C_mul (by norm_num : (3 : ℂ) ≠ 0), degree_X, degree_X_pow]
      norm_cast
    have h2 : p.Monic := by
      apply Monic.sub_of_left h1
      have hd1 : (X ^ 3 - C (3 : ℂ) * X : ℂ[X]).degree = 3 := by
        rw [Polynomial.degree_eq_natDegree h1.ne_zero]
        have hlt : (C (3 : ℂ) * X : ℂ[X]).natDegree < (X ^ 3 : ℂ[X]).natDegree := by
          rw [natDegree_X_pow, natDegree_C_mul (by norm_num : (3 : ℂ) ≠ 0), natDegree_X]; norm_num
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]; rfl
      rw [hd1]
      exact lt_of_le_of_lt degree_C_le (by norm_cast)
    exact h2
  have hcard : p.roots.card = 3 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hroot_eq : ∀ z ∈ p.roots, cubicMap z = w := by
    intro z hz
    have hev : p.eval z = 0 := (mem_roots (by intro hp0; rw [hp0] at hdeg; simp at hdeg)).mp hz
    simp only [p, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hev
    unfold cubicMap
    linear_combination hev / 3
  have hnodup : p.roots.Nodup := by
    apply Polynomial.nodup_roots
    show IsCoprime p p.derivative
    have hderiv : p.derivative = C 3 * (X ^ 2 - 1) := by
      simp only [p, derivative_sub, derivative_pow, derivative_X, derivative_mul, derivative_C,
        zero_add, zero_mul, Nat.cast_ofNat]
      norm_num
      ring
    have hdisc : (9 * w ^ 2 - 4 : ℂ) ≠ 0 := by
      intro h0
      have hfac : (3 * w - 2) * (3 * w + 2) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with h | h
      · have := congr_arg Complex.im h; simp at this; linarith
      · have := congr_arg Complex.im h; simp at this; linarith
    refine ⟨C (9 * w ^ 2 - 4)⁻¹ * (C 2 * X - C (3 * w)),
      C (9 * w ^ 2 - 4)⁻¹ * (C (4 / 3 : ℂ) - C (1 / 3 : ℂ) * X * (C 2 * X - C (3 * w))), ?_⟩
    rw [hderiv]
    have hcomb : (C 2 * X - C (3 * w)) * p +
        (C (4 / 3 : ℂ) - C (1 / 3 : ℂ) * X * (C 2 * X - C (3 * w))) * (C 3 * (X ^ 2 - 1)) =
        C (9 * w ^ 2 - 4) := by
      dsimp [p]
      have h1 : (C (4 / 3 : ℂ) : ℂ[X]) * C 3 = C 4 := by rw [← C_mul]; norm_num
      have h2 : (C (1 / 3 : ℂ) : ℂ[X]) * C 3 = 1 := by rw [← C_mul]; norm_num
      have h3 : C (9 * w ^ 2 - 4 : ℂ) = C (3 * w) * C (3 * w) - C 4 := by
        rw [← C_mul, ← C_sub]; congr 1; ring
      have h4 : (C 2 : ℂ[X]) * C 2 = C 4 := by rw [← C_mul]; norm_num
      rw [h3]
      calc (C 2 * X - C (3 * w)) * (X ^ 3 - C 3 * X - C (3 * w)) +
            (C (4 / 3 : ℂ) - C (1 / 3 : ℂ) * X * (C 2 * X - C (3 * w))) * (C 3 * (X ^ 2 - 1))
          = (C 2 * X - C (3 * w)) * (X ^ 3 - C 3 * X - C (3 * w)) +
            (C (4 / 3 : ℂ) * C 3) * (X ^ 2 - 1) -
            (C (1 / 3 : ℂ) * C 3) * X * (C 2 * X - C (3 * w)) * (X ^ 2 - 1) := by ring
        _ = (C 2 * X - C (3 * w)) * (X ^ 3 - C 3 * X - C (3 * w)) +
            C 4 * (X ^ 2 - 1) - X * (C 2 * X - C (3 * w)) * (X ^ 2 - 1) := by rw [h1, h2, one_mul]
        _ = (C 4 - C 2 * C 2) * X ^ 2 + C (3 * w) * C (3 * w) - C 4 := by
            have h23 : (C 2 : ℂ[X]) * C 3 = C 2 + C 4 := by rw [← C_mul, ← C_add]; norm_num
            have h32 : (C 3 : ℂ[X]) = C 2 + 1 := by rw [← C_1, ← C_add]; norm_num
            rw [h32]; ring
        _ = C (3 * w) * C (3 * w) - C 4 := by rw [h4, sub_self, zero_mul, zero_add]
    calc C (9 * w ^ 2 - 4)⁻¹ * (C 2 * X - C (3 * w)) * p +
          C (9 * w ^ 2 - 4)⁻¹ * (C (4 / 3 : ℂ) - C (1 / 3 : ℂ) * X * (C 2 * X - C (3 * w))) *
            (C 3 * (X ^ 2 - 1))
        = C (9 * w ^ 2 - 4)⁻¹ * ((C 2 * X - C (3 * w)) * p +
            (C (4 / 3 : ℂ) - C (1 / 3 : ℂ) * X * (C 2 * X - C (3 * w))) * (C 3 * (X ^ 2 - 1))) := by
          ring
      _ = C (9 * w ^ 2 - 4)⁻¹ * C (9 * w ^ 2 - 4) := by rw [hcomb]
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hdisc, C_1]
  have hmem034 : ∀ z ∈ p.roots, z ∈ P 0 ∨ z ∈ P 3 ∨ z ∈ P 4 := by
    intro z hz
    have him : 0 < z.im * (z.re ^ 2 - z.im ^ 2 / 3 - 1) := by
      rw [← cubicMap_im, hroot_eq z hz]; exact hw
    by_cases hy : 0 < z.im
    · have hhyp : 1 < z.re ^ 2 - z.im ^ 2 / 3 := by nlinarith
      by_cases hx : z.re ≤ 0
      · exact Or.inl ⟨hx, le_of_lt hy, le_of_lt hhyp⟩
      · exact Or.inr (Or.inr ⟨le_of_not_ge hx, le_of_lt hy, le_of_lt hhyp⟩)
    · have hy' : z.im < 0 := by
        rcases lt_or_eq_of_le (le_of_not_gt hy) with hlt | heq
        · exact hlt
        · rw [heq, zero_mul] at him; exact absurd him (lt_irrefl 0)
      have hhyp : z.re ^ 2 - z.im ^ 2 / 3 < 1 := by nlinarith
      exact Or.inr (Or.inl ⟨le_of_lt hy', le_of_lt hhyp⟩)
  -- Convert `p.roots` to a Finset of cardinality 3 and apply pigeonhole
  let S : Finset ℂ := p.roots.toFinset
  have hScard : S.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  have hsub_card : ∀ k : Fin 6, (S.filter (· ∈ P k)).card ≤ 1 := by
    intro k
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, S, Multiset.mem_toFinset] at ha hb
    exact cubicMap_injOn_P k ha.2 hb.2 ((hroot_eq a ha.1).trans (hroot_eq b hb.1).symm)
  have hcov : S ⊆ (S.filter (· ∈ P 0)) ∪ ((S.filter (· ∈ P 3)) ∪ (S.filter (· ∈ P 4))) := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases hmem034 z (Multiset.mem_toFinset.mp hz) with h0 | h3 | h4
    · exact Or.inl ⟨hz, h0⟩
    · exact Or.inr (Or.inl ⟨hz, h3⟩)
    · exact Or.inr (Or.inr ⟨hz, h4⟩)
  have hle : 3 ≤ (S.filter (· ∈ P 0)).card + (S.filter (· ∈ P 3)).card +
      (S.filter (· ∈ P 4)).card := by
    calc 3 = S.card := hScard.symm
      _ ≤ ((S.filter (· ∈ P 0)) ∪ ((S.filter (· ∈ P 3)) ∪ (S.filter (· ∈ P 4)))).card :=
          Finset.card_le_card hcov
      _ ≤ (S.filter (· ∈ P 0)).card + ((S.filter (· ∈ P 3)) ∪ (S.filter (· ∈ P 4))).card :=
          Finset.card_union_le _ _
      _ ≤ (S.filter (· ∈ P 0)).card + ((S.filter (· ∈ P 3)).card + (S.filter (· ∈ P 4)).card) :=
          add_le_add le_rfl (Finset.card_union_le _ _)
      _ = _ := by ring
  have hc0 : 0 < (S.filter (· ∈ P 0)).card := by have := hsub_card 3; have := hsub_card 4; omega
  have hc3 : 0 < (S.filter (· ∈ P 3)).card := by have := hsub_card 0; have := hsub_card 4; omega
  have hc4 : 0 < (S.filter (· ∈ P 4)).card := by have := hsub_card 0; have := hsub_card 3; omega
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hc0
  obtain ⟨z3, hz3⟩ := Finset.card_pos.mp hc3
  obtain ⟨z4, hz4⟩ := Finset.card_pos.mp hc4
  simp only [Finset.mem_filter, S, Multiset.mem_toFinset] at hz0 hz3 hz4
  exact ⟨⟨z0, hz0.2, hroot_eq z0 hz0.1⟩, ⟨z3, hz3.2, hroot_eq z3 hz3.1⟩,
    ⟨z4, hz4.2, hroot_eq z4 hz4.1⟩⟩

private lemma cubicMap_surj_real_P0 (r : ℝ) : ∃ z ∈ P 0, cubicMap z = (r : ℂ) := by
  by_cases hr : r ≤ 2 / 3
  · obtain ⟨x, hx, hxeq⟩ := exists_real_cubic_le r hr
    refine ⟨(x : ℂ), ?_, ?_⟩
    · simp only [P, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by linarith, le_rfl, by nlinarith⟩
    · apply Complex.ext
      · rw [cubicMap_re]; simp only [Complex.ofReal_re, Complex.ofReal_im]; linarith
      · rw [cubicMap_im]; simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul]
  · obtain ⟨x, hx, hxeq⟩ := exists_hyp_left_ge r (le_of_not_ge hr)
    let y : ℝ := Real.sqrt (3 * (x ^ 2 - 1))
    have hy2 : y ^ 2 = 3 * (x ^ 2 - 1) := Real.sq_sqrt (by nlinarith)
    refine ⟨⟨x, y⟩, ?_, ?_⟩
    · simp only [P, Set.mem_ofPred_eq]
      exact ⟨by linarith, Real.sqrt_nonneg _, by linarith⟩
    · apply Complex.ext
      · rw [cubicMap_re]; simp only [Complex.ofReal_re]; nlinarith
      · rw [cubicMap_im]; simp only [Complex.ofReal_im]; rw [hy2]; ring

private lemma cubicMap_surj_real_P3 (r : ℝ) : ∃ z ∈ P 3, cubicMap z = (r : ℂ) := by
  by_cases hr1 : r ≤ -(2 / 3)
  · obtain ⟨x, hx, hxeq⟩ := exists_hyp_left_ge (-r) (by linarith)
    let y : ℝ := -Real.sqrt (3 * (x ^ 2 - 1))
    have hy2 : y ^ 2 = 3 * (x ^ 2 - 1) := by
      dsimp [y]; rw [neg_sq, Real.sq_sqrt (by nlinarith)]
    refine ⟨⟨-x, y⟩, ?_, ?_⟩
    · simp only [P, Set.mem_ofPred_eq]
      exact ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), by nlinarith⟩
    · apply Complex.ext
      · rw [cubicMap_re]; simp only [Complex.ofReal_re]; nlinarith
      · rw [cubicMap_im]; simp only [Complex.ofReal_im]; rw [hy2]; ring
  · by_cases hr2 : r ≤ 2 / 3
    · obtain ⟨x, hx1, hx2, hxeq⟩ := exists_real_cubic_Icc r (le_of_not_ge hr1) hr2
      refine ⟨(x : ℂ), ?_, ?_⟩
      · simp only [P, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨le_rfl, by nlinarith⟩
      · apply Complex.ext
        · rw [cubicMap_re]; simp only [Complex.ofReal_re, Complex.ofReal_im]; linarith
        · rw [cubicMap_im]; simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul]
    · obtain ⟨x, hx, hxeq⟩ := exists_hyp_left_ge r (le_of_not_ge hr2)
      let y : ℝ := -Real.sqrt (3 * (x ^ 2 - 1))
      have hy2 : y ^ 2 = 3 * (x ^ 2 - 1) := by
        dsimp [y]; rw [neg_sq, Real.sq_sqrt (by nlinarith)]
      refine ⟨⟨x, y⟩, ?_, ?_⟩
      · simp only [P, Set.mem_ofPred_eq]
        exact ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), by linarith⟩
      · apply Complex.ext
        · rw [cubicMap_re]; simp only [Complex.ofReal_re]; nlinarith
        · rw [cubicMap_im]; simp only [Complex.ofReal_im]; rw [hy2]; ring

private lemma cubicMap_surj_real_P4 (r : ℝ) : ∃ z ∈ P 4, cubicMap z = (r : ℂ) := by
  by_cases hr : -(2 / 3) ≤ r
  · obtain ⟨x, hx, hxeq⟩ := exists_real_cubic_le (-r) (by linarith)
    refine ⟨((-x : ℝ) : ℂ), ?_, ?_⟩
    · simp only [P, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by linarith, le_rfl, by nlinarith⟩
    · apply Complex.ext
      · rw [cubicMap_re]; simp only [Complex.ofReal_re, Complex.ofReal_im]; nlinarith
      · rw [cubicMap_im]; simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul]
  · obtain ⟨x, hx, hxeq⟩ := exists_hyp_left_ge (-r) (by linarith)
    let y : ℝ := Real.sqrt (3 * (x ^ 2 - 1))
    have hy2 : y ^ 2 = 3 * (x ^ 2 - 1) := Real.sq_sqrt (by nlinarith)
    refine ⟨⟨-x, y⟩, ?_, ?_⟩
    · simp only [P, Set.mem_ofPred_eq]
      exact ⟨by linarith, Real.sqrt_nonneg _, by nlinarith⟩
    · apply Complex.ext
      · rw [cubicMap_re]; simp only [Complex.ofReal_re]; nlinarith
      · rw [cubicMap_im]; simp only [Complex.ofReal_im]; rw [hy2]; ring

private lemma cubicMap_surjOn_P (k : Fin 6) : Set.SurjOn cubicMap (P k) (H k) := by
  intro w hw
  have hpos : ∀ w : ℂ, 0 ≤ w.im →
      (∃ z ∈ P 0, cubicMap z = w) ∧ (∃ z ∈ P 3, cubicMap z = w) ∧ (∃ z ∈ P 4, cubicMap z = w) := by
    intro u hu
    rcases lt_or_eq_of_le hu with hlt | heq
    · exact cubicMap_surj_pos_im u hlt
    · have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simp [heq])
      rw [hu_eq]
      exact ⟨cubicMap_surj_real_P0 u.re, cubicMap_surj_real_P3 u.re, cubicMap_surj_real_P4 u.re⟩
  fin_cases k
  · exact (hpos w hw).1
  · obtain ⟨z, hz, hfz⟩ := (hpos (-w) (by simp only [H, Set.mem_ofPred_eq] at hw; simp [hw])).2.2
    exact ⟨-z, (neg_mem_P_iff 4 z).mpr hz, by rw [cubicMap_neg, hfz, neg_neg]⟩
  · obtain ⟨z, hz, hfz⟩ := (hpos (-w) (by simp only [H, Set.mem_ofPred_eq] at hw; simp [hw])).2.1
    exact ⟨-z, (neg_mem_P_iff 3 z).mpr hz, by rw [cubicMap_neg, hfz, neg_neg]⟩
  · exact (hpos w hw).2.1
  · exact (hpos w hw).2.2
  · obtain ⟨z, hz, hfz⟩ := (hpos (-w) (by simp only [H, Set.mem_ofPred_eq] at hw; simp [hw])).1
    exact ⟨-z, (neg_mem_P_iff 0 z).mpr hz, by rw [cubicMap_neg, hfz, neg_neg]⟩

open Classical in
private noncomputable def invPiece (k : Fin 6) (w : ℂ) : ℂ :=
  if hw : w ∈ H k then (cubicMap_surjOn_P k hw).choose else 0

private lemma invPiece_mem (k : Fin 6) {w : ℂ} (hw : w ∈ H k) : invPiece k w ∈ P k := by
  unfold invPiece
  rw [dif_pos hw]
  exact (cubicMap_surjOn_P k hw).choose_spec.1

private lemma cubicMap_invPiece (k : Fin 6) {w : ℂ} (hw : w ∈ H k) :
    cubicMap (invPiece k w) = w := by
  unfold invPiece
  rw [dif_pos hw]
  exact (cubicMap_surjOn_P k hw).choose_spec.2

private lemma invPiece_cubicMap (k : Fin 6) {z : ℂ} (hz : z ∈ P k) :
    invPiece k (cubicMap z) = z := by
  have hw : cubicMap z ∈ H k := cubicMap_mem_H k hz
  exact cubicMap_injOn_P k (invPiece_mem k hw) hz (cubicMap_invPiece k hw)

private lemma continuousOn_invPiece (k : Fin 6) : ContinuousOn (invPiece k) (H k) := by
  rw [Metric.continuousOn_iff]
  intro w hw ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ w' ∈ H k, dist w' w < 1 / (n + 1 : ℝ) ∧
      ε ≤ dist (invPiece k w') (invPiece k w) := fun n =>
    hnot (1 / (n + 1 : ℝ)) (by positivity)
  choose wn hwn_mem hwn_dist hwn_far using hseq
  have hwn_tend : Tendsto wn atTop (𝓝 w) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨N, fun n hn => (hwn_dist n).trans_le (le_trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN.le)⟩
  let zn : ℕ → ℂ := fun n => invPiece k (wn n)
  -- `zn` is bounded because `cubicMap (zn n) = wn n` is bounded
  have hbdd : ∃ R : ℝ, ∀ n, zn n ∈ Metric.closedBall (0 : ℂ) R := by
    refine ⟨max 3 (3 * (‖w‖ + 2)), fun n => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hw_le : ‖wn n‖ ≤ ‖w‖ + 1 := by
      have h1 : dist (wn n) w < 1 := (hwn_dist n).trans_le (by
        rw [div_le_one (by positivity)]; linarith)
      rw [dist_eq_norm] at h1
      have := norm_sub_norm_le (wn n) w
      linarith
    have hcg : ‖zn n‖ ^ 3 / 3 - ‖zn n‖ ≤ ‖wn n‖ := by
      have := cubicMap_norm_ge (zn n)
      rwa [cubicMap_invPiece k (hwn_mem n)] at this
    by_contra hgt
    push Not at hgt
    have hgt3 : 3 < ‖zn n‖ := lt_of_le_of_lt (le_max_left _ _) hgt
    have hgtw : 3 * (‖w‖ + 2) < ‖zn n‖ := lt_of_le_of_lt (le_max_right _ _) hgt
    have hsq : 9 < ‖zn n‖ ^ 2 := by nlinarith
    have hcub : 2 * ‖zn n‖ ≤ ‖zn n‖ ^ 3 / 3 - ‖zn n‖ := by nlinarith
    linarith
  obtain ⟨R, hR⟩ := hbdd
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R ∩ P k) :=
    (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_P k)
  obtain ⟨zstar, hzstar_mem, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq fun n => ⟨hR n, invPiece_mem k (hwn_mem n)⟩
  have hfz : cubicMap zstar = w := by
    have h1 : Tendsto (fun n => cubicMap (zn (φ n))) atTop (𝓝 (cubicMap zstar)) :=
      (continuous_cubicMap.tendsto zstar).comp hφ_tend
    have h2 : (fun n => cubicMap (zn (φ n))) = fun n => wn (φ n) :=
      funext fun n => cubicMap_invPiece k (hwn_mem (φ n))
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hwn_tend.comp hφ_mono.tendsto_atTop)
  have hz_eq : zstar = invPiece k w :=
    cubicMap_injOn_P k hzstar_mem.2 (invPiece_mem k hw) (hfz.trans (cubicMap_invPiece k hw).symm)
  rw [hz_eq] at hφ_tend
  have hlt := (Metric.tendsto_atTop.mp hφ_tend ε hε)
  obtain ⟨N, hN⟩ := hlt
  exact not_lt_of_ge (hwn_far (φ N)) (hN N le_rfl)

/-! ### Section 3: Algebraic `4π`-cone metric, boundary consistency, and triangle inequality -/

private lemma realCrossing_comm (w₁ w₂ : ℂ) : realCrossing w₁ w₂ = realCrossing w₂ w₁ := by
  unfold realCrossing
  by_cases h : w₂.im - w₁.im = 0
  · have h' : w₁.im - w₂.im = 0 := by linarith
    rw [h, h', div_zero, div_zero]
  · have h' : w₁.im - w₂.im ≠ 0 := fun he => h (by linarith)
    field_simp [h, h']
    ring

private lemma realCrossing_neg (w₁ w₂ : ℂ) : realCrossing (-w₁) (-w₂) = -realCrossing w₁ w₂ := by
  unfold realCrossing
  simp only [Complex.neg_re, Complex.neg_im]
  by_cases h : w₂.im - w₁.im = 0
  · have h' : -w₂.im - -w₁.im = 0 := by linarith
    rw [h, h', div_zero, div_zero, neg_zero]
  · have h' : -w₂.im - -w₁.im ≠ 0 := fun he => h (by linarith)
    field_simp [h, h']
    ring

private lemma minSegLe_comm (b : ℝ) (w₁ w₂ : ℂ) : minSegLe b w₁ w₂ = minSegLe b w₂ w₁ := by
  unfold minSegLe
  by_cases h : w₁.im = w₂.im
  · rw [if_pos h, if_pos h.symm, min_comm, norm_sub_rev, add_comm]
  · rw [if_neg h, if_neg (Ne.symm h), realCrossing_comm, norm_sub_rev, add_comm]

private lemma minSegGe_comm (a : ℝ) (w₁ w₂ : ℂ) : minSegGe a w₁ w₂ = minSegGe a w₂ w₁ := by
  unfold minSegGe
  by_cases h : w₁.im = w₂.im
  · rw [if_pos h, if_pos h.symm, max_comm, norm_sub_rev, add_comm]
  · rw [if_neg h, if_neg (Ne.symm h), realCrossing_comm, norm_sub_rev, add_comm]

private lemma minSegIcc_comm (a b : ℝ) (w₁ w₂ : ℂ) :
    minSegIcc a b w₁ w₂ = minSegIcc a b w₂ w₁ := by
  unfold minSegIcc
  by_cases h : w₁.im = w₂.im
  · rw [if_pos h, if_pos h.symm, max_comm, min_comm]
    split_ifs <;> first | exact norm_sub_rev _ _ | ring
  · rw [if_neg h, if_neg (Ne.symm h), realCrossing_comm]
    split_ifs <;> first | exact norm_sub_rev _ _ | ring

private lemma minSegLe_neg (b : ℝ) (w₁ w₂ : ℂ) :
    minSegLe (-b) (-w₁) (-w₂) = minSegGe b w₁ w₂ := by
  unfold minSegLe minSegGe
  have hn : ∀ c : ℝ, ‖-w₁ - ((-c : ℝ) : ℂ)‖ = ‖w₁ - (c : ℂ)‖ := fun c => by
    rw [show -w₁ - ((-c : ℝ) : ℂ) = -(w₁ - (c : ℂ)) by push_cast; ring, norm_neg]
  have hn2 : ∀ c : ℝ, ‖-w₂ - ((-c : ℝ) : ℂ)‖ = ‖w₂ - (c : ℂ)‖ := fun c => by
    rw [show -w₂ - ((-c : ℝ) : ℂ) = -(w₂ - (c : ℂ)) by push_cast; ring, norm_neg]
  have hn12 : ‖-w₁ - -w₂‖ = ‖w₁ - w₂‖ := by
    rw [show -w₁ - -w₂ = -(w₁ - w₂) by ring, norm_neg]
  simp only [Complex.neg_im, Complex.neg_re, neg_inj, min_neg_neg, neg_le_neg_iff,
    realCrossing_neg, hn12, hn, hn2]

private lemma minSegGe_neg (a : ℝ) (w₁ w₂ : ℂ) :
    minSegGe (-a) (-w₁) (-w₂) = minSegLe a w₁ w₂ := by
  have := minSegLe_neg (-a) (-w₁) (-w₂)
  simpa using this.symm

private lemma minSegIcc_neg {a : ℝ} (ha : 0 ≤ a) (w₁ w₂ : ℂ) :
    minSegIcc (-a) a (-w₁) (-w₂) = minSegIcc (-a) a w₁ w₂ := by
  unfold minSegIcc
  have hn1 : ‖-w₁ - ((-a : ℝ) : ℂ)‖ = ‖w₁ - (a : ℂ)‖ := by
    rw [show -w₁ - ((-a : ℝ) : ℂ) = -(w₁ - (a : ℂ)) by push_cast; ring, norm_neg]
  have hn2 : ‖-w₂ - ((-a : ℝ) : ℂ)‖ = ‖w₂ - (a : ℂ)‖ := by
    rw [show -w₂ - ((-a : ℝ) : ℂ) = -(w₂ - (a : ℂ)) by push_cast; ring, norm_neg]
  have hn3 : ‖-w₁ - (a : ℂ)‖ = ‖w₁ - ((-a : ℝ) : ℂ)‖ := by
    rw [show -w₁ - (a : ℂ) = -(w₁ - ((-a : ℝ) : ℂ)) by push_cast; ring, norm_neg]
  have hn4 : ‖-w₂ - (a : ℂ)‖ = ‖w₂ - ((-a : ℝ) : ℂ)‖ := by
    rw [show -w₂ - (a : ℂ) = -(w₂ - ((-a : ℝ) : ℂ)) by push_cast; ring, norm_neg]
  have hn12 : ‖-w₁ - -w₂‖ = ‖w₁ - w₂‖ := by
    rw [show -w₁ - -w₂ = -(w₁ - w₂) by ring, norm_neg]
  simp only [Complex.neg_im, Complex.neg_re, neg_inj, max_neg_neg, min_neg_neg,
    realCrossing_neg, hn1, hn2, hn3, hn4, hn12]
  by_cases h : w₁.im = w₂.im
  · rw [if_pos h, if_pos h]
    by_cases h1 : a < min w₁.re w₂.re
    · rw [if_pos (by linarith), if_neg (by linarith [min_le_max (a := w₁.re) (b := w₂.re)]),
        if_pos h1]
    · by_cases h2 : max w₁.re w₂.re < -a
      · rw [if_neg (by linarith), if_pos (by linarith), if_pos h2]
      · rw [if_neg (by linarith), if_neg (by linarith), if_neg h2, if_neg h1]
  · rw [if_neg h, if_neg h]
    by_cases h1 : a < realCrossing w₁ w₂
    · rw [if_pos (by linarith), if_neg (by linarith), if_pos h1]
    · by_cases h2 : realCrossing w₁ w₂ < -a
      · rw [if_neg (by linarith), if_pos (by linarith), if_pos h2]
      · rw [if_neg (by linarith), if_neg (by linarith), if_neg h2, if_neg h1]

private lemma minSegIcc_neg_two_thirds (w₁ w₂ : ℂ) :
    minSegIcc (-(2 / 3)) (2 / 3) (-w₁) (-w₂) = minSegIcc (-(2 / 3)) (2 / 3) w₁ w₂ :=
  minSegIcc_neg (by norm_num) w₁ w₂

private lemma norm_sub_le_minSegLe (b : ℝ) (w₁ w₂ : ℂ) : ‖w₁ - w₂‖ ≤ minSegLe b w₁ w₂ := by
  unfold minSegLe
  have htri : ‖w₁ - w₂‖ ≤ ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖ := by
    calc ‖w₁ - w₂‖ = ‖(w₁ - (b : ℂ)) + ((b : ℂ) - w₂)‖ := by ring_nf
      _ ≤ ‖w₁ - (b : ℂ)‖ + ‖(b : ℂ) - w₂‖ := norm_add_le _ _
      _ = ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖ := by rw [norm_sub_rev (b : ℂ) w₂]
  split_ifs <;> linarith

private lemma norm_sub_le_minSegGe (a : ℝ) (w₁ w₂ : ℂ) : ‖w₁ - w₂‖ ≤ minSegGe a w₁ w₂ := by
  rw [← minSegLe_neg]
  have h := norm_sub_le_minSegLe (-a) (-w₁) (-w₂)
  rwa [show -w₁ - -w₂ = -(w₁ - w₂) by ring, norm_neg] at h

private lemma minSegIcc_eq_max {a b : ℝ} (hab : a ≤ b) (w₁ w₂ : ℂ) :
    minSegIcc a b w₁ w₂ = max (minSegLe b w₁ w₂) (minSegGe a w₁ w₂) := by
  have htri_a : ‖w₁ - w₂‖ ≤ ‖w₁ - (a : ℂ)‖ + ‖w₂ - (a : ℂ)‖ := by
    calc ‖w₁ - w₂‖ = ‖(w₁ - (a : ℂ)) + ((a : ℂ) - w₂)‖ := by ring_nf
      _ ≤ ‖w₁ - (a : ℂ)‖ + ‖(a : ℂ) - w₂‖ := norm_add_le _ _
      _ = ‖w₁ - (a : ℂ)‖ + ‖w₂ - (a : ℂ)‖ := by rw [norm_sub_rev (a : ℂ) w₂]
  have htri_b : ‖w₁ - w₂‖ ≤ ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖ := by
    calc ‖w₁ - w₂‖ = ‖(w₁ - (b : ℂ)) + ((b : ℂ) - w₂)‖ := by ring_nf
      _ ≤ ‖w₁ - (b : ℂ)‖ + ‖(b : ℂ) - w₂‖ := norm_add_le _ _
      _ = ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖ := by rw [norm_sub_rev (b : ℂ) w₂]
  unfold minSegIcc minSegLe minSegGe
  by_cases h : w₁.im = w₂.im
  · rw [if_pos h, if_pos h, if_pos h]
    by_cases h1 : max w₁.re w₂.re < a
    · have hm : min w₁.re w₂.re ≤ b := le_trans (min_le_max) (le_trans (le_of_lt h1) hab)
      rw [if_pos h1, if_pos hm, if_neg (not_le_of_gt h1), max_eq_right htri_a]
    · by_cases h2 : b < min w₁.re w₂.re
      · have hM : a ≤ max w₁.re w₂.re := le_trans hab (le_trans (le_of_lt h2) min_le_max)
        rw [if_neg h1, if_pos h2, if_neg (not_le_of_gt h2), if_pos hM, max_eq_left htri_b]
      · rw [if_neg h1, if_neg h2, if_pos (not_lt.mp h2), if_pos (not_lt.mp h1), max_self]
  · rw [if_neg h, if_neg h, if_neg h]
    by_cases h1 : realCrossing w₁ w₂ < a
    · rw [if_pos h1, if_pos (le_trans (le_of_lt h1) hab), if_neg (not_le_of_gt h1),
        max_eq_right htri_a]
    · by_cases h2 : b < realCrossing w₁ w₂
      · rw [if_neg h1, if_pos h2, if_neg (not_le_of_gt h2),
          if_pos (le_trans hab (le_of_lt h2)), max_eq_left htri_b]
      · rw [if_neg h1, if_neg h2, if_pos (not_lt.mp h2), if_pos (not_lt.mp h1), max_self]

private lemma distPiece_symm (i : Fin 6) (w₁ : ℂ) (j : Fin 6) (w₂ : ℂ) :
    distPiece i w₁ j w₂ = distPiece j w₂ i w₁ := by
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_true, or_false, ↓reduceIte, norm_sub_rev,
      minSegLe_comm, minSegGe_comm, minSegIcc_comm] <;> ring

private lemma distPiece_neg (i : Fin 6) (w₁ : ℂ) (j : Fin 6) (w₂ : ℂ) :
    distPiece (negIdx i) (-w₁) (negIdx j) (-w₂) = distPiece i w₁ j w₂ := by
  have h1 : ‖-w₁ - -w₂‖ = ‖w₁ - w₂‖ := by rw [show -w₁ - -w₂ = -(w₁ - w₂) by ring, norm_neg]
  have h2 : ‖-w₁ - ((2 / 3 : ℝ) : ℂ)‖ = ‖w₁ + ((2 / 3 : ℝ) : ℂ)‖ := by
    rw [show -w₁ - ((2 / 3 : ℝ) : ℂ) = -(w₁ + ((2 / 3 : ℝ) : ℂ)) by ring, norm_neg]
  have h3 : ‖-w₂ - ((2 / 3 : ℝ) : ℂ)‖ = ‖w₂ + ((2 / 3 : ℝ) : ℂ)‖ := by
    rw [show -w₂ - ((2 / 3 : ℝ) : ℂ) = -(w₂ + ((2 / 3 : ℝ) : ℂ)) by ring, norm_neg]
  have h4 : ‖-w₁ + ((2 / 3 : ℝ) : ℂ)‖ = ‖w₁ - ((2 / 3 : ℝ) : ℂ)‖ := by
    rw [show -w₁ + ((2 / 3 : ℝ) : ℂ) = -(w₁ - ((2 / 3 : ℝ) : ℂ)) by ring, norm_neg]
  have h5 : ‖-w₂ + ((2 / 3 : ℝ) : ℂ)‖ = ‖w₂ - ((2 / 3 : ℝ) : ℂ)‖ := by
    rw [show -w₂ + ((2 / 3 : ℝ) : ℂ) = -(w₂ - ((2 / 3 : ℝ) : ℂ)) by ring, norm_neg]
  have hml : minSegLe (2 / 3) (-w₁) (-w₂) = minSegGe (-(2 / 3)) w₁ w₂ := by
    rw [← minSegLe_neg (-(2 / 3)) w₁ w₂, neg_neg]
  have hmg : minSegGe (2 / 3) (-w₁) (-w₂) = minSegLe (-(2 / 3)) w₁ w₂ := by
    rw [← minSegGe_neg (-(2 / 3)) w₁ w₂, neg_neg]
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [distPiece, negIdx, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_true, or_false, ↓reduceIte,
      h1, h2, h3, h4, h5, hml, hmg, minSegLe_neg, minSegGe_neg, minSegIcc_neg_two_thirds]

/-- Algebraic `4π`-cone metric on `ℂ` (modeling `u = ζ²`). -/
private noncomputable def rho (a b : ℂ) : ℝ :=
  if 0 ≤ a.re * b.re + a.im * b.im then ‖a ^ 2 - b ^ 2‖ else ‖a‖ ^ 2 + ‖b‖ ^ 2

private lemma norm_sq_sub_sq_eq (a b : ℂ) :
    ‖a ^ 2 - b ^ 2‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 - 4 * (a.re * b.re + a.im * b.im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sq, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  ring

private lemma norm_sq_sub_sq_le (a b : ℂ) : ‖a ^ 2 - b ^ 2‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h := norm_sq_sub_sq_eq a b
  nlinarith [norm_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a.re * b.re + a.im * b.im),
    sq_nonneg ‖a‖, sq_nonneg ‖b‖]

private lemma norm_sq_sub_sq_of_dot_zero {a b : ℂ} (h : a.re * b.re + a.im * b.im = 0) :
    ‖a ^ 2 - b ^ 2‖ = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have heq := norm_sq_sub_sq_eq a b
  rw [h] at heq
  nlinarith [norm_nonneg (a ^ 2 - b ^ 2), sq_nonneg ‖a‖, sq_nonneg ‖b‖]

private lemma rho_le_sum_sq (a b : ℂ) : rho a b ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  unfold rho
  split_ifs
  · exact norm_sq_sub_sq_le a b
  · exact le_rfl

private lemma norm_sq_sub_sq_le_rho (a b : ℂ) : ‖a ^ 2 - b ^ 2‖ ≤ rho a b := by
  unfold rho
  split_ifs
  · exact le_rfl
  · exact norm_sq_sub_sq_le a b

private lemma abs_sq_sub_sq_le_rho (a b : ℂ) : ‖b‖ ^ 2 - ‖a‖ ^ 2 ≤ rho a b := by
  have h1 : ‖b ^ 2‖ - ‖a ^ 2‖ ≤ ‖b ^ 2 - a ^ 2‖ := norm_sub_norm_le _ _
  rw [norm_pow, norm_pow, norm_sub_rev] at h1
  exact h1.trans (norm_sq_sub_sq_le_rho a b)

private lemma rho_mul_unit (u a b : ℂ) (hu : ‖u‖ = 1) : rho (u * a) (u * b) = rho a b := by
  have hdot : (u * a).re * (u * b).re + (u * a).im * (u * b).im =
      (a.re * b.re + a.im * b.im) * ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im]
    ring
  rw [hu, one_pow, mul_one] at hdot
  unfold rho
  rw [hdot]
  have h1 : ‖(u * a) ^ 2 - (u * b) ^ 2‖ = ‖a ^ 2 - b ^ 2‖ := by
    rw [show (u * a) ^ 2 - (u * b) ^ 2 = u ^ 2 * (a ^ 2 - b ^ 2) by ring,
      norm_mul, norm_pow, hu, one_pow, one_mul]
  have h2 : ‖u * a‖ ^ 2 + ‖u * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [norm_mul, norm_mul, hu, one_mul, one_mul]
  rw [h1, h2]

private lemma rho_triangle (a b c : ℂ) : rho a c ≤ rho a b + rho b c := by
  by_cases hab : 0 ≤ a.re * b.re + a.im * b.im
  · by_cases hbc : 0 ≤ b.re * c.re + b.im * c.im
    · by_cases hac : 0 ≤ a.re * c.re + a.im * c.im
      · simp only [rho, if_pos hab, if_pos hbc, if_pos hac]
        calc ‖a ^ 2 - c ^ 2‖ = ‖(a ^ 2 - b ^ 2) + (b ^ 2 - c ^ 2)‖ := by ring_nf
          _ ≤ ‖a ^ 2 - b ^ 2‖ + ‖b ^ 2 - c ^ 2‖ := norm_add_le _ _
      · -- Main case: `a·b ≥ 0`, `b·c ≥ 0`, `a·c < 0`. Rotate so `b` is real and nonnegative!
        by_cases hb0 : b = 0
        · subst hb0
          simp only [rho, if_pos hab, if_pos hbc, if_neg hac, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, sub_zero, zero_sub, norm_neg, norm_pow, le_refl]
        · let u : ℂ := starRingEnd ℂ b / (‖b‖ : ℂ)
          have hu_norm : ‖u‖ = 1 := by
            dsimp [u]
            rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg b),
              div_self (norm_ne_zero_iff.mpr hb0)]
          rw [← rho_mul_unit u a c hu_norm, ← rho_mul_unit u a b hu_norm,
            ← rho_mul_unit u b c hu_norm]
          set a' : ℂ := u * a
          set b' : ℂ := u * b
          set c' : ℂ := u * c
          have hb'_eq : b' = (‖b‖ : ℂ) := by
            dsimp [b', u]
            have hmul : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [div_mul_eq_mul_div, hmul]
            have hne : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb0)
            push_cast; field_simp [hne]
          have hdot_ab : 0 ≤ a'.re * b'.re + a'.im * b'.im := by
            have : a'.re * b'.re + a'.im * b'.im = (a.re * b.re + a.im * b.im) * ‖u‖ ^ 2 := by
              dsimp [a', b']; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [Complex.mul_re, Complex.mul_im]; ring
            rw [this, hu_norm, one_pow, mul_one]; exact hab
          have hdot_bc : 0 ≤ b'.re * c'.re + b'.im * c'.im := by
            have : b'.re * c'.re + b'.im * c'.im = (b.re * c.re + b.im * c.im) * ‖u‖ ^ 2 := by
              dsimp [b', c']; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [Complex.mul_re, Complex.mul_im]; ring
            rw [this, hu_norm, one_pow, mul_one]; exact hbc
          have hdot_ac : ¬ 0 ≤ a'.re * c'.re + a'.im * c'.im := by
            have : a'.re * c'.re + a'.im * c'.im = (a.re * c.re + a.im * c.im) * ‖u‖ ^ 2 := by
              dsimp [a', c']; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [Complex.mul_re, Complex.mul_im]; ring
            rw [this, hu_norm, one_pow, mul_one]; exact hac
          simp only [rho, if_pos hdot_ab, if_pos hdot_bc, if_neg hdot_ac]
          set r : ℝ := ‖b‖
          have hr_pos : 0 < r := norm_pos_iff.mpr hb0
          rw [hb'_eq] at hdot_ab hdot_bc ⊢
          simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
            add_zero] at hdot_ab hdot_bc
          have hx1 : 0 ≤ a'.re := nonneg_of_mul_nonneg_left hdot_ab hr_pos
          have hx2 : 0 ≤ c'.re := nonneg_of_mul_nonneg_right hdot_bc hr_pos
          have hac_lt : a'.re * c'.re + a'.im * c'.im < 0 := lt_of_not_ge hdot_ac
          have hy_neg : a'.im * c'.im < 0 := by nlinarith
          by_cases hx10 : a'.re = 0
          · have ha2 : a' ^ 2 = (-(a'.im ^ 2) : ℝ) := by
              apply Complex.ext <;> simp [sq, hx10]
            have hnorm1 : ‖a' ^ 2 - (r : ℂ) ^ 2‖ = ‖a'‖ ^ 2 + r ^ 2 := by
              rw [ha2, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
                Real.norm_of_nonpos (by nlinarith), ← Complex.normSq_eq_norm_sq a',
                Complex.normSq_apply, hx10]
              ring
            have hnorm2 : ‖c'‖ ^ 2 - r ^ 2 ≤ ‖(r : ℂ) ^ 2 - c' ^ 2‖ := by
              have := norm_sub_norm_le (c' ^ 2) ((r : ℂ) ^ 2)
              rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                norm_sub_rev] at this
              exact this
            linarith
          · by_cases hx20 : c'.re = 0
            · have hc2 : c' ^ 2 = (-(c'.im ^ 2) : ℝ) := by
                apply Complex.ext <;> simp [sq, hx20]
              have hnorm2 : ‖(r : ℂ) ^ 2 - c' ^ 2‖ = r ^ 2 + ‖c'‖ ^ 2 := by
                rw [hc2, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
                  Real.norm_of_nonneg (by nlinarith), ← Complex.normSq_eq_norm_sq c',
                  Complex.normSq_apply, hx20]
                ring
              have hnorm1 : ‖a'‖ ^ 2 - r ^ 2 ≤ ‖a' ^ 2 - (r : ℂ) ^ 2‖ := by
                have := norm_sub_norm_le (a' ^ 2) ((r : ℂ) ^ 2)
                rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at this
                exact this
              linarith
            · have hx1_pos : 0 < a'.re := lt_of_le_of_ne hx1 (Ne.symm hx10)
              have hx2_pos : 0 < c'.re := lt_of_le_of_ne hx2 (Ne.symm hx20)
              -- Segment `[a'^2, c'^2]` crosses the negative real axis at `-K < 0`!
              let lam : ℝ := |c'.re * c'.im|
              let mu : ℝ := |a'.re * a'.im|
              have hlam_pos : 0 < lam :=
                abs_pos.mpr (mul_ne_zero hx20 (by intro h; rw [h, mul_zero] at hy_neg; linarith))
              have hmu_pos : 0 < mu :=
                abs_pos.mpr (mul_ne_zero hx10 (by intro h; rw [h, zero_mul] at hy_neg; linarith))
              have haim_ne : a'.im ≠ 0 := by
                intro h; rw [h, zero_mul] at hy_neg; linarith
              have hcomb_im : lam * (a' ^ 2).im + mu * (c' ^ 2).im = 0 := by
                simp only [sq, Complex.mul_im, lam, mu]
                rcases lt_or_gt_of_ne haim_ne with ha_neg | ha_pos
                · have hc_pos : 0 < c'.im := by nlinarith
                  rw [abs_of_pos (mul_pos hx2_pos hc_pos),
                    abs_of_neg (mul_neg_of_pos_of_neg hx1_pos ha_neg)]
                  ring
                · have hc_neg : c'.im < 0 := by nlinarith
                  rw [abs_of_neg (mul_neg_of_pos_of_neg hx2_pos hc_neg),
                    abs_of_pos (mul_pos hx1_pos ha_pos)]
                  ring
              have hcomb_re : lam * (a' ^ 2).re + mu * (c' ^ 2).re < 0 := by
                simp only [sq, Complex.mul_re, lam, mu]
                rcases lt_or_gt_of_ne haim_ne with ha_neg | ha_pos
                · have hc_pos : 0 < c'.im := by nlinarith
                  rw [abs_of_pos (mul_pos hx2_pos hc_pos),
                    abs_of_neg (mul_neg_of_pos_of_neg hx1_pos ha_neg)]
                  have hp1 : 0 < a'.re * c'.im - c'.re * a'.im := by nlinarith
                  have hp2 : 0 < -(a'.re * c'.re + a'.im * c'.im) := by linarith
                  nlinarith [mul_pos hp1 hp2]
                · have hc_neg : c'.im < 0 := by nlinarith
                  rw [abs_of_neg (mul_neg_of_pos_of_neg hx2_pos hc_neg),
                    abs_of_pos (mul_pos hx1_pos ha_pos)]
                  have hp1 : 0 < c'.re * a'.im - a'.re * c'.im := by nlinarith
                  have hp2 : 0 < -(a'.re * c'.re + a'.im * c'.im) := by linarith
                  nlinarith [mul_pos hp1 hp2]
              let t : ℝ := mu / (lam + mu)
              have ht0 : 0 < t := div_pos hmu_pos (add_pos hlam_pos hmu_pos)
              have ht1 : t < 1 := (div_lt_one (add_pos hlam_pos hmu_pos)).mpr (by linarith)
              let K : ℝ := -(lam * (a' ^ 2).re + mu * (c' ^ 2).re) / (lam + mu)
              have hK_pos : 0 < K := div_pos (neg_pos.mpr hcomb_re) (add_pos hlam_pos hmu_pos)
              have hseg : ((1 - t : ℝ) : ℂ) * a' ^ 2 + ((t : ℝ) : ℂ) * c' ^ 2 = ((-K : ℝ) : ℂ) := by
                apply Complex.ext
                · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                    zero_mul, sub_zero, t, K]
                  have hne : lam + mu ≠ 0 := ne_of_gt (add_pos hlam_pos hmu_pos)
                  field_simp [hne]; ring
                · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                    zero_mul, add_zero, t]
                  have hne : lam + mu ≠ 0 := ne_of_gt (add_pos hlam_pos hmu_pos)
                  have : (1 - mu / (lam + mu)) * (a' ^ 2).im + mu / (lam + mu) * (c' ^ 2).im =
                      (lam * (a' ^ 2).im + mu * (c' ^ 2).im) / (lam + mu) := by
                    field_simp [hne]; ring
                  rw [this, hcomb_im, zero_div]
              have hK_sum : ‖a' ^ 2 - ((-K : ℝ) : ℂ)‖ + ‖c' ^ 2 - ((-K : ℝ) : ℂ)‖ =
                  ‖a' ^ 2 - c' ^ 2‖ := by
                have h1 : a' ^ 2 - ((-K : ℝ) : ℂ) = ((t : ℝ) : ℂ) * (a' ^ 2 - c' ^ 2) := by
                  rw [← hseg]; push_cast; ring
                have h2 : c' ^ 2 - ((-K : ℝ) : ℂ) = -(((1 - t : ℝ) : ℂ) * (a' ^ 2 - c' ^ 2)) := by
                  rw [← hseg]; push_cast; ring
                rw [h1, h2, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (by linarith)]
                ring
              have hK_le : ‖a' ^ 2 - ((-K : ℝ) : ℂ)‖ + ‖c' ^ 2 - ((-K : ℝ) : ℂ)‖ ≤
                  ‖a' ^ 2 - (r : ℂ) ^ 2‖ + ‖(r : ℂ) ^ 2 - c' ^ 2‖ := by
                rw [hK_sum]
                calc ‖a' ^ 2 - c' ^ 2‖ = ‖(a' ^ 2 - (r : ℂ) ^ 2) + ((r : ℂ) ^ 2 - c' ^ 2)‖ := by
                      ring_nf
                  _ ≤ ‖a' ^ 2 - (r : ℂ) ^ 2‖ + ‖(r : ℂ) ^ 2 - c' ^ 2‖ := norm_add_le _ _
              let θ : ℝ := r ^ 2 / (r ^ 2 + K)
              have hθ0 : 0 ≤ θ := div_nonneg (sq_nonneg r) (by positivity)
              have hθ1 : 0 ≤ 1 - θ := by
                dsimp [θ]
                rw [sub_nonneg, div_le_one (by positivity)]
                linarith
              have hzero : ((θ : ℝ) : ℂ) * ((-K : ℝ) : ℂ) + ((1 - θ : ℝ) : ℂ) * (r : ℂ) ^ 2 = 0 :=
                by
                rw [← Complex.ofReal_pow]
                norm_cast
                dsimp [θ]
                have hne : r ^ 2 + K ≠ 0 := by positivity
                field_simp [hne]; ring
              have hconv : ∀ w : ℂ, ‖w‖ ≤ θ * ‖w - ((-K : ℝ) : ℂ)‖ + (1 - θ) * ‖w - (r : ℂ) ^ 2‖ :=
                by
                intro w
                have hw_eq : w = ((θ : ℝ) : ℂ) * (w - ((-K : ℝ) : ℂ)) +
                    ((1 - θ : ℝ) : ℂ) * (w - (r : ℂ) ^ 2) := by
                  calc w = w - 0 := (sub_zero w).symm
                    _ = w - (((θ : ℝ) : ℂ) * ((-K : ℝ) : ℂ) + ((1 - θ : ℝ) : ℂ) * (r : ℂ) ^ 2) := by
                        rw [hzero]
                    _ = _ := by push_cast; ring
                calc ‖w‖ = ‖((θ : ℝ) : ℂ) * (w - ((-K : ℝ) : ℂ)) +
                        ((1 - θ : ℝ) : ℂ) * (w - (r : ℂ) ^ 2)‖ := by rw [← hw_eq]
                  _ ≤ ‖((θ : ℝ) : ℂ) * (w - ((-K : ℝ) : ℂ))‖ +
                        ‖((1 - θ : ℝ) : ℂ) * (w - (r : ℂ) ^ 2)‖ := norm_add_le _ _
                  _ = θ * ‖w - ((-K : ℝ) : ℂ)‖ + (1 - θ) * ‖w - (r : ℂ) ^ 2‖ := by
                        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                          Real.norm_of_nonneg hθ0, Real.norm_of_nonneg hθ1]
              have hca := hconv (a' ^ 2)
              have hcc := hconv (c' ^ 2)
              rw [norm_pow] at hca hcc
              rw [norm_sub_rev (c' ^ 2) ((r : ℂ) ^ 2)] at hcc
              nlinarith
    · -- `b·c < 0`
      have h1 : rho b c = ‖b‖ ^ 2 + ‖c‖ ^ 2 := by simp [rho, hbc]
      have h2 : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ rho a b := by
        have := abs_sq_sub_sq_le_rho b a
        have hsym : rho b a = rho a b := by
          unfold rho
          rw [show b.re * a.re + b.im * a.im = a.re * b.re + a.im * b.im by ring,
            norm_sub_rev, add_comm (‖b‖ ^ 2)]
        linarith
      linarith [rho_le_sum_sq a c]
  · -- `a·b < 0`
    have h1 : rho a b = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by simp [rho, hab]
    have h2 : ‖c‖ ^ 2 - ‖b‖ ^ 2 ≤ rho b c := abs_sq_sub_sq_le_rho b c
    linarith [rho_le_sum_sq a c]

/-- Quadrant square-root map `zetaMinus` from `P 0 .. P 3` into `ℂ`, satisfying
`(zetaMinus i w)^2 = w - 2/3`. -/
private noncomputable def zetaMinus (i : Fin 4) (w : ℂ) : ℂ :=
  let u : ℂ := w - ((2 / 3 : ℝ) : ℂ)
  let p : ℝ := Real.sqrt ((‖u‖ + u.re) / 2)
  let q : ℝ := Real.sqrt ((‖u‖ - u.re) / 2)
  match i with
  | 0 => ⟨p, q⟩
  | 1 => ⟨-p, q⟩
  | 2 => ⟨p, -q⟩
  | 3 => ⟨-p, -q⟩

private lemma re_le_norm (u : ℂ) : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u

private lemma zetaMinus_sq (i : Fin 4) (w : ℂ)
    (hw : (i = 0 ∨ i = 3 → 0 ≤ w.im) ∧ (i = 1 ∨ i = 2 → w.im ≤ 0)) :
    (zetaMinus i w) ^ 2 = w - ((2 / 3 : ℝ) : ℂ) := by
  set u : ℂ := w - ((2 / 3 : ℝ) : ℂ)
  have hu_im : u.im = w.im := by simp [u]
  have h1 : 0 ≤ (‖u‖ + u.re) / 2 := by linarith [(abs_le.mp (re_le_norm u)).1]
  have h2 : 0 ≤ (‖u‖ - u.re) / 2 := by linarith [(abs_le.mp (re_le_norm u)).2]
  have hp2 : Real.sqrt ((‖u‖ + u.re) / 2) ^ 2 = (‖u‖ + u.re) / 2 := Real.sq_sqrt h1
  have hq2 : Real.sqrt ((‖u‖ - u.re) / 2) ^ 2 = (‖u‖ - u.re) / 2 := Real.sq_sqrt h2
  have hpq : 2 * Real.sqrt ((‖u‖ + u.re) / 2) * Real.sqrt ((‖u‖ - u.re) / 2) = |u.im| := by
    have hprod : ((‖u‖ + u.re) / 2) * ((‖u‖ - u.re) / 2) = u.im ^ 2 / 4 := by
      have hn : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith
    rw [mul_assoc, ← Real.sqrt_mul h1, hprod, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
    norm_num; ring
  rcases fin4_eq i with rfl | rfl | rfl | rfl
  · apply Complex.ext
    · simp only [zetaMinus, sq, Complex.mul_re]; nlinarith [hp2, hq2]
    · simp only [zetaMinus, sq, Complex.mul_im]
      have habs : |u.im| = u.im := abs_of_nonneg (by rw [hu_im]; exact hw.1 (Or.inl rfl))
      linarith
  · apply Complex.ext
    · simp only [zetaMinus, sq, Complex.mul_re]; nlinarith [hp2, hq2]
    · simp only [zetaMinus, sq, Complex.mul_im]
      have habs : |u.im| = -u.im := abs_of_nonpos (by rw [hu_im]; exact hw.2 (Or.inl rfl))
      linarith
  · apply Complex.ext
    · simp only [zetaMinus, sq, Complex.mul_re]; nlinarith [hp2, hq2]
    · simp only [zetaMinus, sq, Complex.mul_im]
      have habs : |u.im| = -u.im := abs_of_nonpos (by rw [hu_im]; exact hw.2 (Or.inr rfl))
      linarith
  · apply Complex.ext
    · simp only [zetaMinus, sq, Complex.mul_re]; nlinarith [hp2, hq2]
    · simp only [zetaMinus, sq, Complex.mul_im]
      have habs : |u.im| = u.im := abs_of_nonneg (by rw [hu_im]; exact hw.1 (Or.inr rfl))
      linarith

private lemma norm_zetaMinus_sq (i : Fin 4) (w : ℂ)
    (hw : (i = 0 ∨ i = 3 → 0 ≤ w.im) ∧ (i = 1 ∨ i = 2 → w.im ≤ 0)) :
    ‖zetaMinus i w‖ ^ 2 = ‖w - ((2 / 3 : ℝ) : ℂ)‖ := by
  rw [← norm_pow, zetaMinus_sq i w hw]

/-- Helper for `minSegLe` / `minSegGe` comparison with `rho (zetaMinus ...)`. -/
private lemma dot_sign_iff_le (u₁ u₂ : ℂ) (h1 : 0 ≤ u₁.im) (h2 : u₂.im ≤ 0) :
    let p₁ := Real.sqrt ((‖u₁‖ + u₁.re) / 2)
    let q₁ := Real.sqrt ((‖u₁‖ - u₁.re) / 2)
    let p₂ := Real.sqrt ((‖u₂‖ + u₂.re) / 2)
    let q₂ := Real.sqrt ((‖u₂‖ - u₂.re) / 2)
    (if 0 ≤ -p₁ * p₂ + q₁ * q₂ then ‖u₁ - u₂‖ else ‖u₁‖ + ‖u₂‖) =
      minSegLe 0 u₁ u₂ := by
  intro p₁ q₁ p₂ q₂
  have hp1_nn : 0 ≤ p₁ := Real.sqrt_nonneg _
  have hq1_nn : 0 ≤ q₁ := Real.sqrt_nonneg _
  have hp2_nn : 0 ≤ p₂ := Real.sqrt_nonneg _
  have hq2_nn : 0 ≤ q₂ := Real.sqrt_nonneg _
  have hp1 : p₁ ^ 2 = (‖u₁‖ + u₁.re) / 2 :=
    Real.sq_sqrt (by linarith [(abs_le.mp (re_le_norm u₁)).1])
  have hq1 : q₁ ^ 2 = (‖u₁‖ - u₁.re) / 2 :=
    Real.sq_sqrt (by linarith [(abs_le.mp (re_le_norm u₁)).2])
  have hp2 : p₂ ^ 2 = (‖u₂‖ + u₂.re) / 2 :=
    Real.sq_sqrt (by linarith [(abs_le.mp (re_le_norm u₂)).1])
  have hq2 : q₂ ^ 2 = (‖u₂‖ - u₂.re) / 2 :=
    Real.sq_sqrt (by linarith [(abs_le.mp (re_le_norm u₂)).2])
  have hsq_diff : (q₁ * q₂) ^ 2 - (p₁ * p₂) ^ 2 = -(u₁.re * ‖u₂‖ + u₂.re * ‖u₁‖) / 2 := by
    have : (q₁ * q₂) ^ 2 - (p₁ * p₂) ^ 2 = q₁ ^ 2 * q₂ ^ 2 - p₁ ^ 2 * p₂ ^ 2 := by ring
    rw [this, hp1, hq1, hp2, hq2]; ring
  have hcond : 0 ≤ -p₁ * p₂ + q₁ * q₂ ↔ u₁.re * ‖u₂‖ + u₂.re * ‖u₁‖ ≤ 0 := by
    constructor
    · intro h; nlinarith [mul_nonneg hp1_nn hp2_nn, mul_nonneg hq1_nn hq2_nn]
    · intro h; nlinarith [mul_nonneg hp1_nn hp2_nn, mul_nonneg hq1_nn hq2_nn]
  have hnorm1 : ‖u₁‖ ^ 2 = u₁.re ^ 2 + u₁.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnorm2 : ‖u₂‖ ^ 2 = u₂.re ^ 2 + u₂.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  unfold minSegLe
  simp only [Complex.ofReal_zero, sub_zero]
  by_cases him : u₁.im = u₂.im
  · have hi1 : u₁.im = 0 := by linarith
    have hi2 : u₂.im = 0 := by linarith
    have hn1 : ‖u₁‖ = |u₁.re| := by
      have : ‖u₁‖ ^ 2 = |u₁.re| ^ 2 := by rw [sq_abs, hnorm1, hi1]; ring
      nlinarith [norm_nonneg u₁, abs_nonneg u₁.re]
    have hn2 : ‖u₂‖ = |u₂.re| := by
      have : ‖u₂‖ ^ 2 = |u₂.re| ^ 2 := by rw [sq_abs, hnorm2, hi2]; ring
      nlinarith [norm_nonneg u₂, abs_nonneg u₂.re]
    have hn12 : ‖u₁ - u₂‖ = |u₁.re - u₂.re| := by
      have : ‖u₁ - u₂‖ ^ 2 = |u₁.re - u₂.re| ^ 2 := by
        rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, hi1, hi2]; ring
      nlinarith [norm_nonneg (u₁ - u₂), abs_nonneg (u₁.re - u₂.re)]
    rw [if_pos him, hn1, hn2, hn12]
    by_cases hmin : min u₁.re u₂.re ≤ 0
    · rw [if_pos hmin]
      split_ifs with hc
      · rfl
      · exfalso
        have hlt : 0 < u₁.re * |u₂.re| + u₂.re * |u₁.re| := by
          rw [← hn1, ← hn2]; exact lt_of_not_ge (fun h => hc (hcond.mpr h))
        rcases le_or_gt u₁.re 0 with ha | ha <;> rcases le_or_gt u₂.re 0 with hb | hb
        · rw [abs_of_nonpos ha, abs_of_nonpos hb] at hlt; nlinarith only [ha, hb, hlt]
        · rw [abs_of_nonpos ha, abs_of_pos hb] at hlt; linarith
        · rw [abs_of_pos ha, abs_of_nonpos hb] at hlt; linarith
        · linarith [lt_min ha hb]
    · rw [if_neg hmin]
      have ha : 0 < u₁.re := by
        by_contra h; exact hmin (le_trans (min_le_left _ _) (le_of_not_gt h))
      have hb : 0 < u₂.re := by
        by_contra h; exact hmin (le_trans (min_le_right _ _) (le_of_not_gt h))
      have hc : ¬ 0 ≤ -p₁ * p₂ + q₁ * q₂ := by
        rw [hcond, hn1, hn2, abs_of_pos ha, abs_of_pos hb]; nlinarith only [ha, hb]
      rw [if_neg hc]
  · rw [if_neg him]
    have hdiff : u₂.im - u₁.im < 0 := by
      rcases lt_or_eq_of_le (show u₂.im - u₁.im ≤ 0 by linarith) with hlt | heq
      · exact hlt
      · exfalso; exact him (by linarith)
    have hrc : realCrossing u₁ u₂ ≤ 0 ↔ u₁.re * (-u₂.im) + u₂.re * u₁.im ≤ 0 := by
      unfold realCrossing
      rw [div_nonpos_iff]
      constructor
      · rintro (⟨_, hge⟩ | ⟨hge, _⟩)
        · linarith
        · linarith
      · intro h; exact Or.inl ⟨by linarith, hdiff.le⟩
    by_cases hrc_le : realCrossing u₁ u₂ ≤ 0
    · rw [if_pos hrc_le]
      have h12 : u₁.re * (-u₂.im) + u₂.re * u₁.im ≤ 0 := hrc.mp hrc_le
      split_ifs with hc
      · rfl
      · exfalso
        have hgt : 0 < u₁.re * ‖u₂‖ + u₂.re * ‖u₁‖ := lt_of_not_ge (fun h => hc (hcond.mpr h))
        rcases le_or_gt u₁.re 0 with ha | ha <;> rcases le_or_gt u₂.re 0 with hb | hb
        · nlinarith only [ha, hb, hgt, norm_nonneg u₁, norm_nonneg u₂]
        · have hsq : u₂.re ^ 2 * u₁.im ^ 2 ≤ u₁.re ^ 2 * u₂.im ^ 2 := by
            have hA : 0 ≤ (-u₁.re) * (-u₂.im) - u₂.re * u₁.im := by linarith
            have hB : 0 ≤ (-u₁.re) * (-u₂.im) + u₂.re * u₁.im := by nlinarith only [ha, hb, h1, h2]
            nlinarith only [hA, hB]
          have hsq2 : u₂.re ^ 2 * ‖u₁‖ ^ 2 ≤ u₁.re ^ 2 * ‖u₂‖ ^ 2 := by
            rw [hnorm1, hnorm2]
            have hdiff_id : u₂.re ^ 2 * (u₁.re ^ 2 + u₁.im ^ 2) -
              u₁.re ^ 2 * (u₂.re ^ 2 + u₂.im ^ 2) =
                u₂.re ^ 2 * u₁.im ^ 2 - u₁.re ^ 2 * u₂.im ^ 2 := by ring
            linarith
          have hsum_pos : 0 < u₂.re * ‖u₁‖ + (-u₁.re) * ‖u₂‖ := by
            nlinarith only [hgt, ha, norm_nonneg u₂]
          have hprod := mul_pos hgt hsum_pos
          have hfac : (u₁.re * ‖u₂‖ + u₂.re * ‖u₁‖) * (u₂.re * ‖u₁‖ + (-u₁.re) * ‖u₂‖) =
              u₂.re ^ 2 * ‖u₁‖ ^ 2 - u₁.re ^ 2 * ‖u₂‖ ^ 2 := by ring
          linarith
        · have hsq : u₁.re ^ 2 * u₂.im ^ 2 ≤ u₂.re ^ 2 * u₁.im ^ 2 := by
            have hA : 0 ≤ (-u₂.re) * u₁.im - u₁.re * (-u₂.im) := by linarith
            have hB : 0 ≤ (-u₂.re) * u₁.im + u₁.re * (-u₂.im) := by nlinarith only [ha, hb, h1, h2]
            nlinarith only [hA, hB]
          have hsq2 : u₁.re ^ 2 * ‖u₂‖ ^ 2 ≤ u₂.re ^ 2 * ‖u₁‖ ^ 2 := by
            rw [hnorm1, hnorm2]
            have hdiff_id : u₁.re ^ 2 * (u₂.re ^ 2 + u₂.im ^ 2) -
              u₂.re ^ 2 * (u₁.re ^ 2 + u₁.im ^ 2) =
                u₁.re ^ 2 * u₂.im ^ 2 - u₂.re ^ 2 * u₁.im ^ 2 := by ring
            linarith
          have hsum_pos : 0 < u₁.re * ‖u₂‖ + (-u₂.re) * ‖u₁‖ := by
            nlinarith only [hgt, hb, norm_nonneg u₁]
          have hprod := mul_pos hgt hsum_pos
          have hfac : (u₁.re * ‖u₂‖ + u₂.re * ‖u₁‖) * (u₁.re * ‖u₂‖ + (-u₂.re) * ‖u₁‖) =
              u₁.re ^ 2 * ‖u₂‖ ^ 2 - u₂.re ^ 2 * ‖u₁‖ ^ 2 := by ring
          linarith
        · have hA : u₁.re * (-u₂.im) = 0 := by nlinarith only [ha, hb, h1, h2, h12]
          have hB : u₂.re * u₁.im = 0 := by nlinarith only [ha, hb, h1, h2, h12]
          have hi2 : u₂.im = 0 := by nlinarith only [hA, ha]
          have hi1 : u₁.im = 0 := by nlinarith only [hB, hb]
          linarith
    · rw [if_neg hrc_le]
      have h12 : 0 < u₁.re * (-u₂.im) + u₂.re * u₁.im := lt_of_not_ge (fun h => hrc_le (hrc.mpr h))
      split_ifs with hc
      · -- `hc` implies `u₁.re * ‖u₂‖ + u₂.re * ‖u₁‖ ≤ 0` while `h12` is `> 0`, impossible!
        exfalso
        have hle : u₁.re * ‖u₂‖ + u₂.re * ‖u₁‖ ≤ 0 := hcond.mp hc
        rcases le_or_gt u₁.re 0 with ha | ha <;> rcases le_or_gt u₂.re 0 with hb | hb
        · nlinarith only [ha, hb, h1, h2, h12]
        · have hsq : u₁.re ^ 2 * u₂.im ^ 2 < u₂.re ^ 2 * u₁.im ^ 2 := by
            have hA : 0 < u₂.re * u₁.im - (-u₁.re) * (-u₂.im) := by linarith
            have hB : 0 < u₂.re * u₁.im + (-u₁.re) * (-u₂.im) := by nlinarith only [hA, ha, h2]
            have hprod := mul_pos hA hB
            have hfac : (u₂.re * u₁.im - (-u₁.re) * (-u₂.im)) *
              (u₂.re * u₁.im + (-u₁.re) * (-u₂.im)) =
                u₂.re ^ 2 * u₁.im ^ 2 - u₁.re ^ 2 * u₂.im ^ 2 := by ring
            linarith
          have hsq2 : u₁.re ^ 2 * ‖u₂‖ ^ 2 < u₂.re ^ 2 * ‖u₁‖ ^ 2 := by
            rw [hnorm1, hnorm2]
            have hdiff_id : u₁.re ^ 2 * (u₂.re ^ 2 + u₂.im ^ 2) -
              u₂.re ^ 2 * (u₁.re ^ 2 + u₁.im ^ 2) =
                u₁.re ^ 2 * u₂.im ^ 2 - u₂.re ^ 2 * u₁.im ^ 2 := by ring
            linarith
          have hsum_nn : 0 ≤ u₂.re * ‖u₁‖ + (-u₁.re) * ‖u₂‖ := by
            nlinarith only [ha, hb, norm_nonneg u₁, norm_nonneg u₂]
          nlinarith only [hsq2, hle, hsum_nn]
        · have hsq : u₂.re ^ 2 * u₁.im ^ 2 < u₁.re ^ 2 * u₂.im ^ 2 := by
            have hA : 0 < u₁.re * (-u₂.im) - (-u₂.re) * u₁.im := by linarith
            have hB : 0 < u₁.re * (-u₂.im) + (-u₂.re) * u₁.im := by nlinarith only [hA, hb, h1]
            have hprod := mul_pos hA hB
            have hfac : (u₁.re * (-u₂.im) - (-u₂.re) * u₁.im) *
              (u₁.re * (-u₂.im) + (-u₂.re) * u₁.im) =
                u₁.re ^ 2 * u₂.im ^ 2 - u₂.re ^ 2 * u₁.im ^ 2 := by ring
            linarith
          have hsq2 : u₂.re ^ 2 * ‖u₁‖ ^ 2 < u₁.re ^ 2 * ‖u₂‖ ^ 2 := by
            rw [hnorm1, hnorm2]
            have hdiff_id : u₂.re ^ 2 * (u₁.re ^ 2 + u₁.im ^ 2) -
              u₁.re ^ 2 * (u₂.re ^ 2 + u₂.im ^ 2) =
                u₂.re ^ 2 * u₁.im ^ 2 - u₁.re ^ 2 * u₂.im ^ 2 := by ring
            linarith
          have hsum_nn : 0 ≤ u₁.re * ‖u₂‖ + (-u₂.re) * ‖u₁‖ := by
            nlinarith only [ha, hb, norm_nonneg u₁, norm_nonneg u₂]
          nlinarith only [hsq2, hle, hsum_nn]
        · have hne1 : 0 < ‖u₁‖ := by linarith [re_le_norm u₁, abs_of_pos ha]
          have hne2 : 0 < ‖u₂‖ := by linarith [re_le_norm u₂, abs_of_pos hb]
          nlinarith only [ha, hb, hne1, hne2, hle]
      · rfl

private lemma minSegLe_shift (b : ℝ) (w₁ w₂ : ℂ) :
    minSegLe b w₁ w₂ = minSegLe 0 (w₁ - (b : ℂ)) (w₂ - (b : ℂ)) := by
  unfold minSegLe
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_zero]
  have hsub : w₁ - (b : ℂ) - (w₂ - (b : ℂ)) = w₁ - w₂ := by ring
  rw [hsub]
  by_cases him : w₁.im = w₂.im
  · rw [if_pos him, if_pos him, min_sub_sub_right]; simp only [sub_nonpos]
  · rw [if_neg him, if_neg him]
    have hne : w₂.im - w₁.im ≠ 0 := sub_ne_zero.mpr (Ne.symm him)
    have hrc : realCrossing (w₁ - (b : ℂ)) (w₂ - (b : ℂ)) = realCrossing w₁ w₂ - b := by
      unfold realCrossing
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      field_simp [hne]; ring
    rw [hrc]; simp only [sub_nonpos]

private lemma minSegGe_shift (a : ℝ) (w₁ w₂ : ℂ) :
    minSegGe a w₁ w₂ = minSegGe 0 (w₁ - (a : ℂ)) (w₂ - (a : ℂ)) := by
  rw [← minSegLe_neg, minSegLe_shift (-a)]
  rw [← minSegLe_neg 0]
  have h1 : -w₁ - ((-a : ℝ) : ℂ) = -(w₁ - (a : ℂ)) := by push_cast; ring
  have h2 : -w₂ - ((-a : ℝ) : ℂ) = -(w₂ - (a : ℂ)) := by push_cast; ring
  rw [neg_zero, h1, h2]

/-- The `4π`-cone distance `dMinus` on the left-middle union `P 0 ∪ P 1 ∪ P 2 ∪ P 3`. -/
private noncomputable def dMinus (i : Fin 4) (w₁ : ℂ) (j : Fin 4) (w₂ : ℂ) : ℝ :=
  if i = j then ‖w₁ - w₂‖
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
    minSegLe (2 / 3) w₁ w₂
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then
    minSegGe (2 / 3) w₁ w₂
  else
    ‖w₁ - ((2 / 3 : ℝ) : ℂ)‖ + ‖w₂ - ((2 / 3 : ℝ) : ℂ)‖

private lemma rho_zetaMinus_eq_dMinus (i j : Fin 4) (w₁ w₂ : ℂ)
    (h1 : (i = 0 ∨ i = 3 → 0 ≤ w₁.im) ∧ (i = 1 ∨ i = 2 → w₁.im ≤ 0))
    (h2 : (j = 0 ∨ j = 3 → 0 ≤ w₂.im) ∧ (j = 1 ∨ j = 2 → w₂.im ≤ 0)) :
    rho (zetaMinus i w₁) (zetaMinus j w₂) = dMinus i w₁ j w₂ := by
  have hsq1 := zetaMinus_sq i w₁ h1
  have hsq2 := zetaMinus_sq j w₂ h2
  have hn1 := norm_zetaMinus_sq i w₁ h1
  have hn2 := norm_zetaMinus_sq j w₂ h2
  set u₁ : ℂ := w₁ - ((2 / 3 : ℝ) : ℂ)
  set u₂ : ℂ := w₂ - ((2 / 3 : ℝ) : ℂ)
  have hu_sub : (zetaMinus i w₁) ^ 2 - (zetaMinus j w₂) ^ 2 = w₁ - w₂ := by
    rw [hsq1, hsq2]; ring
  have hu_sub' : u₁ - u₂ = w₁ - w₂ := by dsimp [u₁, u₂]; ring
  have hge_helper : ∀ (v₁ v₂ : ℂ), 0 ≤ v₁.im → v₂.im ≤ 0 →
      (if 0 ≤ Real.sqrt ((‖v₁‖ + v₁.re) / 2) * Real.sqrt ((‖v₂‖ + v₂.re) / 2) -
          Real.sqrt ((‖v₁‖ - v₁.re) / 2) * Real.sqrt ((‖v₂‖ - v₂.re) / 2)
        then ‖v₁ - v₂‖ else ‖v₁‖ + ‖v₂‖) = minSegGe 0 v₁ v₂ := by
    intro v₁ v₂ hv1 hv2
    have hneg := dot_sign_iff_le (-v₂) (-v₁) (by simp [hv2]) (by simp [hv1])
    have hn_v1 : ‖-v₁‖ = ‖v₁‖ := norm_neg v₁
    have hn_v2 : ‖-v₂‖ = ‖v₂‖ := norm_neg v₂
    have hn_sub : ‖-v₂ - -v₁‖ = ‖v₁ - v₂‖ := by rw [show -v₂ - -v₁ = v₁ - v₂ by ring]
    have hmin_ge : minSegLe 0 (-v₂) (-v₁) = minSegGe 0 v₁ v₂ := by
      rw [minSegLe_comm, ← minSegLe_neg 0 v₁ v₂, neg_zero]
    simp only [Complex.neg_re, hn_v1, hn_v2, hn_sub, hmin_ge] at hneg
    convert hneg using 2
    · ring_nf
    · ring
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;>
    simp only [dMinus, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_true, or_false, ↓reduceIte]
  · -- (0, 0)
    unfold rho; rw [hu_sub]
    have hd : 0 ≤ (zetaMinus 0 w₁).re * (zetaMinus 0 w₂).re +
        (zetaMinus 0 w₁).im * (zetaMinus 0 w₂).im := by
      simp only [zetaMinus]; positivity
    rw [if_pos hd]
  · -- (0, 1)
    unfold rho; rw [hu_sub, hn1, hn2, minSegLe_shift (2 / 3) w₁ w₂]
    have :=
      dot_sign_iff_le u₁ u₂ (by simp [u₁, h1.1 (Or.inl rfl)]) (by simp [u₂, h2.2 (Or.inl rfl)])
    rw [hu_sub'] at this
    simpa only [zetaMinus, u₁, u₂, mul_neg, neg_mul] using this
  · -- (0, 2)
    unfold rho; rw [hu_sub, hn1, hn2, minSegGe_shift (2 / 3) w₁ w₂]
    have := hge_helper u₁ u₂ (by simp [u₁, h1.1 (Or.inl rfl)]) (by simp [u₂, h2.2 (Or.inr rfl)])
    rw [hu_sub'] at this
    simpa only [zetaMinus, u₁, u₂, mul_neg, sub_eq_add_neg] using this
  · -- (0, 3)
    unfold rho; rw [hu_sub, hn1, hn2]
    have hd : (zetaMinus 0 w₁).re * (zetaMinus 3 w₂).re +
        (zetaMinus 0 w₁).im * (zetaMinus 3 w₂).im ≤ 0 := by
      simp only [zetaMinus]
      nlinarith [Real.sqrt_nonneg ((‖u₁‖ + u₁.re) / 2), Real.sqrt_nonneg ((‖u₁‖ - u₁.re) / 2),
        Real.sqrt_nonneg ((‖u₂‖ + u₂.re) / 2), Real.sqrt_nonneg ((‖u₂‖ - u₂.re) / 2)]
    split_ifs with hge
    · have h0 : (zetaMinus 0 w₁).re * (zetaMinus 3 w₂).re +
          (zetaMinus 0 w₁).im * (zetaMinus 3 w₂).im = 0 := le_antisymm hd hge
      rw [← hu_sub, norm_sq_sub_sq_of_dot_zero h0, hn1, hn2]
    · rfl
  · -- (1, 0)
    unfold rho; rw [hu_sub, hn1, hn2, minSegLe_comm, minSegLe_shift (2 / 3) w₂ w₁]
    have :=
      dot_sign_iff_le u₂ u₁ (by simp [u₂, h2.1 (Or.inl rfl)]) (by simp [u₁, h1.2 (Or.inl rfl)])
    rw [show u₂ - u₁ = -(w₁ - w₂) by dsimp [u₁, u₂]; ring, norm_neg, add_comm ‖u₂‖ ‖u₁‖] at this
    convert this using 2
    · simp only [zetaMinus, u₁, u₂]; ring_nf
  · -- (1, 1)
    unfold rho; rw [hu_sub]
    have hd : 0 ≤ (zetaMinus 1 w₁).re * (zetaMinus 1 w₂).re +
        (zetaMinus 1 w₁).im * (zetaMinus 1 w₂).im := by
      simp only [zetaMinus, neg_mul_neg]; positivity
    rw [if_pos hd]
  · -- (1, 2)
    unfold rho; rw [hu_sub, hn1, hn2]
    have hd : (zetaMinus 1 w₁).re * (zetaMinus 2 w₂).re +
        (zetaMinus 1 w₁).im * (zetaMinus 2 w₂).im ≤ 0 := by
      simp only [zetaMinus]
      nlinarith [Real.sqrt_nonneg ((‖u₁‖ + u₁.re) / 2), Real.sqrt_nonneg ((‖u₁‖ - u₁.re) / 2),
        Real.sqrt_nonneg ((‖u₂‖ + u₂.re) / 2), Real.sqrt_nonneg ((‖u₂‖ - u₂.re) / 2)]
    split_ifs with hge
    · have h0 : (zetaMinus 1 w₁).re * (zetaMinus 2 w₂).re +
          (zetaMinus 1 w₁).im * (zetaMinus 2 w₂).im = 0 := le_antisymm hd hge
      rw [← hu_sub, norm_sq_sub_sq_of_dot_zero h0, hn1, hn2]
    · rfl
  · -- (1, 3)
    unfold rho; rw [hu_sub, hn1, hn2, minSegGe_comm, minSegGe_shift (2 / 3) w₂ w₁]
    have := hge_helper u₂ u₁ (by simp [u₂, h2.1 (Or.inr rfl)]) (by simp [u₁, h1.2 (Or.inl rfl)])
    rw [show u₂ - u₁ = -(w₁ - w₂) by dsimp [u₁, u₂]; ring, norm_neg, add_comm ‖u₂‖ ‖u₁‖] at this
    convert this using 2
    · simp only [zetaMinus, u₁, u₂]; ring_nf
  · -- (2, 0)
    unfold rho; rw [hu_sub, hn1, hn2, minSegGe_comm, minSegGe_shift (2 / 3) w₂ w₁]
    have := hge_helper u₂ u₁ (by simp [u₂, h2.1 (Or.inl rfl)]) (by simp [u₁, h1.2 (Or.inr rfl)])
    rw [show u₂ - u₁ = -(w₁ - w₂) by dsimp [u₁, u₂]; ring, norm_neg, add_comm ‖u₂‖ ‖u₁‖] at this
    convert this using 2
    · simp only [zetaMinus, u₁, u₂]; ring_nf
  · -- (2, 1)
    unfold rho; rw [hu_sub, hn1, hn2]
    have hd : (zetaMinus 2 w₁).re * (zetaMinus 1 w₂).re +
        (zetaMinus 2 w₁).im * (zetaMinus 1 w₂).im ≤ 0 := by
      simp only [zetaMinus]
      nlinarith [Real.sqrt_nonneg ((‖u₁‖ + u₁.re) / 2), Real.sqrt_nonneg ((‖u₁‖ - u₁.re) / 2),
        Real.sqrt_nonneg ((‖u₂‖ + u₂.re) / 2), Real.sqrt_nonneg ((‖u₂‖ - u₂.re) / 2)]
    split_ifs with hge
    · have h0 : (zetaMinus 2 w₁).re * (zetaMinus 1 w₂).re +
          (zetaMinus 2 w₁).im * (zetaMinus 1 w₂).im = 0 := le_antisymm hd hge
      rw [← hu_sub, norm_sq_sub_sq_of_dot_zero h0, hn1, hn2]
    · rfl
  · -- (2, 2)
    unfold rho; rw [hu_sub]
    have hd : 0 ≤ (zetaMinus 2 w₁).re * (zetaMinus 2 w₂).re +
        (zetaMinus 2 w₁).im * (zetaMinus 2 w₂).im := by
      simp only [zetaMinus, neg_mul_neg]; positivity
    rw [if_pos hd]
  · -- (2, 3)
    unfold rho; rw [hu_sub, hn1, hn2, minSegLe_comm, minSegLe_shift (2 / 3) w₂ w₁]
    have :=
      dot_sign_iff_le u₂ u₁ (by simp [u₂, h2.1 (Or.inr rfl)]) (by simp [u₁, h1.2 (Or.inr rfl)])
    rw [show u₂ - u₁ = -(w₁ - w₂) by dsimp [u₁, u₂]; ring, norm_neg, add_comm ‖u₂‖ ‖u₁‖] at this
    convert this using 2
    · simp only [zetaMinus, u₁, u₂]; ring_nf
  · -- (3, 0)
    unfold rho; rw [hu_sub, hn1, hn2]
    have hd : (zetaMinus 3 w₁).re * (zetaMinus 0 w₂).re +
        (zetaMinus 3 w₁).im * (zetaMinus 0 w₂).im ≤ 0 := by
      simp only [zetaMinus]
      nlinarith [Real.sqrt_nonneg ((‖u₁‖ + u₁.re) / 2), Real.sqrt_nonneg ((‖u₁‖ - u₁.re) / 2),
        Real.sqrt_nonneg ((‖u₂‖ + u₂.re) / 2), Real.sqrt_nonneg ((‖u₂‖ - u₂.re) / 2)]
    split_ifs with hge
    · have h0 : (zetaMinus 3 w₁).re * (zetaMinus 0 w₂).re +
          (zetaMinus 3 w₁).im * (zetaMinus 0 w₂).im = 0 := le_antisymm hd hge
      rw [← hu_sub, norm_sq_sub_sq_of_dot_zero h0, hn1, hn2]
    · rfl
  · -- (3, 1)
    unfold rho; rw [hu_sub, hn1, hn2, minSegGe_shift (2 / 3) w₁ w₂]
    have := hge_helper u₁ u₂ (by simp [u₁, h1.1 (Or.inr rfl)]) (by simp [u₂, h2.2 (Or.inl rfl)])
    rw [hu_sub'] at this
    convert this using 2
    · simp only [zetaMinus, u₁, u₂]; ring_nf
  · -- (3, 2)
    unfold rho; rw [hu_sub, hn1, hn2, minSegLe_shift (2 / 3) w₁ w₂]
    have :=
      dot_sign_iff_le u₁ u₂ (by simp [u₁, h1.1 (Or.inr rfl)]) (by simp [u₂, h2.2 (Or.inr rfl)])
    rw [hu_sub'] at this
    convert this using 2
    · simp only [zetaMinus, u₁, u₂]; ring_nf
  · -- (3, 3)
    unfold rho; rw [hu_sub]
    have hd : 0 ≤ (zetaMinus 3 w₁).re * (zetaMinus 3 w₂).re +
        (zetaMinus 3 w₁).im * (zetaMinus 3 w₂).im := by
      simp only [zetaMinus, neg_mul_neg]; positivity
    rw [if_pos hd]

private lemma dMinus_triangle (i j k : Fin 4) (w₁ w₂ w₃ : ℂ)
    (h1 : (i = 0 ∨ i = 3 → 0 ≤ w₁.im) ∧ (i = 1 ∨ i = 2 → w₁.im ≤ 0))
    (h2 : (j = 0 ∨ j = 3 → 0 ≤ w₂.im) ∧ (j = 1 ∨ j = 2 → w₂.im ≤ 0))
    (h3 : (k = 0 ∨ k = 3 → 0 ≤ w₃.im) ∧ (k = 1 ∨ k = 2 → w₃.im ≤ 0)) :
    dMinus i w₁ k w₃ ≤ dMinus i w₁ j w₂ + dMinus j w₂ k w₃ := by
  rw [← rho_zetaMinus_eq_dMinus i k w₁ w₃ h1 h3,
    ← rho_zetaMinus_eq_dMinus i j w₁ w₂ h1 h2,
    ← rho_zetaMinus_eq_dMinus j k w₂ w₃ h2 h3]
  exact rho_triangle _ _ _

/-- Helper for evaluating `minSegLe` / `minSegGe` / `minSegIcc` when `w₁` is real. -/
private lemma minSegLe_of_real_le {b : ℝ} {w₁ w₂ : ℂ} (h1im : w₁.im = 0) (h1re : w₁.re ≤ b) :
    minSegLe b w₁ w₂ = ‖w₁ - w₂‖ := by
  unfold minSegLe
  by_cases him : w₁.im = w₂.im
  · rw [if_pos him, if_pos (le_trans (min_le_left _ _) h1re)]
  · rw [if_neg him]
    have hrc : realCrossing w₁ w₂ = w₁.re := by
      unfold realCrossing
      rw [h1im, zero_mul, sub_zero, sub_zero]
      have hne : w₂.im ≠ 0 := fun h => him (h1im.trans h.symm)
      field_simp [hne]
    rw [hrc, if_pos h1re]

private lemma minSegGe_of_real_ge {a : ℝ} {w₁ w₂ : ℂ} (h1im : w₁.im = 0) (h1re : a ≤ w₁.re) :
    minSegGe a w₁ w₂ = ‖w₁ - w₂‖ := by
  rw [← minSegLe_neg]
  have h := minSegLe_of_real_le (b := -a) (w₁ := -w₁) (w₂ := -w₂) (by simp [h1im]) (by simp [h1re])
  rwa [show -w₁ - -w₂ = -(w₁ - w₂) by ring, norm_neg] at h

private lemma minSegLe_of_real_ge {b : ℝ} {w₁ w₂ : ℂ} (h1im : w₁.im = 0) (h1re : b ≤ w₁.re) :
    minSegLe b w₁ w₂ = ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖ := by
  unfold minSegLe
  by_cases him : w₁.im = w₂.im
  · have h2im : w₂.im = 0 := him.symm.trans h1im
    rw [if_pos him]
    split_ifs with hmin
    · rcases min_cases w₁.re w₂.re with ⟨hm, _⟩ | ⟨hm, _⟩
      · have heq : w₁ = (b : ℂ) := Complex.ext (by simp; linarith) (by simp [h1im])
        rw [heq, sub_self, norm_zero, zero_add, norm_sub_rev]
      · have h2re : w₂.re ≤ b := by linarith
        have hsub1 : ‖w₁ - w₂‖ = w₁.re - w₂.re := by
          rw [show w₁ - w₂ = ((w₁.re - w₂.re : ℝ) : ℂ) by apply Complex.ext <;> simp [h1im, h2im],
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have hsub2 : ‖w₁ - (b : ℂ)‖ = w₁.re - b := by
          rw [show w₁ - (b : ℂ) = ((w₁.re - b : ℝ) : ℂ) by apply Complex.ext <;> simp [h1im],
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have hsub3 : ‖w₂ - (b : ℂ)‖ = b - w₂.re := by
          rw [show w₂ - (b : ℂ) = ((w₂.re - b : ℝ) : ℂ) by apply Complex.ext <;> simp [h2im],
            Complex.norm_real, Real.norm_of_nonpos (by linarith)]
          ring
        linarith
    · rfl
  · rw [if_neg him]
    have hrc : realCrossing w₁ w₂ = w₁.re := by
      unfold realCrossing
      rw [h1im, zero_mul, sub_zero, sub_zero]
      have hne : w₂.im ≠ 0 := fun h => him (h1im.trans h.symm)
      field_simp [hne]
    rw [hrc]
    split_ifs with hle
    · have heq : w₁ = (b : ℂ) := Complex.ext (le_antisymm hle h1re) (by simp [h1im])
      rw [heq, sub_self, norm_zero, zero_add, norm_sub_rev]
    · rfl

private lemma minSegGe_of_real_le {a : ℝ} {w₁ w₂ : ℂ} (h1im : w₁.im = 0) (h1re : w₁.re ≤ a) :
    minSegGe a w₁ w₂ = ‖w₁ - (a : ℂ)‖ + ‖w₂ - (a : ℂ)‖ := by
  rw [← minSegLe_neg]
  have h := minSegLe_of_real_ge (b := -a) (w₁ := -w₁) (w₂ := -w₂) (by simp [h1im]) (by simp [h1re])
  rwa [show -w₁ - ((-a : ℝ) : ℂ) = -(w₁ - (a : ℂ)) by push_cast; ring,
    show -w₂ - ((-a : ℝ) : ℂ) = -(w₂ - (a : ℂ)) by push_cast; ring, norm_neg, norm_neg] at h

private lemma minSegIcc_of_real_mem {a b : ℝ} (hab : a ≤ b) {w₁ w₂ : ℂ} (h1im : w₁.im = 0)
    (ha : a ≤ w₁.re) (hb : w₁.re ≤ b) :
    minSegIcc a b w₁ w₂ = ‖w₁ - w₂‖ := by
  rw [minSegIcc_eq_max hab, minSegLe_of_real_le h1im hb, minSegGe_of_real_ge h1im ha, max_self]

private lemma minSegIcc_of_real_ge {a b : ℝ} (hab : a ≤ b) {w₁ w₂ : ℂ} (h1im : w₁.im = 0)
    (hb : b ≤ w₁.re) :
    minSegIcc a b w₁ w₂ = ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖ := by
  rw [minSegIcc_eq_max hab, minSegLe_of_real_ge h1im hb, minSegGe_of_real_ge h1im (le_trans hab hb)]
  have htri : ‖w₁ - w₂‖ ≤ ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖ := by
    calc ‖w₁ - w₂‖ = ‖(w₁ - (b : ℂ)) + ((b : ℂ) - w₂)‖ := by ring_nf
      _ ≤ ‖w₁ - (b : ℂ)‖ + ‖(b : ℂ) - w₂‖ := norm_add_le _ _
      _ = ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖ := by rw [norm_sub_rev (b : ℂ) w₂]
  exact max_eq_left htri

private lemma P_inter_info :
    (∀ z, z ∈ P 0 → z ∈ P 1 → (cubicMap z).im = 0 ∧ (cubicMap z).re ≤ 2 / 3) ∧
    (∀ z, z ∈ P 0 → z ∈ P 2 → (cubicMap z).im = 0 ∧ 2 / 3 ≤ (cubicMap z).re) ∧
    (∀ z, z ∈ P 1 → z ∈ P 3 → (cubicMap z).im = 0 ∧ 2 / 3 ≤ (cubicMap z).re) ∧
    (∀ z, z ∈ P 2 → z ∈ P 3 → (cubicMap z).im = 0 ∧ -(2 / 3) ≤ (cubicMap z).re ∧
      (cubicMap z).re ≤ 2 / 3) ∧
    (∀ z, z ∈ P 2 → z ∈ P 4 → (cubicMap z).im = 0 ∧ (cubicMap z).re ≤ -(2 / 3)) ∧
    (∀ z, z ∈ P 3 → z ∈ P 5 → (cubicMap z).im = 0 ∧ (cubicMap z).re ≤ -(2 / 3)) ∧
    (∀ z, z ∈ P 4 → z ∈ P 5 → (cubicMap z).im = 0 ∧ -(2 / 3) ≤ (cubicMap z).re) ∧
    (∀ z, z ∈ P 0 → z ∈ P 3 → z = -1) ∧
    (∀ z, z ∈ P 1 → z ∈ P 2 → z = -1) ∧
    (∀ z, z ∈ P 2 → z ∈ P 5 → z = 1) ∧
    (∀ z, z ∈ P 3 → z ∈ P 4 → z = 1) ∧
    (∀ z, z ∈ P 0 → z ∈ P 4 → False) ∧
    (∀ z, z ∈ P 0 → z ∈ P 5 → False) ∧
    (∀ z, z ∈ P 1 → z ∈ P 4 → False) ∧
    (∀ z, z ∈ P 1 → z ∈ P 5 → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z h0 h1
    have hy : z.im = 0 := le_antisymm h1.2.1 h0.2.1
    have hx : z.re ≤ -1 := by nlinarith [h0.1, h0.2.2, hy]
    refine ⟨by rw [cubicMap_im, hy, zero_mul], ?_⟩
    rw [cubicMap_re, hy]; nlinarith [sq_nonneg (z.re + 1)]
  · intro z h0 h2
    have hhyp : z.re ^ 2 - z.im ^ 2 / 3 = 1 := le_antisymm h2.2 h0.2.2
    have hx : z.re ≤ -1 := by nlinarith [h0.1, h0.2.2, sq_nonneg z.im]
    refine ⟨by rw [cubicMap_im, hhyp]; ring, ?_⟩
    rw [cubicMap_re]
    have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
    rw [hy2]; nlinarith [sq_nonneg (z.re + 1)]
  · intro z h1 h3
    have hhyp : z.re ^ 2 - z.im ^ 2 / 3 = 1 := le_antisymm h3.2 h1.2.2
    have hx : z.re ≤ -1 := by nlinarith [h1.1, h1.2.2, sq_nonneg z.im]
    refine ⟨by rw [cubicMap_im, hhyp]; ring, ?_⟩
    rw [cubicMap_re]
    have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
    rw [hy2]; nlinarith [sq_nonneg (z.re + 1)]
  · intro z h2 h3
    have hy : z.im = 0 := le_antisymm h3.1 h2.1
    have hx1 : -1 ≤ z.re := by nlinarith [h2.2, hy]
    have hx2 : z.re ≤ 1 := by nlinarith [h2.2, hy]
    refine ⟨by rw [cubicMap_im, hy, zero_mul], ?_, ?_⟩
    · rw [cubicMap_re, hy]; nlinarith [sq_nonneg (z.re - 1)]
    · rw [cubicMap_re, hy]; nlinarith [sq_nonneg (z.re + 1)]
  · intro z h2 h4
    have hhyp : z.re ^ 2 - z.im ^ 2 / 3 = 1 := le_antisymm h2.2 h4.2.2
    have hx : 1 ≤ z.re := by nlinarith [h4.1, h4.2.2, sq_nonneg z.im]
    refine ⟨by rw [cubicMap_im, hhyp]; ring, ?_⟩
    rw [cubicMap_re]
    have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
    rw [hy2]; nlinarith [sq_nonneg (z.re - 1)]
  · intro z h3 h5
    have hhyp : z.re ^ 2 - z.im ^ 2 / 3 = 1 := le_antisymm h3.2 h5.2.2
    have hx : 1 ≤ z.re := by nlinarith [h5.1, h5.2.2, sq_nonneg z.im]
    refine ⟨by rw [cubicMap_im, hhyp]; ring, ?_⟩
    rw [cubicMap_re]
    have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
    rw [hy2]; nlinarith [sq_nonneg (z.re - 1)]
  · intro z h4 h5
    have hy : z.im = 0 := le_antisymm h5.2.1 h4.2.1
    have hx : 1 ≤ z.re := by nlinarith [h4.1, h4.2.2, hy]
    refine ⟨by rw [cubicMap_im, hy, zero_mul], ?_⟩
    rw [cubicMap_re, hy]; nlinarith [sq_nonneg (z.re - 1)]
  · intro z h0 h3
    have hy : z.im = 0 := le_antisymm h3.1 h0.2.1
    have hhyp : z.re ^ 2 = 1 := by nlinarith [h0.2.2, h3.2, hy]
    apply Complex.ext
    · simp; nlinarith [h0.1]
    · simp [hy]
  · intro z h1 h2
    have hy : z.im = 0 := le_antisymm h1.2.1 h2.1
    have hhyp : z.re ^ 2 = 1 := by nlinarith [h1.2.2, h2.2, hy]
    apply Complex.ext
    · simp; nlinarith [h1.1]
    · simp [hy]
  · intro z h2 h5
    have hy : z.im = 0 := le_antisymm h5.2.1 h2.1
    have hhyp : z.re ^ 2 = 1 := by nlinarith [h5.2.2, h2.2, hy]
    apply Complex.ext
    · simp; nlinarith [h5.1]
    · simp [hy]
  · intro z h3 h4
    have hy : z.im = 0 := le_antisymm h3.1 h4.2.1
    have hhyp : z.re ^ 2 = 1 := by nlinarith [h4.2.2, h3.2, hy]
    apply Complex.ext
    · simp; nlinarith [h4.1]
    · simp [hy]
  · intro z h0 h4; nlinarith [h0.1, h4.1, h0.2.2, sq_nonneg z.im]
  · intro z h0 h5; nlinarith [h0.1, h5.1, h0.2.2, sq_nonneg z.im]
  · intro z h1 h4; nlinarith [h1.1, h4.1, h1.2.2, sq_nonneg z.im]
  · intro z h1 h5; nlinarith [h1.1, h5.1, h1.2.2, sq_nonneg z.im]

private lemma norm_add_two_thirds_of_ge {w : ℂ} (him : w.im = 0) (hre : 2 / 3 ≤ w.re) :
    ‖w + ((2 / 3 : ℝ) : ℂ)‖ = ‖w - ((2 / 3 : ℝ) : ℂ)‖ + 4 / 3 := by
  have h1 : ‖w + ((2 / 3 : ℝ) : ℂ)‖ = w.re + 2 / 3 := by
    rw [show w + ((2 / 3 : ℝ) : ℂ) = ((w.re + 2 / 3 : ℝ) : ℂ) by apply Complex.ext <;> simp [him],
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h2 : ‖w - ((2 / 3 : ℝ) : ℂ)‖ = w.re - 2 / 3 := by
    rw [show w - ((2 / 3 : ℝ) : ℂ) = ((w.re - 2 / 3 : ℝ) : ℂ) by apply Complex.ext <;> simp [him],
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

private lemma distPiece_01 {w₁ w₂ : ℂ} (j : Fin 6) (him : w₁.im = 0) (hre : w₁.re ≤ 2 / 3) :
    distPiece 0 w₁ j w₂ = distPiece 1 w₁ j w₂ := by
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_true, or_false, ↓reduceIte]
  · exact (minSegLe_of_real_le him hre).symm
  · exact minSegLe_of_real_le him hre
  · exact minSegGe_of_real_le him hre
  · exact (minSegGe_of_real_le him hre).symm

private lemma distPiece_02 {w₁ w₂ : ℂ} (j : Fin 6) (him : w₁.im = 0) (hre : 2 / 3 ≤ w₁.re) :
    distPiece 0 w₁ j w₂ = distPiece 2 w₁ j w₂ := by
  have hshift := norm_add_two_thirds_of_ge him hre
  have hcast : ((-(2 / 3) : ℝ) : ℂ) = -((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_true, or_false, ↓reduceIte]
  · exact (minSegGe_of_real_ge him hre).symm
  · exact minSegLe_of_real_ge him hre
  · exact minSegGe_of_real_ge him hre
  · exact (minSegIcc_of_real_ge (by norm_num) him hre).symm
  · rw [minSegLe_of_real_ge him (by linarith), hcast, sub_neg_eq_add, sub_neg_eq_add, hshift]
  · rw [hshift]

private lemma distPiece_13 {w₁ w₂ : ℂ} (j : Fin 6) (him : w₁.im = 0) (hre : 2 / 3 ≤ w₁.re) :
    distPiece 1 w₁ j w₂ = distPiece 3 w₁ j w₂ := by
  have hshift := norm_add_two_thirds_of_ge him hre
  have hcast : ((-(2 / 3) : ℝ) : ℂ) = -((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_true, or_false, ↓reduceIte]
  · exact minSegLe_of_real_ge him hre
  · exact (minSegGe_of_real_ge him hre).symm
  · exact (minSegIcc_of_real_ge (by norm_num) him hre).symm
  · exact minSegGe_of_real_ge him hre
  · rw [hshift]
  · rw [minSegLe_of_real_ge him (by linarith), hcast, sub_neg_eq_add, sub_neg_eq_add, hshift]

private lemma distPiece_23 {w₁ w₂ : ℂ} (j : Fin 6) (him : w₁.im = 0)
    (hlo : -(2 / 3) ≤ w₁.re) (hhi : w₁.re ≤ 2 / 3) :
    distPiece 2 w₁ j w₂ = distPiece 3 w₁ j w₂ := by
  have hcast : ((-(2 / 3) : ℝ) : ℂ) = -((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_true, or_false, ↓reduceIte]
  · exact minSegGe_of_real_le him hhi
  · exact (minSegGe_of_real_le him hhi).symm
  · exact (minSegIcc_of_real_mem (by norm_num) him hlo hhi).symm
  · exact minSegIcc_of_real_mem (by norm_num) him hlo hhi
  · rw [minSegLe_of_real_ge him hlo, hcast, sub_neg_eq_add, sub_neg_eq_add]
  · rw [minSegLe_of_real_ge him hlo, hcast, sub_neg_eq_add, sub_neg_eq_add]

private lemma distPiece_change_left {z₁ : ℂ} {i i' j : Fin 6} {w₂ : ℂ}
    (h1 : z₁ ∈ P i) (h1' : z₁ ∈ P i') :
    distPiece i (cubicMap z₁) j w₂ = distPiece i' (cubicMap z₁) j w₂ := by
  have hsym : ∀ a b : Fin 6, a < b → z₁ ∈ P a → z₁ ∈ P b →
      distPiece a (cubicMap z₁) j w₂ = distPiece b (cubicMap z₁) j w₂ := by
    intro a b hlt ha hb
    have hi := P_inter_info
    rcases fin6_eq a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_eq b with rfl | rfl | rfl | rfl | rfl | rfl <;> try (exfalso; revert hlt; decide)
    · rcases hi.1 z₁ ha hb with ⟨h1, h2⟩; exact distPiece_01 j h1 h2
    · rcases hi.2.1 z₁ ha hb with ⟨h1, h2⟩; exact distPiece_02 j h1 h2
    · have hz := hi.2.2.2.2.2.2.2.1 z₁ ha hb; subst hz
      exact
        (distPiece_01 j (by rw [cubicMap_neg_one]; simp) (by rw [cubicMap_neg_one]; norm_num)).trans
        (distPiece_13 j (by rw [cubicMap_neg_one]; simp) (by rw [cubicMap_neg_one]; norm_num))
    · exact False.elim (hi.2.2.2.2.2.2.2.2.2.2.2.1 z₁ ha hb)
    · exact False.elim (hi.2.2.2.2.2.2.2.2.2.2.2.2.1 z₁ ha hb)
    · have hz := hi.2.2.2.2.2.2.2.2.1 z₁ ha hb; subst hz
      exact
        (distPiece_01 j (by rw [cubicMap_neg_one]; simp)
          (by rw [cubicMap_neg_one]; norm_num)).symm.trans
        (distPiece_02 j (by rw [cubicMap_neg_one]; simp) (by rw [cubicMap_neg_one]; norm_num))
    · rcases hi.2.2.1 z₁ ha hb with ⟨h1, h2⟩; exact distPiece_13 j h1 h2
    · exact False.elim (hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z₁ ha hb)
    · exact False.elim (hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2 z₁ ha hb)
    · rcases hi.2.2.2.1 z₁ ha hb with ⟨h1, h2, h3⟩; exact distPiece_23 j h1 h2 h3
    · rcases hi.2.2.2.2.1 z₁ ha hb with ⟨h1, h2⟩
      rw [← distPiece_neg 2, ← distPiece_neg 4]
      exact (distPiece_13 (negIdx j) (by simp [h1]) (by simp; linarith)).symm
    · have hz := hi.2.2.2.2.2.2.2.2.2.1 z₁ ha hb; subst hz
      have h23 := distPiece_23 (w₁ := cubicMap 1) (w₂ := w₂) j (by rw [cubicMap_one]; simp)
        (by rw [cubicMap_one]; norm_num) (by rw [cubicMap_one]; norm_num)
      have h35 : distPiece 3 (cubicMap 1) j w₂ = distPiece 5 (cubicMap 1) j w₂ := by
        rw [← distPiece_neg 3, ← distPiece_neg 5]
        exact (distPiece_02 (negIdx j) (by rw [cubicMap_one]; simp)
          (by rw [cubicMap_one]; norm_num)).symm
      exact h23.trans h35
    · have hz := hi.2.2.2.2.2.2.2.2.2.2.1 z₁ ha hb; subst hz
      have h32 := (distPiece_23 (w₁ := cubicMap 1) (w₂ := w₂) j (by rw [cubicMap_one]; simp)
        (by rw [cubicMap_one]; norm_num) (by rw [cubicMap_one]; norm_num)).symm
      have h24 : distPiece 2 (cubicMap 1) j w₂ = distPiece 4 (cubicMap 1) j w₂ := by
        rw [← distPiece_neg 2, ← distPiece_neg 4]
        exact (distPiece_13 (negIdx j) (by rw [cubicMap_one]; simp)
          (by rw [cubicMap_one]; norm_num)).symm
      exact h32.trans h24
    · rcases hi.2.2.2.2.2.1 z₁ ha hb with ⟨h1, h2⟩
      rw [← distPiece_neg 3, ← distPiece_neg 5]
      exact (distPiece_02 (negIdx j) (by simp [h1]) (by simp; linarith)).symm
    · rcases hi.2.2.2.2.2.2.1 z₁ ha hb with ⟨h1, h2⟩
      rw [← distPiece_neg 4, ← distPiece_neg 5]
      exact (distPiece_01 (negIdx j) (by simp [h1]) (by simp; linarith)).symm
  rcases lt_trichotomy i i' with hlt | rfl | hgt
  · exact hsym i i' hlt h1 h1'
  · rfl
  · exact (hsym i' i hgt h1' h1).symm

private lemma explicitDist_eq_distPiece {z₁ z₂ : ℂ} {i j : Fin 6}
    (h1 : z₁ ∈ P i) (h2 : z₂ ∈ P j) :
    explicitDist z₁ z₂ = distPiece i (cubicMap z₁) j (cubicMap z₂) := by
  unfold explicitDist
  rw [distPiece_change_left (mem_P_pieceIdx z₁) h1,
    distPiece_symm, distPiece_change_left (mem_P_pieceIdx z₂) h2, distPiece_symm]

private lemma explicitDist_symm (z₁ z₂ : ℂ) : explicitDist z₁ z₂ = explicitDist z₂ z₁ := by
  unfold explicitDist
  exact distPiece_symm _ _ _ _

private lemma explicitDist_neg (z₁ z₂ : ℂ) : explicitDist (-z₁) (-z₂) = explicitDist z₁ z₂ := by
  rw [explicitDist_eq_distPiece ((neg_mem_P_iff (pieceIdx z₁) z₁).mpr (mem_P_pieceIdx z₁))
      ((neg_mem_P_iff (pieceIdx z₂) z₂).mpr (mem_P_pieceIdx z₂)),
    cubicMap_neg, cubicMap_neg, distPiece_neg]
  rfl

private lemma explicitDist_eq_norm_sub_of_mem_P {k : Fin 6} {z₁ z₂ : ℂ}
    (h1 : z₁ ∈ P k) (h2 : z₂ ∈ P k) :
    explicitDist z₁ z₂ = ‖cubicMap z₁ - cubicMap z₂‖ := by
  rw [explicitDist_eq_distPiece h1 h2]
  simp [distPiece]

private lemma norm_sub_le_distPiece (i : Fin 6) (w₁ : ℂ) (j : Fin 6) (w₂ : ℂ) :
    ‖w₁ - w₂‖ ≤ distPiece i w₁ j w₂ := by
  have htri_p : ‖w₁ - w₂‖ ≤ ‖w₁ - ((2 / 3 : ℝ) : ℂ)‖ + ‖w₂ - ((2 / 3 : ℝ) : ℂ)‖ := by
    calc ‖w₁ - w₂‖ = ‖(w₁ - ((2 / 3 : ℝ) : ℂ)) + (((2 / 3 : ℝ) : ℂ) - w₂)‖ := by ring_nf
      _ ≤ ‖w₁ - ((2 / 3 : ℝ) : ℂ)‖ + ‖((2 / 3 : ℝ) : ℂ) - w₂‖ := norm_add_le _ _
      _ = ‖w₁ - ((2 / 3 : ℝ) : ℂ)‖ + ‖w₂ - ((2 / 3 : ℝ) : ℂ)‖ := by
        rw [norm_sub_rev ((2 / 3 : ℝ) : ℂ) w₂]
  have htri_m : ‖w₁ - w₂‖ ≤ ‖w₁ + ((2 / 3 : ℝ) : ℂ)‖ + ‖w₂ + ((2 / 3 : ℝ) : ℂ)‖ := by
    calc ‖w₁ - w₂‖ = ‖(w₁ + ((2 / 3 : ℝ) : ℂ)) - (w₂ + ((2 / 3 : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ ‖w₁ + ((2 / 3 : ℝ) : ℂ)‖ + ‖w₂ + ((2 / 3 : ℝ) : ℂ)‖ := norm_sub_le _ _
  have htri_pm : ‖w₁ - w₂‖ ≤ ‖w₁ - ((2 / 3 : ℝ) : ℂ)‖ + 4 / 3 + ‖w₂ + ((2 / 3 : ℝ) : ℂ)‖ := by
    have h43 : ‖((2 / 3 : ℝ) : ℂ) + ((2 / 3 : ℝ) : ℂ)‖ = 4 / 3 := by
      rw [← Complex.ofReal_add, Complex.norm_real]; norm_num
    calc ‖w₁ - w₂‖ = ‖(w₁ - ((2 / 3 : ℝ) : ℂ)) + (((2 / 3 : ℝ) : ℂ) + ((2 / 3 : ℝ) : ℂ)) -
            (w₂ + ((2 / 3 : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ ‖(w₁ - ((2 / 3 : ℝ) : ℂ)) + (((2 / 3 : ℝ) : ℂ) + ((2 / 3 : ℝ) : ℂ))‖ +
            ‖w₂ + ((2 / 3 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖w₁ - ((2 / 3 : ℝ) : ℂ)‖ + ‖((2 / 3 : ℝ) : ℂ) + ((2 / 3 : ℝ) : ℂ)‖ +
            ‖w₂ + ((2 / 3 : ℝ) : ℂ)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by rw [h43]
  have htri_mp : ‖w₁ - w₂‖ ≤ ‖w₁ + ((2 / 3 : ℝ) : ℂ)‖ + 4 / 3 + ‖w₂ - ((2 / 3 : ℝ) : ℂ)‖ := by
    have h43 : ‖((2 / 3 : ℝ) : ℂ) + ((2 / 3 : ℝ) : ℂ)‖ = 4 / 3 := by
      rw [← Complex.ofReal_add, Complex.norm_real]; norm_num
    calc ‖w₁ - w₂‖ = ‖(w₁ + ((2 / 3 : ℝ) : ℂ)) - (((2 / 3 : ℝ) : ℂ) + ((2 / 3 : ℝ) : ℂ)) -
            (w₂ - ((2 / 3 : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ ‖(w₁ + ((2 / 3 : ℝ) : ℂ)) - (((2 / 3 : ℝ) : ℂ) + ((2 / 3 : ℝ) : ℂ))‖ +
            ‖w₂ - ((2 / 3 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖w₁ + ((2 / 3 : ℝ) : ℂ)‖ + ‖((2 / 3 : ℝ) : ℂ) + ((2 / 3 : ℝ) : ℂ)‖ +
            ‖w₂ - ((2 / 3 : ℝ) : ℂ)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = _ := by rw [h43]
  have htri_icc : ‖w₁ - w₂‖ ≤ minSegIcc (-(2 / 3)) (2 / 3) w₁ w₂ := by
    rw [minSegIcc_eq_max (by norm_num)]
    exact le_trans (norm_sub_le_minSegLe _ _ _) (le_max_left _ _)
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_true, or_false, ↓reduceIte] <;>
    first
    | exact le_rfl
    | exact norm_sub_le_minSegLe _ _ _
    | exact norm_sub_le_minSegGe _ _ _
    | exact htri_icc
    | exact htri_p
    | exact htri_m
    | exact htri_pm
    | exact htri_mp

private lemma explicitDist_nonneg (z₁ z₂ : ℂ) : 0 ≤ explicitDist z₁ z₂ :=
  le_trans (norm_nonneg _) (norm_sub_le_distPiece _ _ _ _)

private lemma P_real_boundary_mem (k : Fin 6) (z : ℂ) (hz : z ∈ P k) (him : (cubicMap z).im = 0) :
    ((k = 0 ∨ k = 1) → (cubicMap z).re ≤ 2 / 3 → z ∈ P 0 ∧ z ∈ P 1) ∧
    ((k = 0 ∨ k = 2) → 2 / 3 ≤ (cubicMap z).re → z ∈ P 0 ∧ z ∈ P 2) ∧
    ((k = 1 ∨ k = 3) → 2 / 3 ≤ (cubicMap z).re → z ∈ P 1 ∧ z ∈ P 3) ∧
    ((k = 2 ∨ k = 3) → -(2 / 3) ≤ (cubicMap z).re → (cubicMap z).re ≤ 2 / 3 →
      z ∈ P 2 ∧ z ∈ P 3) ∧
    ((k = 2 ∨ k = 4) → (cubicMap z).re ≤ -(2 / 3) → z ∈ P 2 ∧ z ∈ P 4) ∧
    ((k = 3 ∨ k = 5) → (cubicMap z).re ≤ -(2 / 3) → z ∈ P 3 ∧ z ∈ P 5) ∧
    ((k = 4 ∨ k = 5) → -(2 / 3) ≤ (cubicMap z).re → z ∈ P 4 ∧ z ∈ P 5) := by
  -- From `cubicMap_im z = 0`, either `z.im = 0` or `z.re^2 - z.im^2/3 = 1`!
  rw [cubicMap_im] at him
  have hfac := mul_eq_zero.mp him
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (rfl | rfl) hre
    · rcases hfac with hy | hhyp
      · exact ⟨hz, ⟨hz.1, by linarith, hz.2.2⟩⟩
      · have hx : z.re ≤ -1 := by nlinarith [hz.1, hz.2.2, sq_nonneg z.im]
        have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
        rw [cubicMap_re, hy2] at hre
        have hx1 : z.re = -1 := by nlinarith [sq_nonneg (z.re + 1)]
        have hy0 : z.im = 0 := by nlinarith
        exact ⟨hz, ⟨hz.1, by linarith, hz.2.2⟩⟩
    · rcases hfac with hy | hhyp
      · exact ⟨⟨hz.1, by linarith, hz.2.2⟩, hz⟩
      · have hx : z.re ≤ -1 := by nlinarith [hz.1, hz.2.2, sq_nonneg z.im]
        have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
        rw [cubicMap_re, hy2] at hre
        have hx1 : z.re = -1 := by nlinarith [sq_nonneg (z.re + 1)]
        have hy0 : z.im = 0 := by nlinarith
        exact ⟨⟨hz.1, by linarith, hz.2.2⟩, hz⟩
  · rintro (rfl | rfl) hre
    · rcases hfac with hy | hhyp
      · have hx : z.re ≤ -1 := by nlinarith [hz.1, hz.2.2, hy]
        rw [cubicMap_re, hy] at hre
        have hx1 : z.re = -1 := by nlinarith [sq_nonneg (z.re + 1)]
        exact ⟨hz, ⟨hz.2.1, by nlinarith⟩⟩
      · exact ⟨hz, ⟨hz.2.1, by linarith⟩⟩
    · rcases hfac with hy | hhyp
      · have hx1 : -1 ≤ z.re := by nlinarith [hz.2, hy]
        have hx2 : z.re ≤ 1 := by nlinarith [hz.2, hy]
        rw [cubicMap_re, hy] at hre
        have hx : z.re = -1 := by nlinarith [sq_nonneg (z.re + 1)]
        exact ⟨⟨by linarith, hz.1, by nlinarith⟩, hz⟩
      · have hx_ne : z.re ^ 2 ≥ 1 := by nlinarith [sq_nonneg z.im]
        have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
        rw [cubicMap_re, hy2] at hre
        have hx_le : z.re ≤ 0 := by nlinarith
        exact ⟨⟨hx_le, hz.1, by linarith⟩, hz⟩
  · rintro (rfl | rfl) hre
    · rcases hfac with hy | hhyp
      · have hx : z.re ≤ -1 := by nlinarith [hz.1, hz.2.2, hy]
        rw [cubicMap_re, hy] at hre
        have hx1 : z.re = -1 := by nlinarith [sq_nonneg (z.re + 1)]
        exact ⟨hz, ⟨hz.2.1, by nlinarith⟩⟩
      · exact ⟨hz, ⟨hz.2.1, by linarith⟩⟩
    · rcases hfac with hy | hhyp
      · have hx1 : -1 ≤ z.re := by nlinarith [hz.2, hy]
        have hx2 : z.re ≤ 1 := by nlinarith [hz.2, hy]
        rw [cubicMap_re, hy] at hre
        have hx : z.re = -1 := by nlinarith [sq_nonneg (z.re + 1)]
        exact ⟨⟨by linarith, hz.1, by nlinarith⟩, hz⟩
      · have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
        rw [cubicMap_re, hy2] at hre
        have hx_le : z.re ≤ 0 := by nlinarith
        exact ⟨⟨hx_le, hz.1, by linarith⟩, hz⟩
  · rintro (rfl | rfl) hlo hhi
    · rcases hfac with hy | hhyp
      · exact ⟨hz, ⟨by linarith, hz.2⟩⟩
      · have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
        rw [cubicMap_re, hy2] at hlo hhi
        have hx_sq : z.re ^ 2 = 1 := by
          rcases le_or_gt z.re 0 with hx | hx <;>
            nlinarith [sq_nonneg (z.re + 1), sq_nonneg (z.re - 1)]
        have hy0 : z.im = 0 := by nlinarith
        exact ⟨hz, ⟨by linarith, hz.2⟩⟩
    · rcases hfac with hy | hhyp
      · exact ⟨⟨by linarith, hz.2⟩, hz⟩
      · have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
        rw [cubicMap_re, hy2] at hlo hhi
        have hx_sq : z.re ^ 2 = 1 := by
          rcases le_or_gt z.re 0 with hx | hx <;>
            nlinarith [sq_nonneg (z.re + 1), sq_nonneg (z.re - 1)]
        have hy0 : z.im = 0 := by nlinarith
        exact ⟨⟨by linarith, hz.2⟩, hz⟩
  · rintro (rfl | rfl) hre
    · rcases hfac with hy | hhyp
      · have hx1 : -1 ≤ z.re := by nlinarith [hz.2, hy]
        have hx2 : z.re ≤ 1 := by nlinarith [hz.2, hy]
        rw [cubicMap_re, hy] at hre
        have hx : z.re = 1 := by nlinarith [sq_nonneg (z.re - 1)]
        exact ⟨hz, ⟨by linarith, hz.1, by nlinarith⟩⟩
      · have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
        rw [cubicMap_re, hy2] at hre
        have hx_ge : 0 ≤ z.re := by nlinarith
        exact ⟨hz, ⟨hx_ge, hz.1, by linarith⟩⟩
    · rcases hfac with hy | hhyp
      · have hx : 1 ≤ z.re := by nlinarith [hz.1, hz.2.2, hy]
        rw [cubicMap_re, hy] at hre
        have hx1 : z.re = 1 := by nlinarith [sq_nonneg (z.re - 1)]
        exact ⟨⟨hz.2.1, by nlinarith⟩, hz⟩
      · exact ⟨⟨hz.2.1, by linarith⟩, hz⟩
  · rintro (rfl | rfl) hre
    · rcases hfac with hy | hhyp
      · have hx1 : -1 ≤ z.re := by nlinarith [hz.2, hy]
        have hx2 : z.re ≤ 1 := by nlinarith [hz.2, hy]
        rw [cubicMap_re, hy] at hre
        have hx : z.re = 1 := by nlinarith [sq_nonneg (z.re - 1)]
        exact ⟨hz, ⟨by linarith, hz.1, by nlinarith⟩⟩
      · have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
        rw [cubicMap_re, hy2] at hre
        have hx_ge : 0 ≤ z.re := by nlinarith
        exact ⟨hz, ⟨hx_ge, hz.1, by linarith⟩⟩
    · rcases hfac with hy | hhyp
      · have hx : 1 ≤ z.re := by nlinarith [hz.1, hz.2.2, hy]
        rw [cubicMap_re, hy] at hre
        have hx1 : z.re = 1 := by nlinarith [sq_nonneg (z.re - 1)]
        exact ⟨⟨hz.2.1, by nlinarith⟩, hz⟩
      · exact ⟨⟨hz.2.1, by linarith⟩, hz⟩
  · rintro (rfl | rfl) hre
    · rcases hfac with hy | hhyp
      · exact ⟨hz, ⟨hz.1, by linarith, hz.2.2⟩⟩
      · have hx : 1 ≤ z.re := by nlinarith [hz.1, hz.2.2, sq_nonneg z.im]
        have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
        rw [cubicMap_re, hy2] at hre
        have hx1 : z.re = 1 := by nlinarith [sq_nonneg (z.re - 1)]
        have hy0 : z.im = 0 := by nlinarith
        exact ⟨hz, ⟨hz.1, by linarith, hz.2.2⟩⟩
    · rcases hfac with hy | hhyp
      · exact ⟨⟨hz.1, by linarith, hz.2.2⟩, hz⟩
      · have hx : 1 ≤ z.re := by nlinarith [hz.1, hz.2.2, sq_nonneg z.im]
        have hy2 : z.im ^ 2 = 3 * (z.re ^ 2 - 1) := by linarith
        rw [cubicMap_re, hy2] at hre
        have hx1 : z.re = 1 := by nlinarith [sq_nonneg (z.re - 1)]
        have hy0 : z.im = 0 := by nlinarith
        exact ⟨⟨hz.1, by linarith, hz.2.2⟩, hz⟩


private lemma explicitDist_eq_zero (z₁ z₂ : ℂ) : explicitDist z₁ z₂ = 0 ↔ z₁ = z₂ := by
  constructor
  · intro h0
    have hnorm : ‖cubicMap z₁ - cubicMap z₂‖ = 0 :=
      le_antisymm (h0 ▸ norm_sub_le_distPiece _ _ _ _) (norm_nonneg _)
    have hfeq : cubicMap z₁ = cubicMap z₂ := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    have hi : z₁ ∈ P (pieceIdx z₁) := mem_P_pieceIdx z₁
    have hj : z₂ ∈ P (pieceIdx z₂) := mem_P_pieceIdx z₂
    unfold explicitDist at h0
    rw [← hfeq] at h0
    generalize pieceIdx z₁ = i at hi h0
    generalize pieceIdx z₂ = j at hj h0
    -- For every `(i, j)`: either `i = j`, or `cubicMap z₁` lies on the shared boundary so
    -- `z₁ ∈ P j` (or `z₂ ∈ P i`), whence `cubicMap_injOn_P` gives `z₁ = z₂`!
    -- Notice: for opposite-sign pieces `i, j`, `cubicMap z₁ = cubicMap z₂` forces `(cubicMap z₁).im
    -- = 0`!
    have him0 : ∀ (a b : Fin 6), (cubicMap z₁ ∈ H a) → (cubicMap z₁ ∈ H b) →
        (a = 0 ∨ a = 3 ∨ a = 4) → (b = 1 ∨ b = 2 ∨ b = 5) → (cubicMap z₁).im = 0 := by
      intro a b ha hb ha' hb'
      have hge : 0 ≤ (cubicMap z₁).im := by rcases ha' with rfl | rfl | rfl <;> exact ha
      have hle : (cubicMap z₁).im ≤ 0 := by rcases hb' with rfl | rfl | rfl <;> exact hb
      exact le_antisymm hle hge
    have hms_le : ∀ (b : ℝ) (w : ℂ), minSegLe b w w = 0 → w.re ≤ b := by
      intro b w h
      unfold minSegLe at h
      rw [if_pos rfl, min_self] at h
      split_ifs at h with hle
      · exact hle
      · have h0 : ‖w - (b : ℂ)‖ = 0 := by linarith [norm_nonneg (w - (b : ℂ))]
        have := sub_eq_zero.mp (norm_eq_zero.mp h0)
        rw [this]; simp
    have hms_ge : ∀ (a : ℝ) (w : ℂ), minSegGe a w w = 0 → a ≤ w.re := by
      intro a w h
      unfold minSegGe at h
      rw [if_pos rfl, max_self] at h
      split_ifs at h with hge
      · exact hge
      · have h0 : ‖w - (a : ℂ)‖ = 0 := by linarith [norm_nonneg (w - (a : ℂ))]
        have := sub_eq_zero.mp (norm_eq_zero.mp h0)
        rw [this]; simp
    have hms_icc : ∀ (a b : ℝ) (w : ℂ), a ≤ b → minSegIcc a b w w = 0 → a ≤ w.re ∧ w.re ≤ b := by
      intro a b w hab h
      rw [minSegIcc_eq_max hab] at h
      have h1 : minSegLe b w w = 0 := le_antisymm (le_trans (le_max_left _ _) h.le)
        (le_trans (norm_nonneg _) (norm_sub_le_minSegLe _ _ _))
      have h2 : minSegGe a w w = 0 := le_antisymm (le_trans (le_max_right _ _) h.le)
        (le_trans (norm_nonneg _) (norm_sub_le_minSegGe _ _ _))
      exact ⟨hms_ge a w h2, hms_le b w h1⟩
    have hmem_i : cubicMap z₁ ∈ H i := cubicMap_mem_H i hi
    have hmem_j : cubicMap z₁ ∈ H j := hfeq ▸ cubicMap_mem_H j hj
    rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_true, or_false, ↓reduceIte] at h0
    · exact cubicMap_injOn_P 0 hi hj hfeq
    · have him := him0 0 1 hmem_i hmem_j (Or.inl rfl) (Or.inl rfl)
      have hre := hms_le (2 / 3) (cubicMap z₁) h0
      exact cubicMap_injOn_P 1 ((P_real_boundary_mem 0 z₁ hi him).1 (Or.inl rfl) hre).2 hj hfeq
    · have him := him0 0 2 hmem_i hmem_j (Or.inl rfl) (Or.inr (Or.inl rfl))
      have hre := hms_ge (2 / 3) (cubicMap z₁) h0
      exact cubicMap_injOn_P 2 ((P_real_boundary_mem 0 z₁ hi him).2.1 (Or.inl rfl) hre).2 hj hfeq
    · have hw : cubicMap z₁ = ((2 / 3 : ℝ) : ℂ) :=
        sub_eq_zero.mp
          (norm_eq_zero.mp (by linarith [norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ))]))
      have hz1 : z₁ = -1 := cubicMap_injOn_P 0 hi neg_one_mem_P0 (hw.trans cubicMap_neg_one.symm)
      have hz2 : z₂ = -1 :=
        cubicMap_injOn_P 3 hj neg_one_mem_P3 (hfeq.symm.trans (hw.trans cubicMap_neg_one.symm))
      exact hz1.trans hz2.symm
    · linarith [norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ)),
        norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ))]
    · linarith [norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ)),
        norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ))]
    · have him := him0 0 1 hmem_j hmem_i (Or.inl rfl) (Or.inl rfl)
      have hre := hms_le (2 / 3) (cubicMap z₁) h0
      exact cubicMap_injOn_P 0 ((P_real_boundary_mem 1 z₁ hi him).1 (Or.inr rfl) hre).1 hj hfeq
    · exact cubicMap_injOn_P 1 hi hj hfeq
    · have hw : cubicMap z₁ = ((2 / 3 : ℝ) : ℂ) :=
        sub_eq_zero.mp
          (norm_eq_zero.mp (by linarith [norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ))]))
      have hz1 : z₁ = -1 := cubicMap_injOn_P 1 hi neg_one_mem_P1 (hw.trans cubicMap_neg_one.symm)
      have hz2 : z₂ = -1 :=
        cubicMap_injOn_P 2 hj neg_one_mem_P2 (hfeq.symm.trans (hw.trans cubicMap_neg_one.symm))
      exact hz1.trans hz2.symm
    · have him := him0 3 1 hmem_j hmem_i (Or.inr (Or.inl rfl)) (Or.inl rfl)
      have hre := hms_ge (2 / 3) (cubicMap z₁) h0
      exact cubicMap_injOn_P 3 ((P_real_boundary_mem 1 z₁ hi him).2.2.1 (Or.inl rfl) hre).2 hj hfeq
    · linarith [norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ)),
        norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ))]
    · linarith [norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ)),
        norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ))]
    · have him := him0 0 2 hmem_j hmem_i (Or.inl rfl) (Or.inr (Or.inl rfl))
      have hre := hms_ge (2 / 3) (cubicMap z₁) h0
      exact cubicMap_injOn_P 0 ((P_real_boundary_mem 2 z₁ hi him).2.1 (Or.inr rfl) hre).1 hj hfeq
    · have hw : cubicMap z₁ = ((2 / 3 : ℝ) : ℂ) :=
        sub_eq_zero.mp
          (norm_eq_zero.mp (by linarith [norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ))]))
      have hz1 : z₁ = -1 := cubicMap_injOn_P 2 hi neg_one_mem_P2 (hw.trans cubicMap_neg_one.symm)
      have hz2 : z₂ = -1 :=
        cubicMap_injOn_P 1 hj neg_one_mem_P1 (hfeq.symm.trans (hw.trans cubicMap_neg_one.symm))
      exact hz1.trans hz2.symm
    · exact cubicMap_injOn_P 2 hi hj hfeq
    · have him := him0 3 2 hmem_j hmem_i (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
      rcases hms_icc (-(2 / 3)) (2 / 3) (cubicMap z₁) (by norm_num) h0 with ⟨hlo, hhi⟩
      exact cubicMap_injOn_P 3 ((P_real_boundary_mem 2 z₁ hi him).2.2.2.1 (Or.inl rfl) hlo hhi).2
        hj hfeq
    · have him := him0 4 2 hmem_j hmem_i (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
      have hre := hms_le (-(2 / 3)) (cubicMap z₁) h0
      exact cubicMap_injOn_P 4 ((P_real_boundary_mem 2 z₁ hi him).2.2.2.2.1 (Or.inl rfl) hre).2 hj
        hfeq
    · have hw : cubicMap z₁ = -((2 / 3 : ℝ) : ℂ) :=
        eq_neg_of_add_eq_zero_left
          (norm_eq_zero.mp (by linarith [norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ))]))
      have hz1 : z₁ = 1 := cubicMap_injOn_P 2 hi one_mem_P2 (hw.trans cubicMap_one.symm)
      have hz2 : z₂ = 1 :=
        cubicMap_injOn_P 5 hj one_mem_P5 (hfeq.symm.trans (hw.trans cubicMap_one.symm))
      exact hz1.trans hz2.symm
    · have hw : cubicMap z₁ = ((2 / 3 : ℝ) : ℂ) :=
        sub_eq_zero.mp
          (norm_eq_zero.mp (by linarith [norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ))]))
      have hz1 : z₁ = -1 := cubicMap_injOn_P 3 hi neg_one_mem_P3 (hw.trans cubicMap_neg_one.symm)
      have hz2 : z₂ = -1 :=
        cubicMap_injOn_P 0 hj neg_one_mem_P0 (hfeq.symm.trans (hw.trans cubicMap_neg_one.symm))
      exact hz1.trans hz2.symm
    · have him := him0 3 1 hmem_i hmem_j (Or.inr (Or.inl rfl)) (Or.inl rfl)
      have hre := hms_ge (2 / 3) (cubicMap z₁) h0
      exact cubicMap_injOn_P 1 ((P_real_boundary_mem 3 z₁ hi him).2.2.1 (Or.inr rfl) hre).1 hj hfeq
    · have him := him0 3 2 hmem_i hmem_j (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
      rcases hms_icc (-(2 / 3)) (2 / 3) (cubicMap z₁) (by norm_num) h0 with ⟨hlo, hhi⟩
      exact cubicMap_injOn_P 2 ((P_real_boundary_mem 3 z₁ hi him).2.2.2.1 (Or.inr rfl) hlo hhi).1
        hj hfeq
    · exact cubicMap_injOn_P 3 hi hj hfeq
    · have hw : cubicMap z₁ = -((2 / 3 : ℝ) : ℂ) :=
        eq_neg_of_add_eq_zero_left
          (norm_eq_zero.mp (by linarith [norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ))]))
      have hz1 : z₁ = 1 := cubicMap_injOn_P 3 hi one_mem_P3 (hw.trans cubicMap_one.symm)
      have hz2 : z₂ = 1 :=
        cubicMap_injOn_P 4 hj one_mem_P4 (hfeq.symm.trans (hw.trans cubicMap_one.symm))
      exact hz1.trans hz2.symm
    · have him := him0 3 5 hmem_i hmem_j (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      have hre := hms_le (-(2 / 3)) (cubicMap z₁) h0
      exact cubicMap_injOn_P 5 ((P_real_boundary_mem 3 z₁ hi him).2.2.2.2.2.1 (Or.inl rfl) hre).2
        hj hfeq
    · linarith [norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ)),
        norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ))]
    · linarith [norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ)),
        norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ))]
    · have him := him0 4 2 hmem_i hmem_j (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
      have hre := hms_le (-(2 / 3)) (cubicMap z₁) h0
      exact cubicMap_injOn_P 2 ((P_real_boundary_mem 4 z₁ hi him).2.2.2.2.1 (Or.inr rfl) hre).1 hj
        hfeq
    · have hw : cubicMap z₁ = -((2 / 3 : ℝ) : ℂ) :=
        eq_neg_of_add_eq_zero_left
          (norm_eq_zero.mp (by linarith [norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ))]))
      have hz1 : z₁ = 1 := cubicMap_injOn_P 4 hi one_mem_P4 (hw.trans cubicMap_one.symm)
      have hz2 : z₂ = 1 :=
        cubicMap_injOn_P 3 hj one_mem_P3 (hfeq.symm.trans (hw.trans cubicMap_one.symm))
      exact hz1.trans hz2.symm
    · exact cubicMap_injOn_P 4 hi hj hfeq
    · have him := him0 4 5 hmem_i hmem_j (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
      have hre := hms_ge (-(2 / 3)) (cubicMap z₁) h0
      exact cubicMap_injOn_P 5 ((P_real_boundary_mem 4 z₁ hi him).2.2.2.2.2.2 (Or.inl rfl) hre).2
        hj hfeq
    · linarith [norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ)),
        norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ))]
    · linarith [norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ)),
        norm_nonneg (cubicMap z₁ - ((2 / 3 : ℝ) : ℂ))]
    · have hw : cubicMap z₁ = -((2 / 3 : ℝ) : ℂ) :=
        eq_neg_of_add_eq_zero_left
          (norm_eq_zero.mp (by linarith [norm_nonneg (cubicMap z₁ + ((2 / 3 : ℝ) : ℂ))]))
      have hz1 : z₁ = 1 := cubicMap_injOn_P 5 hi one_mem_P5 (hw.trans cubicMap_one.symm)
      have hz2 : z₂ = 1 :=
        cubicMap_injOn_P 2 hj one_mem_P2 (hfeq.symm.trans (hw.trans cubicMap_one.symm))
      exact hz1.trans hz2.symm
    · have him := him0 3 5 hmem_j hmem_i (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      have hre := hms_le (-(2 / 3)) (cubicMap z₁) h0
      exact cubicMap_injOn_P 3 ((P_real_boundary_mem 5 z₁ hi him).2.2.2.2.2.1 (Or.inr rfl) hre).1
        hj hfeq
    · have him := him0 4 5 hmem_j hmem_i (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
      have hre := hms_ge (-(2 / 3)) (cubicMap z₁) h0
      exact cubicMap_injOn_P 4 ((P_real_boundary_mem 5 z₁ hi him).2.2.2.2.2.2 (Or.inr rfl) hre).1
        hj hfeq
    · exact cubicMap_injOn_P 5 hi hj hfeq
  · rintro rfl
    rw [explicitDist_eq_norm_sub_of_mem_P (mem_P_pieceIdx z₁) (mem_P_pieceIdx z₁),
      sub_self, norm_zero]

/-- Convexity lemma: for `w₁, w₂` on opposite sides of `ℝ`, if `minSegGe a w₁ w₂ > ‖w₁ - w₂‖`
(so the crossing lies `< a`), then `‖w₁ - a‖ + ‖w₂ - a‖ ≤ ‖w₁ - b‖ + ‖w₂ - b‖` for any `a ≤ b`. -/
private lemma minSegGe_le_sum_of_gt {a b : ℝ} (hab : a ≤ b) {w₁ w₂ : ℂ}
    (hopp : (0 ≤ w₁.im ∧ w₂.im ≤ 0) ∨ (w₁.im ≤ 0 ∧ 0 ≤ w₂.im)) :
    minSegGe a w₁ w₂ ≤ ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖ := by
  have htri_b : ‖w₁ - w₂‖ ≤ ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖ := by
    calc ‖w₁ - w₂‖ = ‖(w₁ - (b : ℂ)) + ((b : ℂ) - w₂)‖ := by ring_nf
      _ ≤ ‖w₁ - (b : ℂ)‖ + ‖(b : ℂ) - w₂‖ := norm_add_le _ _
      _ = ‖w₁ - (b : ℂ)‖ + ‖w₂ - (b : ℂ)‖ := by rw [norm_sub_rev (b : ℂ) w₂]
  unfold minSegGe
  by_cases him : w₁.im = w₂.im
  · rw [if_pos him]
    split_ifs with hge
    · exact htri_b
    · have hi1 : w₁.im = 0 := by rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have hi2 : w₂.im = 0 := him.symm.trans hi1
      have h1lt : w₁.re < a := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hge)
      have h2lt : w₂.re < a := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hge)
      have ha1 : ‖w₁ - (a : ℂ)‖ = a - w₁.re := by
        rw [show w₁ - (a : ℂ) = ((w₁.re - a : ℝ) : ℂ) by apply Complex.ext <;> simp [hi1],
          Complex.norm_real, Real.norm_of_nonpos (by linarith)]; ring
      have ha2 : ‖w₂ - (a : ℂ)‖ = a - w₂.re := by
        rw [show w₂ - (a : ℂ) = ((w₂.re - a : ℝ) : ℂ) by apply Complex.ext <;> simp [hi2],
          Complex.norm_real, Real.norm_of_nonpos (by linarith)]; ring
      have hb1 : ‖w₁ - (b : ℂ)‖ = b - w₁.re := by
        rw [show w₁ - (b : ℂ) = ((w₁.re - b : ℝ) : ℂ) by apply Complex.ext <;> simp [hi1],
          Complex.norm_real, Real.norm_of_nonpos (by linarith)]; ring
      have hb2 : ‖w₂ - (b : ℂ)‖ = b - w₂.re := by
        rw [show w₂ - (b : ℂ) = ((w₂.re - b : ℝ) : ℂ) by apply Complex.ext <;> simp [hi2],
          Complex.norm_real, Real.norm_of_nonpos (by linarith)]; ring
      linarith
  · rw [if_neg him]
    split_ifs with hge
    · exact htri_b
    · set tstar := realCrossing w₁ w₂
      have ht_lt : tstar < a := lt_of_not_ge hge
      -- `(tstar : ℂ)` lies on the Euclidean segment `[w₁, w₂]`!
      have hseg : ‖w₁ - (tstar : ℂ)‖ + ‖w₂ - (tstar : ℂ)‖ = ‖w₁ - w₂‖ := by
        let s : ℝ := -w₁.im / (w₂.im - w₁.im)
        have hne : w₂.im - w₁.im ≠ 0 := sub_ne_zero.mpr (Ne.symm him)
        have hs0 : 0 ≤ s := by
          dsimp [s]
          rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact div_nonneg_of_nonpos (by linarith) (by linarith)
          · exact div_nonneg (by linarith) (by linarith)
        have hs1 : s ≤ 1 := by
          dsimp [s]
          rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [div_le_one_of_neg (by
              rcases lt_or_eq_of_le (show w₂.im - w₁.im ≤ 0 by linarith) with hlt | heq
              · exact hlt
              · exfalso; exact hne heq)]
            linarith
          · rw [div_le_one (by
              rcases lt_or_eq_of_le (show 0 ≤ w₂.im - w₁.im by linarith) with hlt | heq
              · exact hlt
              · exfalso; exact hne heq.symm)]
            linarith
        have hpt : (tstar : ℂ) = ((1 - s : ℝ) : ℂ) * w₁ + ((s : ℝ) : ℂ) * w₂ := by
          apply Complex.ext
          · simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
              zero_mul, sub_zero, tstar, realCrossing, s]
            field_simp [hne]; ring
          · simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
              zero_mul, add_zero, s]
            field_simp [hne]; ring
        have h1 : w₁ - (tstar : ℂ) = ((s : ℝ) : ℂ) * (w₁ - w₂) := by rw [hpt]; push_cast; ring
        have h2 : w₂ - (tstar : ℂ) = -(((1 - s : ℝ) : ℂ) * (w₁ - w₂)) := by
          rw [hpt]; push_cast; ring
        rw [h1, h2, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hs0, Real.norm_of_nonneg (by linarith)]
        ring
      -- Write `a = θ * tstar + (1 - θ) * b` with `θ = (b - a) / (b - tstar) ∈ [0, 1]`
      have hbt_pos : 0 < b - tstar := by linarith
      let θ : ℝ := (b - a) / (b - tstar)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hbt_pos.le
      have hθ1 : 0 ≤ 1 - θ := by
        dsimp [θ]; rw [sub_nonneg, div_le_one hbt_pos]; linarith
      have ha_comb : (a : ℂ) = ((θ : ℝ) : ℂ) * (tstar : ℂ) + ((1 - θ : ℝ) : ℂ) * (b : ℂ) := by
        norm_cast
        dsimp [θ]
        have hne : b - tstar ≠ 0 := ne_of_gt hbt_pos
        field_simp [hne]; ring
      have hconv : ∀ w : ℂ, ‖w - (a : ℂ)‖ ≤ θ * ‖w - (tstar : ℂ)‖ + (1 - θ) * ‖w - (b : ℂ)‖ := by
        intro w
        have hw : w - (a : ℂ) = ((θ : ℝ) : ℂ) * (w - (tstar : ℂ)) +
            ((1 - θ : ℝ) : ℂ) * (w - (b : ℂ)) := by
          rw [ha_comb]; push_cast; ring
        calc ‖w - (a : ℂ)‖ = ‖((θ : ℝ) : ℂ) * (w - (tstar : ℂ)) +
                ((1 - θ : ℝ) : ℂ) * (w - (b : ℂ))‖ := by rw [hw]
          _ ≤ ‖((θ : ℝ) : ℂ) * (w - (tstar : ℂ))‖ +
                ‖((1 - θ : ℝ) : ℂ) * (w - (b : ℂ))‖ := norm_add_le _ _
          _ = θ * ‖w - (tstar : ℂ)‖ + (1 - θ) * ‖w - (b : ℂ)‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg hθ0, Real.norm_of_nonneg hθ1]
      have h1 := hconv w₁
      have h2 := hconv w₂
      nlinarith

/-- Every `minSegGe a w₁ w₂` (with `w₁, w₂` on opposite sides of `ℝ`) is realized by some
`t ≥ a` as `‖w₁ - t‖ + ‖t - w₂‖`. -/
private lemma exists_real_ge_eq_minSegGe {a : ℝ} {w₁ w₂ : ℂ}
    (hopp : (0 ≤ w₁.im ∧ w₂.im ≤ 0) ∨ (w₁.im ≤ 0 ∧ 0 ≤ w₂.im)) :
    ∃ t : ℝ, a ≤ t ∧ minSegGe a w₁ w₂ = ‖w₁ - (t : ℂ)‖ + ‖(t : ℂ) - w₂‖ := by
  unfold minSegGe
  by_cases him : w₁.im = w₂.im
  · rw [if_pos him]
    have hi1 : w₁.im = 0 := by rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hi2 : w₂.im = 0 := him.symm.trans hi1
    split_ifs with hge
    · refine ⟨max w₁.re w₂.re, hge, ?_⟩
      have h1 : ‖w₁ - ((max w₁.re w₂.re : ℝ) : ℂ)‖ = max w₁.re w₂.re - w₁.re := by
        rw [show w₁ - ((max w₁.re w₂.re : ℝ) : ℂ) = ((w₁.re - max w₁.re w₂.re : ℝ) : ℂ) by
          apply Complex.ext <;> simp [hi1], Complex.norm_real,
          Real.norm_of_nonpos (sub_nonpos.mpr (le_max_left _ _))]; ring
      have h2 : ‖((max w₁.re w₂.re : ℝ) : ℂ) - w₂‖ = max w₁.re w₂.re - w₂.re := by
        rw [show ((max w₁.re w₂.re : ℝ) : ℂ) - w₂ = ((max w₁.re w₂.re - w₂.re : ℝ) : ℂ) by
          apply Complex.ext <;> simp [hi2], Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
      have h12 : ‖w₁ - w₂‖ = |w₁.re - w₂.re| := by
        rw [show w₁ - w₂ = ((w₁.re - w₂.re : ℝ) : ℂ) by apply Complex.ext <;> simp [hi1, hi2],
          Complex.norm_real, Real.norm_eq_abs]
      rw [h1, h2, h12]
      rcases le_total w₁.re w₂.re with hle | hle
      · rw [max_eq_right hle, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left hle, abs_of_nonneg (by linarith)]; ring
    · exact ⟨a, le_rfl, by rw [norm_sub_rev (a : ℂ) w₂]⟩
  · rw [if_neg him]
    split_ifs with hge
    · refine ⟨realCrossing w₁ w₂, hge, ?_⟩
      set tstar := realCrossing w₁ w₂
      let s : ℝ := -w₁.im / (w₂.im - w₁.im)
      have hne : w₂.im - w₁.im ≠ 0 := sub_ne_zero.mpr (Ne.symm him)
      have hs0 : 0 ≤ s := by
        dsimp [s]
        rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
        · exact div_nonneg (by linarith) (by linarith)
      have hs1 : s ≤ 1 := by
        dsimp [s]
        rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [div_le_one_of_neg (by
            rcases lt_or_eq_of_le (show w₂.im - w₁.im ≤ 0 by linarith) with hlt | heq
            · exact hlt
            · exfalso; exact hne heq)]
          linarith
        · rw [div_le_one (by
            rcases lt_or_eq_of_le (show 0 ≤ w₂.im - w₁.im by linarith) with hlt | heq
            · exact hlt
            · exfalso; exact hne heq.symm)]
          linarith
      have hpt : (tstar : ℂ) = ((1 - s : ℝ) : ℂ) * w₁ + ((s : ℝ) : ℂ) * w₂ := by
        apply Complex.ext
        · simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
            zero_mul, sub_zero, tstar, realCrossing, s]
          field_simp [hne]; ring
        · simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            zero_mul, add_zero, s]
          field_simp [hne]; ring
      have h1 : w₁ - (tstar : ℂ) = ((s : ℝ) : ℂ) * (w₁ - w₂) := by rw [hpt]; push_cast; ring
      have h2 : (tstar : ℂ) - w₂ = ((1 - s : ℝ) : ℂ) * (w₁ - w₂) := by rw [hpt]; push_cast; ring
      rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hs0, Real.norm_of_nonneg (by linarith)]
      ring
    · exact ⟨a, le_rfl, by rw [norm_sub_rev (a : ℂ) w₂]⟩

private lemma exists_real_le_eq_minSegLe {b : ℝ} {w₁ w₂ : ℂ}
    (hopp : (0 ≤ w₁.im ∧ w₂.im ≤ 0) ∨ (w₁.im ≤ 0 ∧ 0 ≤ w₂.im)) :
    ∃ t : ℝ, t ≤ b ∧ minSegLe b w₁ w₂ = ‖w₁ - (t : ℂ)‖ + ‖(t : ℂ) - w₂‖ := by
  have hopp' : (0 ≤ (-w₁).im ∧ (-w₂).im ≤ 0) ∨ ((-w₁).im ≤ 0 ∧ 0 ≤ (-w₂).im) := by
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by simp [h1], by simp [h2]⟩
    · exact Or.inl ⟨by simp [h1], by simp [h2]⟩
  obtain ⟨t, ht, heq⟩ := exists_real_ge_eq_minSegGe (a := -b) hopp'
  refine ⟨-t, by linarith, ?_⟩
  rw [← minSegGe_neg, heq]
  have h1 : ‖-w₁ - (t : ℂ)‖ = ‖w₁ - ((-t : ℝ) : ℂ)‖ := by
    rw [show -w₁ - (t : ℂ) = -(w₁ - ((-t : ℝ) : ℂ)) by push_cast; ring, norm_neg]
  have h2 : ‖(t : ℂ) - -w₂‖ = ‖((-t : ℝ) : ℂ) - w₂‖ := by
    rw [show (t : ℂ) - -w₂ = -(((-t : ℝ) : ℂ) - w₂) by push_cast; ring, norm_neg]
  rw [h1, h2]

/-- Left-middle triangle inequality: if `a, b, c ∈ P 0 ∪ P 1 ∪ P 2 ∪ P 3`. -/
private lemma explicitDist_triangle_LM (a b c : ℂ) (ia ib ic : Fin 6)
    (hia : ia.val < 4) (hib : ib.val < 4) (hic : ic.val < 4)
    (ha : a ∈ P ia) (hb : b ∈ P ib) (hc : c ∈ P ic) :
    explicitDist a c ≤ explicitDist a b + explicitDist b c := by
  -- Helper: relate `distPiece` on `{0, 1, 2, 3}` to `dMinus`!
  let toFin4 : Fin 6 → Fin 4 := fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  have hL_le : ∀ (i j : Fin 6), i.val < 4 → j.val < 4 → ∀ (w₁ w₂ : ℂ),
      dMinus (toFin4 i) w₁ (toFin4 j) w₂ ≤ distPiece i w₁ j w₂ := by
    intro i j hi hj w₁ w₂
    rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        try (exfalso; revert hi hj; decide)
    all_goals simp only [toFin4, dMinus, distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false,
      false_and, or_true, or_false, ↓reduceIte]
    all_goals first | exact le_rfl | (rw [minSegIcc_eq_max (by norm_num)]; exact le_max_left _ _)
  have hL_eq : ∀ (i j : Fin 6), i.val < 4 → j.val < 4 → ∀ (w₁ w₂ : ℂ),
      ¬ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) →
      distPiece i w₁ j w₂ = dMinus (toFin4 i) w₁ (toFin4 j) w₂ := by
    intro i j hi hj w₁ w₂ hne
    rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        try (exfalso; revert hi hj; decide)
    all_goals try (exfalso; exact hne (by decide))
    all_goals simp only [toFin4, dMinus, distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false,
      false_and, or_true, or_false, ↓reduceIte]
  have h_im4 : ∀ (z : ℂ) (i : Fin 6), i.val < 4 → z ∈ P i →
      (toFin4 i = 0 ∨ toFin4 i = 3 → 0 ≤ (cubicMap z).im) ∧
      (toFin4 i = 1 ∨ toFin4 i = 2 → (cubicMap z).im ≤ 0) := by
    intro z i hi hz
    have hm := cubicMap_mem_H i hz
    rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;> try (exfalso; revert hi; decide)
    · exact ⟨fun _ => hm, fun h => by rcases h with h | h <;> simp [toFin4] at h⟩
    · exact ⟨fun h => by rcases h with h | h <;> simp [toFin4] at h, fun _ => hm⟩
    · exact ⟨fun h => by rcases h with h | h <;> simp [toFin4] at h, fun _ => hm⟩
    · exact ⟨fun _ => hm, fun h => by rcases h with h | h <;> simp [toFin4] at h⟩
  rw [explicitDist_eq_distPiece ha hc, explicitDist_eq_distPiece ha hb,
    explicitDist_eq_distPiece hb hc]
  have hd_tri := dMinus_triangle (toFin4 ia) (toFin4 ib) (toFin4 ic)
    (cubicMap a) (cubicMap b) (cubicMap c)
    (h_im4 a ia hia ha) (h_im4 b ib hib hb) (h_im4 c ic hic hc)
  have hsum_le : dMinus (toFin4 ia) (cubicMap a) (toFin4 ic) (cubicMap c) ≤
      distPiece ia (cubicMap a) ib (cubicMap b) + distPiece ib (cubicMap b) ic (cubicMap c) :=
    hd_tri.trans (add_le_add (hL_le ia ib hia hib _ _) (hL_le ib ic hib hic _ _))
  by_cases h23 : (ia = 2 ∧ ic = 3) ∨ (ia = 3 ∧ ic = 2)
  · -- Need `minSegIcc (-2/3) (2/3) = max (minSegLe (2/3)) (minSegGe (-2/3))`
    have hge_bound : minSegGe (-(2 / 3)) (cubicMap a) (cubicMap c) ≤
        distPiece ia (cubicMap a) ib (cubicMap b) + distPiece ib (cubicMap b) ic (cubicMap c) := by
      -- If `ib ∈ {2, 3}`, then `a, b, c ∈ {2, 3}`, apply `-z` symmetry to `dMinus`!
      by_cases hb23 : ib = 2 ∨ ib = 3
      · have hna : -a ∈ P (negIdx ia) := (neg_mem_P_iff ia a).mpr ha
        have hnb : -b ∈ P (negIdx ib) := (neg_mem_P_iff ib b).mpr hb
        have hnc : -c ∈ P (negIdx ic) := (neg_mem_P_iff ic c).mpr hc
        have hnia : (negIdx ia).val < 4 := by rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have hnib : (negIdx ib).val < 4 := by rcases hb23 with rfl | rfl <;> decide
        have hnic : (negIdx ic).val < 4 := by rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have hdt := dMinus_triangle (toFin4 (negIdx ia)) (toFin4 (negIdx ib))
          (toFin4 (negIdx ic)) (cubicMap (-a)) (cubicMap (-b)) (cubicMap (-c))
          (h_im4 (-a) (negIdx ia) hnia hna) (h_im4 (-b) (negIdx ib) hnib hnb)
          (h_im4 (-c) (negIdx ic) hnic hnc)
        have h1 : dMinus (toFin4 (negIdx ia)) (cubicMap (-a)) (toFin4 (negIdx ic))
            (cubicMap (-c)) = minSegGe (-(2 / 3)) (cubicMap a) (cubicMap c) := by
          rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [toFin4, negIdx, dMinus, Fin.isValue, Fin.reduceEq, and_self,
              or_true, ↓reduceIte, cubicMap_neg]
            rw [← minSegLe_neg (-(2 / 3)), neg_neg]
          · simp only [toFin4, negIdx, dMinus, Fin.isValue, Fin.reduceEq, and_self,
              or_true, or_false, ↓reduceIte, cubicMap_neg]
            rw [← minSegLe_neg (-(2 / 3)), neg_neg]
        have h2 : dMinus (toFin4 (negIdx ia)) (cubicMap (-a)) (toFin4 (negIdx ib))
            (cubicMap (-b)) ≤ distPiece ia (cubicMap a) ib (cubicMap b) := by
          rw [← distPiece_neg ia _ ib _, ← cubicMap_neg, ← cubicMap_neg]
          exact hL_le _ _ hnia hnib _ _
        have h3 : dMinus (toFin4 (negIdx ib)) (cubicMap (-b)) (toFin4 (negIdx ic))
            (cubicMap (-c)) ≤ distPiece ib (cubicMap b) ic (cubicMap c) := by
          rw [← distPiece_neg ib _ ic _, ← cubicMap_neg, ← cubicMap_neg]
          exact hL_le _ _ hnib hnic _ _
        linarith
      · -- `ib ∈ {0, 1}`! One of `(ia, ib)` or `(ib, ic)` is distance 2 (`‖· - 2/3‖ + ‖· - 2/3‖`),
        -- giving `‖f a - 2/3‖ + ‖f c - 2/3‖ ≥ minSegGe (-2/3) (f a) (f c)`!
        have hopp : (0 ≤ (cubicMap a).im ∧ (cubicMap c).im ≤ 0) ∨
            ((cubicMap a).im ≤ 0 ∧ 0 ≤ (cubicMap c).im) := by
          rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨cubicMap_mem_H 2 ha, cubicMap_mem_H 3 hc⟩
          · exact Or.inl ⟨cubicMap_mem_H 3 ha, cubicMap_mem_H 2 hc⟩
        have hconv := minSegGe_le_sum_of_gt (a := -(2 / 3)) (b := 2 / 3) (by norm_num) hopp
        have hsum23 : ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ + ‖cubicMap c - ((2 / 3 : ℝ) : ℂ)‖ ≤
            distPiece ia (cubicMap a) ib (cubicMap b) +
              distPiece ib (cubicMap b) ic (cubicMap c) := by
          have hib01 : ib = 0 ∨ ib = 1 := by
            rcases fin6_eq ib with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first
              | exact Or.inl rfl
              | exact Or.inr rfl
              | exact False.elim (hb23 (Or.inl rfl))
              | exact False.elim (hb23 (Or.inr rfl))
              | (exfalso; revert hib; decide)
          rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hib01 with rfl | rfl <;>
            simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
              or_true, or_false, ↓reduceIte]
          · have h1 := norm_sub_le_minSegGe (2 / 3) (cubicMap a) (cubicMap b)
            have htri : ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ ≤
                ‖cubicMap a - cubicMap b‖ + ‖cubicMap b - ((2 / 3 : ℝ) : ℂ)‖ := by
              calc ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ =
                    ‖(cubicMap a - cubicMap b) + (cubicMap b - ((2 / 3 : ℝ) : ℂ))‖ := by ring_nf
                _ ≤ _ := norm_add_le _ _
            linarith
          · have h2 := norm_sub_le_minSegGe (2 / 3) (cubicMap b) (cubicMap c)
            have htri : ‖cubicMap c - ((2 / 3 : ℝ) : ℂ)‖ ≤
                ‖cubicMap b - ((2 / 3 : ℝ) : ℂ)‖ + ‖cubicMap b - cubicMap c‖ := by
              calc ‖cubicMap c - ((2 / 3 : ℝ) : ℂ)‖ =
                    ‖(cubicMap b - ((2 / 3 : ℝ) : ℂ)) - (cubicMap b - cubicMap c)‖ := by ring_nf
                _ ≤ _ := norm_sub_le _ _
            linarith
          · have h2 := norm_sub_le_minSegGe (2 / 3) (cubicMap b) (cubicMap c)
            have htri : ‖cubicMap c - ((2 / 3 : ℝ) : ℂ)‖ ≤
                ‖cubicMap b - ((2 / 3 : ℝ) : ℂ)‖ + ‖cubicMap b - cubicMap c‖ := by
              calc ‖cubicMap c - ((2 / 3 : ℝ) : ℂ)‖ =
                    ‖(cubicMap b - ((2 / 3 : ℝ) : ℂ)) - (cubicMap b - cubicMap c)‖ := by ring_nf
                _ ≤ _ := norm_sub_le _ _
            linarith
          · have h1 := norm_sub_le_minSegGe (2 / 3) (cubicMap a) (cubicMap b)
            have htri : ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ ≤
                ‖cubicMap a - cubicMap b‖ + ‖cubicMap b - ((2 / 3 : ℝ) : ℂ)‖ := by
              calc ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ =
                    ‖(cubicMap a - cubicMap b) + (cubicMap b - ((2 / 3 : ℝ) : ℂ))‖ := by ring_nf
                _ ≤ _ := norm_add_le _ _
            linarith
        exact hconv.trans hsum23
    rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hdp : distPiece 2 (cubicMap a) 3 (cubicMap c) =
          minSegIcc (-(2 / 3)) (2 / 3) (cubicMap a) (cubicMap c) := by simp [distPiece]
      rw [hdp, minSegIcc_eq_max (by norm_num)]
      exact max_le (by simpa [toFin4, dMinus] using hsum_le) hge_bound
    · have hdp : distPiece 3 (cubicMap a) 2 (cubicMap c) =
          minSegIcc (-(2 / 3)) (2 / 3) (cubicMap a) (cubicMap c) := by simp [distPiece]
      rw [hdp, minSegIcc_eq_max (by norm_num)]
      exact max_le (by simpa [toFin4, dMinus] using hsum_le) hge_bound
  · rw [hL_eq ia ic hia hic _ _ h23]
    exact hsum_le

/-- Global triangle inequality for `explicitDist` on all of `ℂ`. -/
private lemma explicitDist_triangle (z₁ z₂ z₃ : ℂ) :
    explicitDist z₁ z₃ ≤ explicitDist z₁ z₂ + explicitDist z₂ z₃ := by
  have htri_LM := explicitDist_triangle_LM
  -- Now handle all remaining region triples `(i₁, i₂, i₃)` in `{A={0,1}, B={2,3}, C={4,5}}^3`!
  have h1 : z₁ ∈ P (pieceIdx z₁) := mem_P_pieceIdx z₁
  have h2 : z₂ ∈ P (pieceIdx z₂) := mem_P_pieceIdx z₂
  have h3 : z₃ ∈ P (pieceIdx z₃) := mem_P_pieceIdx z₃
  generalize pieceIdx z₁ = i1 at h1
  generalize pieceIdx z₂ = i2 at h2
  generalize pieceIdx z₃ = i3 at h3
  -- Symmetric right-middle triangle inequality via `explicitDist_neg`:
  have htri_RM : ∀ (a b c : ℂ) (ia ib ic : Fin 6),
      2 ≤ ia.val → 2 ≤ ib.val → 2 ≤ ic.val → a ∈ P ia → b ∈ P ib → c ∈ P ic →
      explicitDist a c ≤ explicitDist a b + explicitDist b c := by
    intro a b c ia ib ic hia hib hic ha hb hc
    rw [← explicitDist_neg a c, ← explicitDist_neg a b, ← explicitDist_neg b c]
    have hnia : (negIdx ia).val < 4 := by
      rcases fin6_eq ia with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | (exfalso; revert hia; decide)
    have hnib : (negIdx ib).val < 4 := by
      rcases fin6_eq ib with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | (exfalso; revert hib; decide)
    have hnic : (negIdx ic).val < 4 := by
      rcases fin6_eq ic with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | (exfalso; revert hic; decide)
    exact htri_LM (-a) (-b) (-c) (negIdx ia) (negIdx ib) (negIdx ic) hnia hnib hnic
      ((neg_mem_P_iff ia a).mpr ha) ((neg_mem_P_iff ib b).mpr hb) ((neg_mem_P_iff ic c).mpr hc)
  -- Helper: for `x ∈ A = {0,1}` and `y ∈ B = {2,3}`, `∃ t ≥ 2/3, distPiece = ‖fx - t‖ + ‖t - fy‖`
  have hAB_bridge : ∀ (a b : ℂ) (ia ib : Fin 6), (ia = 0 ∨ ia = 1) → (ib = 2 ∨ ib = 3) →
      a ∈ P ia → b ∈ P ib →
      ∃ t : ℝ, 2 / 3 ≤ t ∧ explicitDist a b = ‖cubicMap a - (t : ℂ)‖ + ‖(t : ℂ) - cubicMap b‖ := by
    intro a b ia ib hia hib ha hb
    rw [explicitDist_eq_distPiece ha hb]
    rcases hia with rfl | rfl <;> rcases hib with rfl | rfl <;>
      simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_true, or_false, ↓reduceIte]
    · exact exists_real_ge_eq_minSegGe (Or.inl ⟨cubicMap_mem_H 0 ha, cubicMap_mem_H 2 hb⟩)
    · exact ⟨2 / 3, le_rfl, by rw [norm_sub_rev ((2 / 3 : ℝ) : ℂ)]⟩
    · exact ⟨2 / 3, le_rfl, by rw [norm_sub_rev ((2 / 3 : ℝ) : ℂ)]⟩
    · exact exists_real_ge_eq_minSegGe (Or.inr ⟨cubicMap_mem_H 1 ha, cubicMap_mem_H 3 hb⟩)
  -- Helper: for `y ∈ B = {2,3}` and `z ∈ C = {4,5}`, `∃ t ≤ -2/3, distPiece = ‖fy - t‖ + ‖t - fz‖`
  have hBC_bridge : ∀ (b c : ℂ) (ib ic : Fin 6), (ib = 2 ∨ ib = 3) → (ic = 4 ∨ ic = 5) →
      b ∈ P ib → c ∈ P ic →
      ∃ t : ℝ, t ≤ -(2 / 3) ∧ explicitDist b c = ‖cubicMap b - (t : ℂ)‖ + ‖(t : ℂ) - cubicMap c‖ :=
        by
    intro b c ib ic hib hic hb hc
    rw [explicitDist_eq_distPiece hb hc]
    rcases hib with rfl | rfl <;> rcases hic with rfl | rfl <;>
      simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_true, or_false, ↓reduceIte]
    · exact exists_real_le_eq_minSegLe (Or.inr ⟨cubicMap_mem_H 2 hb, cubicMap_mem_H 4 hc⟩)
    · refine ⟨-(2 / 3), le_rfl, ?_⟩
      have hc2 : ((-(2 / 3) : ℝ) : ℂ) = -((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc2, sub_neg_eq_add, norm_sub_rev (-((2 / 3 : ℝ) : ℂ)) (cubicMap c), sub_neg_eq_add]
    · refine ⟨-(2 / 3), le_rfl, ?_⟩
      have hc2 : ((-(2 / 3) : ℝ) : ℂ) = -((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc2, sub_neg_eq_add, norm_sub_rev (-((2 / 3 : ℝ) : ℂ)) (cubicMap c), sub_neg_eq_add]
    · exact exists_real_le_eq_minSegLe (Or.inl ⟨cubicMap_mem_H 3 hb, cubicMap_mem_H 5 hc⟩)
  -- Helper for `a ∈ A, c ∈ C` (exact formula):
  have hAC_eq : ∀ (a c : ℂ) (ia ic : Fin 6), (ia = 0 ∨ ia = 1) → (ic = 4 ∨ ic = 5) →
      a ∈ P ia → c ∈ P ic →
      explicitDist a c = ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ + 4 / 3 +
        ‖cubicMap c + ((2 / 3 : ℝ) : ℂ)‖ := by
    intro a c ia ic hia hic ha hc
    rw [explicitDist_eq_distPiece ha hc]
    rcases hia with rfl | rfl <;> rcases hic with rfl | rfl <;>
      simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_true, or_false, ↓reduceIte]
  -- Helper: `a ∈ A, c ∈ A ∪ B` implies `explicitDist a c ≤ ‖f a - 2/3‖ + ‖f c - 2/3‖`
  have hA_LM_le : ∀ (a c : ℂ) (ia ic : Fin 6), (ia = 0 ∨ ia = 1) → ic.val < 4 →
      a ∈ P ia → c ∈ P ic →
      explicitDist a c ≤ ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ + ‖cubicMap c - ((2 / 3 : ℝ) : ℂ)‖ := by
    intro a c ia ic hia hic ha hc
    rw [explicitDist_eq_distPiece ha hc]
    have htri : ‖cubicMap a - cubicMap c‖ ≤
        ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ + ‖cubicMap c - ((2 / 3 : ℝ) : ℂ)‖ := by
      calc ‖cubicMap a - cubicMap c‖ =
            ‖(cubicMap a - ((2 / 3 : ℝ) : ℂ)) + (((2 / 3 : ℝ) : ℂ) - cubicMap c)‖ := by ring_nf
        _ ≤ ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ + ‖((2 / 3 : ℝ) : ℂ) - cubicMap c‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev ((2 / 3 : ℝ) : ℂ) (cubicMap c)]
    rcases hia with rfl | rfl <;>
      rcases fin6_eq ic with rfl | rfl | rfl | rfl | rfl | rfl <;> try (exfalso; revert hic; decide)
    all_goals simp only [distPiece, minSegLe, minSegGe, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, or_true, or_false, ↓reduceIte]
    all_goals (try split_ifs) <;> linarith
  -- Case split on whether all three are in `A ∪ B`, all in `B ∪ C`, or mixed `A` and `C`!
  by_cases hLM : i1.val < 4 ∧ i2.val < 4 ∧ i3.val < 4
  · exact htri_LM z₁ z₂ z₃ i1 i2 i3 hLM.1 hLM.2.1 hLM.2.2 h1 h2 h3
  · by_cases hRM : 2 ≤ i1.val ∧ 2 ≤ i2.val ∧ 2 ≤ i3.val
    · exact htri_RM z₁ z₂ z₃ i1 i2 i3 hRM.1 hRM.2.1 hRM.2.2 h1 h2 h3
    · -- At least one of `i1, i2, i3` is in `A = {0,1}` AND at least one is in `C = {4,5}`!
      have hAC_step : ∀ (a b c : ℂ) (ia ib ic : Fin 6),
          (ia = 0 ∨ ia = 1) → (ic = 4 ∨ ic = 5) → a ∈ P ia → b ∈ P ib → c ∈ P ic →
          explicitDist a c ≤ explicitDist a b + explicitDist b c := by
        intro a b c ia ib ic hia hic ha hb hc
        rw [hAC_eq a c ia ic hia hic ha hc]
        by_cases hibA : ib = 0 ∨ ib = 1
        · rw [hAC_eq b c ib ic hibA hic hb hc]
          have h12 : ‖cubicMap a - cubicMap b‖ ≤ explicitDist a b := norm_sub_le_distPiece _ _ _ _
          have htri : ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ ≤
              ‖cubicMap a - cubicMap b‖ + ‖cubicMap b - ((2 / 3 : ℝ) : ℂ)‖ := by
            calc ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ =
                  ‖(cubicMap a - cubicMap b) + (cubicMap b - ((2 / 3 : ℝ) : ℂ))‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
          linarith
        · by_cases hibC : ib = 4 ∨ ib = 5
          · rw [hAC_eq a b ia ib hia hibC ha hb]
            have h23 : ‖cubicMap b - cubicMap c‖ ≤ explicitDist b c := norm_sub_le_distPiece _ _ _ _
            have htri : ‖cubicMap c + ((2 / 3 : ℝ) : ℂ)‖ ≤
                ‖cubicMap b + ((2 / 3 : ℝ) : ℂ)‖ + ‖cubicMap b - cubicMap c‖ := by
              calc ‖cubicMap c + ((2 / 3 : ℝ) : ℂ)‖ =
                    ‖(cubicMap b + ((2 / 3 : ℝ) : ℂ)) - (cubicMap b - cubicMap c)‖ := by ring_nf
                _ ≤ _ := norm_sub_le _ _
            linarith
          · have hibB : ib = 2 ∨ ib = 3 := by
              rcases fin6_eq ib with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
            obtain ⟨t1, ht1, heq1⟩ := hAB_bridge a b ia ib hia hibB ha hb
            obtain ⟨t2, ht2, heq2⟩ := hBC_bridge b c ib ic hibB hic hb hc
            rw [heq1, heq2]
            have hmid : ‖(t1 : ℂ) - (t2 : ℂ)‖ ≤ ‖(t1 : ℂ) - cubicMap b‖ + ‖cubicMap b - (t2 : ℂ)‖ :=
              by
              calc ‖(t1 : ℂ) - (t2 : ℂ)‖ = ‖((t1 : ℂ) - cubicMap b) + (cubicMap b - (t2 : ℂ))‖ := by
                    ring_nf
                _ ≤ _ := norm_add_le _ _
            have ht12 : ‖(t1 : ℂ) - (t2 : ℂ)‖ = (t1 - 2 / 3) + 4 / 3 + (-(2 / 3) - t2) := by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
              ring
            have hleft : ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ ≤
                ‖cubicMap a - (t1 : ℂ)‖ + (t1 - 2 / 3) := by
              have hr : ‖(t1 : ℂ) - ((2 / 3 : ℝ) : ℂ)‖ = t1 - 2 / 3 := by
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
              calc ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ =
                    ‖(cubicMap a - (t1 : ℂ)) + ((t1 : ℂ) - ((2 / 3 : ℝ) : ℂ))‖ := by ring_nf
                _ ≤ _ := norm_add_le _ _
                _ = _ := by rw [hr]
            have hright : ‖cubicMap c + ((2 / 3 : ℝ) : ℂ)‖ ≤
                (-(2 / 3) - t2) + ‖(t2 : ℂ) - cubicMap c‖ := by
              have hr : ‖((-(2 / 3) : ℝ) : ℂ) - (t2 : ℂ)‖ = -(2 / 3) - t2 := by
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
              calc ‖cubicMap c + ((2 / 3 : ℝ) : ℂ)‖ =
                    ‖-((((-(2 / 3) : ℝ) : ℂ) - (t2 : ℂ)) + ((t2 : ℂ) - cubicMap c))‖ := by
                      congr 1; push_cast; ring
                _ = ‖(((-(2 / 3) : ℝ) : ℂ) - (t2 : ℂ)) + ((t2 : ℂ) - cubicMap c)‖ := norm_neg _
                _ ≤ _ := norm_add_le _ _
                _ = _ := by rw [hr]
            linarith
      have hA_C_LM : ∀ (a b c : ℂ) (ia ib ic : Fin 6),
          (ia = 0 ∨ ia = 1) → (ib = 4 ∨ ib = 5) → ic.val < 4 →
          a ∈ P ia → b ∈ P ib → c ∈ P ic →
          explicitDist a c ≤ explicitDist a b + explicitDist b c := by
        intro a b c ia ib ic hia hib hic ha hb hc
        have hle := hA_LM_le a c ia ic hia hic ha hc
        rw [hAC_eq a b ia ib hia hib ha hb]
        have h23 : ‖cubicMap b - cubicMap c‖ ≤ explicitDist b c := norm_sub_le_distPiece _ _ _ _
        have htri1 : ‖cubicMap c + ((2 / 3 : ℝ) : ℂ)‖ ≤
            ‖cubicMap b + ((2 / 3 : ℝ) : ℂ)‖ + ‖cubicMap b - cubicMap c‖ := by
          calc ‖cubicMap c + ((2 / 3 : ℝ) : ℂ)‖ =
                ‖(cubicMap b + ((2 / 3 : ℝ) : ℂ)) - (cubicMap b - cubicMap c)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        have htri2 : ‖cubicMap c - ((2 / 3 : ℝ) : ℂ)‖ ≤
            4 / 3 + ‖cubicMap c + ((2 / 3 : ℝ) : ℂ)‖ := by
          have h43 : ‖((4 / 3 : ℝ) : ℂ)‖ = 4 / 3 := by rw [Complex.norm_real]; norm_num
          calc ‖cubicMap c - ((2 / 3 : ℝ) : ℂ)‖ =
                ‖(cubicMap c + ((2 / 3 : ℝ) : ℂ)) - ((4 / 3 : ℝ) : ℂ)‖ := by push_cast; ring_nf
            _ ≤ ‖cubicMap c + ((2 / 3 : ℝ) : ℂ)‖ + ‖((4 / 3 : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ = _ := by rw [h43, add_comm]
        linarith
      -- Dispatch the remaining mixed cases using `hAC_step`, `hA_C_LM`, `explicitDist_symm`,
      -- `explicitDist_neg`
      by_cases hi1A : i1 = 0 ∨ i1 = 1
      · by_cases hi3C : i3 = 4 ∨ i3 = 5
        · exact hAC_step z₁ z₂ z₃ i1 i2 i3 hi1A hi3C h1 h2 h3
        · have hi34 : i3.val < 4 := by
            rcases fin6_eq i3 with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | decide | (exfalso; exact hi3C (by tauto))
          have hi2C : i2 = 4 ∨ i2 = 5 := by
            have hi14 : i1.val < 4 := by rcases hi1A with rfl | rfl <;> decide
            by_contra hnot
            exact hLM ⟨hi14, by rcases fin6_eq i2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | decide | (exfalso; exact hnot (by tauto)), hi34⟩
          exact hA_C_LM z₁ z₂ z₃ i1 i2 i3 hi1A hi2C hi34 h1 h2 h3
      · by_cases hi1C : i1 = 4 ∨ i1 = 5
        · by_cases hi3A : i3 = 0 ∨ i3 = 1
          · rw [explicitDist_symm z₁ z₃, explicitDist_symm z₁ z₂, explicitDist_symm z₂ z₃, add_comm]
            exact hAC_step z₃ z₂ z₁ i3 i2 i1 hi3A hi1C h3 h2 h1
          · have hi3ge : 2 ≤ i3.val := by
              rcases fin6_eq i3 with rfl | rfl | rfl | rfl | rfl | rfl <;>
                first | decide | (exfalso; exact hi3A (by tauto))
            have hi2A : i2 = 0 ∨ i2 = 1 := by
              have hi1ge : 2 ≤ i1.val := by rcases hi1C with rfl | rfl <;> decide
              by_contra hnot
              exact hRM ⟨hi1ge, by rcases fin6_eq i2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
                first | decide | (exfalso; exact hnot (by tauto)), hi3ge⟩
            rw [← explicitDist_neg z₁ z₃, ← explicitDist_neg z₁ z₂, ← explicitDist_neg z₂ z₃]
            exact hA_C_LM (-z₁) (-z₂) (-z₃) (negIdx i1) (negIdx i2) (negIdx i3)
              (by rcases hi1C with rfl | rfl <;> decide)
              (by rcases hi2A with rfl | rfl <;> decide)
              (by rcases fin6_eq i3 with rfl | rfl | rfl | rfl | rfl | rfl <;>
                first | decide | (exfalso; exact hi3A (by tauto)))
              ((neg_mem_P_iff i1 z₁).mpr h1) ((neg_mem_P_iff i2 z₂).mpr h2)
              ((neg_mem_P_iff i3 z₃).mpr h3)
        · -- `i1 ∈ {2, 3}`! Then one of `i2, i3` is in `A` and the other in `C`!
          have hi1B : i1 = 2 ∨ i1 = 3 := by
            rcases fin6_eq i1 with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
          by_cases hi3A : i3 = 0 ∨ i3 = 1
          · have hi2C : i2 = 4 ∨ i2 = 5 := by
              by_contra hnot
              exact hLM ⟨by rcases hi1B with rfl | rfl <;> decide,
                by rcases fin6_eq i2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  first | decide | (exfalso; exact hnot (by tauto)),
                by rcases hi3A with rfl | rfl <;> decide⟩
            rw [explicitDist_symm z₁ z₃, explicitDist_symm z₁ z₂, explicitDist_symm z₂ z₃, add_comm]
            exact hA_C_LM z₃ z₂ z₁ i3 i2 i1 hi3A hi2C (by rcases hi1B with rfl | rfl <;> decide)
              h3 h2 h1
          · have hi3C : i3 = 4 ∨ i3 = 5 := by
              by_contra hnot
              have hi3B : i3 = 2 ∨ i3 = 3 := by
                rcases fin6_eq i3 with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
              by_cases hi2A : i2 = 0 ∨ i2 = 1
              · exact hLM ⟨by rcases hi1B with rfl | rfl <;> decide,
                  by rcases hi2A with rfl | rfl <;> decide,
                  by rcases hi3B with rfl | rfl <;> decide⟩
              · exact hRM ⟨by rcases hi1B with rfl | rfl <;> decide,
                  by rcases fin6_eq i2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
                    first | decide | (exfalso; exact hi2A (by tauto)),
                  by rcases hi3B with rfl | rfl <;> decide⟩
            have hi2A : i2 = 0 ∨ i2 = 1 := by
              by_contra hnot
              exact hRM ⟨by rcases hi1B with rfl | rfl <;> decide,
                by rcases fin6_eq i2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  first | decide | (exfalso; exact hnot (by tauto)),
                by rcases hi3C with rfl | rfl <;> decide⟩
            rw [explicitDist_symm z₁ z₃, explicitDist_symm z₁ z₂, explicitDist_symm z₂ z₃, add_comm,
              ← explicitDist_neg z₃ z₁, ← explicitDist_neg z₃ z₂, ← explicitDist_neg z₂ z₁]
            exact hA_C_LM (-z₃) (-z₂) (-z₁) (negIdx i3) (negIdx i2) (negIdx i1)
              (by rcases hi3C with rfl | rfl <;> decide)
              (by rcases hi2A with rfl | rfl <;> decide)
              (by rcases hi1B with rfl | rfl <;> decide)
              ((neg_mem_P_iff i3 z₃).mpr h3) ((neg_mem_P_iff i2 z₂).mpr h2)
              ((neg_mem_P_iff i1 z₁).mpr h1)

/-! ### Section 4: Lower bound `explicitDist (γ 0) (γ 1) ≤ curveLength γ` -/

private lemma exists_nhds_share_P (z₀ : ℂ) :
    ∀ᶠ z in 𝓝 z₀, ∃ k : Fin 6, z₀ ∈ P k ∧ z ∈ P k := by
  let bad : Set ℂ := ⋃ (k : Fin 6) (_ : z₀ ∉ P k), P k
  have hclosed : IsClosed bad :=
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => isClosed_P k
  have hnotmem : z₀ ∉ bad := by
    simp only [bad, Set.mem_iUnion]
    rintro ⟨k, hk, hmem⟩
    exact hk hmem
  filter_upwards [hclosed.isOpen_compl.mem_nhds hnotmem] with z hz
  refine ⟨pieceIdx z, ?_, mem_P_pieceIdx z⟩
  by_contra hnot
  apply hz
  simp only [bad, Set.mem_iUnion]
  exact ⟨pieceIdx z, hnot, mem_P_pieceIdx z⟩

private lemma continuous_explicitDist_right (p₁ : ℂ) : Continuous (explicitDist p₁) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h1 : ∀ᶠ z in 𝓝 z₀, ∃ k : Fin 6, z₀ ∈ P k ∧ z ∈ P k := exists_nhds_share_P z₀
  have h2 : ∀ᶠ z in 𝓝 z₀, ‖cubicMap z - cubicMap z₀‖ < ε := by
    have := (Metric.continuousAt_iff.mp (continuous_cubicMap.continuousAt (x := z₀))) ε hε
    obtain ⟨δ, hδ, hball⟩ := this
    filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
    simpa [dist_eq_norm] using hball hz
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  refine ⟨δ, hδ, fun {z} hz => ?_⟩
  rcases hball hz with ⟨⟨k, hk0, hkz⟩, hlt⟩
  rw [Real.dist_eq, abs_lt]
  have hd : explicitDist z₀ z = ‖cubicMap z₀ - cubicMap z‖ :=
    explicitDist_eq_norm_sub_of_mem_P hk0 hkz
  have hd' : explicitDist z z₀ = ‖cubicMap z - cubicMap z₀‖ :=
    explicitDist_eq_norm_sub_of_mem_P hkz hk0
  have htri1 := explicitDist_triangle p₁ z₀ z
  have htri2 := explicitDist_triangle p₁ z z₀
  rw [norm_sub_rev] at hd
  constructor <;> linarith

private lemma explicitDist_le_curveLength {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) :
    explicitDist (γ 0) (γ 1) ≤ curveLength γ := by
  have hγ_diff : ∀ t : ℝ, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable one_ne_zero t).hasDerivAt
  have hcomp_deriv : ∀ t : ℝ, HasDerivAt (cubicMap ∘ γ) (((γ t) ^ 2 - 1) * deriv γ t) t := by
    intro t
    exact (hasDerivAt_cubicMap (γ t)).comp t (hγ_diff t)
  have hcont_dγ : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hcont_integrand : Continuous (fun t : ℝ => ‖((γ t) ^ 2 - 1) * deriv γ t‖) :=
    ((((hγ.continuous.pow 2).sub continuous_const).mul hcont_dγ)).norm
  have hint_eq : ∀ a b : ℝ,
      ∫ t in a..b, Real.sqrt (metricWeight (γ t)) * ‖deriv γ t‖ =
        ∫ t in a..b, ‖((γ t) ^ 2 - 1) * deriv γ t‖ := by
    intro a b
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [sqrt_metricWeight_eq, norm_mul]
  let g : ℝ → ℝ := fun t =>
    explicitDist (γ 0) (γ t) - ∫ s in (0 : ℝ)..t, ‖((γ s) ^ 2 - 1) * deriv γ s‖
  have hg_cont : Continuous g := by
    refine ((continuous_explicitDist_right (γ 0)).comp hγ.continuous).sub ?_
    exact intervalIntegral.continuous_primitive (fun a b => hcont_integrand.intervalIntegrable a b)
      0
  have hg0 : g 0 = 0 := by
    simp [g, (explicitDist_eq_zero (γ 0) (γ 0)).mpr rfl]
  have hlocal_dec : ∀ t₀ : ℝ, ∃ η > 0, ∀ t, t₀ ≤ t → t ≤ t₀ + η → g t ≤ g t₀ := by
    intro t₀
    have hev : ∀ᶠ t in 𝓝 t₀, ∃ k : Fin 6, γ t₀ ∈ P k ∧ γ t ∈ P k :=
      hγ.continuous.continuousAt.preimage_mem_nhds (exists_nhds_share_P (γ t₀))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨η / 2, half_pos hη, fun t ht0 ht1 => ?_⟩
    have hdist : dist t t₀ < η := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    obtain ⟨k, hk0, hkt⟩ := hball hdist
    have hftc : ∫ s in t₀..t, ((γ s) ^ 2 - 1) * deriv γ s = cubicMap (γ t) - cubicMap (γ t₀) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hcomp_deriv s)
        ((((hγ.continuous.pow 2).sub continuous_const).mul hcont_dγ).intervalIntegrable t₀ t)
    have hnorm_le : ‖cubicMap (γ t) - cubicMap (γ t₀)‖ ≤
        ∫ s in t₀..t, ‖((γ s) ^ 2 - 1) * deriv γ s‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm ht0
    have hsplit : (∫ s in (0 : ℝ)..t₀, ‖((γ s) ^ 2 - 1) * deriv γ s‖) +
        (∫ s in t₀..t, ‖((γ s) ^ 2 - 1) * deriv γ s‖) =
        ∫ s in (0 : ℝ)..t, ‖((γ s) ^ 2 - 1) * deriv γ s‖ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont_integrand.intervalIntegrable 0 t₀) (hcont_integrand.intervalIntegrable t₀ t)
    have htri := explicitDist_triangle (γ 0) (γ t₀) (γ t)
    rw [explicitDist_eq_norm_sub_of_mem_P hk0 hkt, norm_sub_rev] at htri
    dsimp [g]
    linarith
  -- Supremum argument on `[0, 1]`: `S = {t ∈ [0, 1] | g t ≤ 0}` is closed, contains `0`,
  -- and any `s ∈ S` with `s < 1` has `min 1 (s + η) ∈ S`, so `sup S = 1 ∈ S`!
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | g t ≤ 0}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, hg0.le⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le hg_cont continuous_const)
  have hS_bdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  set s := sSup S
  have hs_mem : s ∈ S := hS_closed.csSup_mem ⟨0, hS0⟩ hS_bdd
  have hs_eq_one : s = 1 := by
    by_contra hne
    have hs_lt : s < 1 := lt_of_le_of_ne hs_mem.1.2 hne
    obtain ⟨η, hη, hdec⟩ := hlocal_dec s
    let t := min 1 (s + η)
    have hs_lt_t : s < t := lt_min hs_lt (by linarith)
    have ht_mem : t ∈ S :=
      ⟨⟨le_trans hs_mem.1.1 hs_lt_t.le, min_le_left _ _⟩,
        (hdec t hs_lt_t.le (min_le_right _ _)).trans hs_mem.2⟩
    exact not_lt_of_ge (le_csSup hS_bdd ht_mem) hs_lt_t
  have hg1 : g 1 ≤ 0 := by rw [← hs_eq_one]; exact hs_mem.2
  dsimp [g] at hg1
  unfold curveLength
  rw [hint_eq 0 1]
  linarith


/-! ### Section 5: Clamped smooth ramp, `C¹` geodesic segments, concatenation, and attainment -/

private def rampPoly (t : ℝ) : ℝ :=
  35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7

private def clamp01 (t : ℝ) : ℝ :=
  max 0 (min 1 t)

private def ramp (t : ℝ) : ℝ :=
  rampPoly (clamp01 t)

private def rampDeriv (t : ℝ) : ℝ :=
  140 * (clamp01 t) ^ 3 * (1 - clamp01 t) ^ 3

private lemma clamp01_of_nonpos {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  unfold clamp01
  rw [min_eq_right (by linarith), max_eq_left ht]

private lemma clamp01_of_ge_one {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  unfold clamp01
  rw [min_eq_left ht, max_eq_right (by norm_num)]

private lemma clamp01_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right ht1, max_eq_right ht0]

private lemma clamp01_mem_Icc (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := by
  unfold clamp01
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clamp01_symm (t : ℝ) : clamp01 (1 - t) = 1 - clamp01 t := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [clamp01_of_nonpos ht0, clamp01_of_ge_one (by linarith)]; ring
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [clamp01_of_mem_Icc ht0.le ht1, clamp01_of_mem_Icc (by linarith) (by linarith)]
    · rw [clamp01_of_ge_one ht1.le, clamp01_of_nonpos (by linarith)]; ring

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma ramp_of_nonpos {t : ℝ} (ht : t ≤ 0) : ramp t = 0 := by
  unfold ramp rampPoly
  rw [clamp01_of_nonpos ht]
  norm_num

private lemma ramp_of_ge_one {t : ℝ} (ht : 1 ≤ t) : ramp t = 1 := by
  unfold ramp rampPoly
  rw [clamp01_of_ge_one ht]
  norm_num

private lemma ramp_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ramp t = rampPoly t := by
  unfold ramp
  rw [clamp01_of_mem_Icc ht0 ht1]

private lemma ramp_symm (t : ℝ) : ramp (1 - t) = 1 - ramp t := by
  unfold ramp
  rw [clamp01_symm]
  unfold rampPoly
  ring

private lemma rampDeriv_of_nonpos {t : ℝ} (ht : t ≤ 0) : rampDeriv t = 0 := by
  unfold rampDeriv
  rw [clamp01_of_nonpos ht]
  norm_num

private lemma rampDeriv_of_ge_one {t : ℝ} (ht : 1 ≤ t) : rampDeriv t = 0 := by
  unfold rampDeriv
  rw [clamp01_of_ge_one ht]
  norm_num

private lemma rampDeriv_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rampDeriv t = 140 * t ^ 3 * (1 - t) ^ 3 := by
  unfold rampDeriv
  rw [clamp01_of_mem_Icc ht0 ht1]

private lemma rampDeriv_nonneg (t : ℝ) : 0 ≤ rampDeriv t := by
  unfold rampDeriv
  have hc := clamp01_mem_Icc t
  have h1 : 0 ≤ 1 - clamp01 t := by linarith [hc.2]
  have h2 : 0 ≤ (clamp01 t) ^ 3 := pow_nonneg hc.1 3
  have h3 : 0 ≤ (1 - clamp01 t) ^ 3 := pow_nonneg h1 3
  positivity

private lemma continuous_ramp : Continuous ramp := by
  unfold ramp rampPoly
  exact (((continuous_const.mul (continuous_clamp01.pow 4)).sub
    (continuous_const.mul (continuous_clamp01.pow 5))).add
    (continuous_const.mul (continuous_clamp01.pow 6))).sub
    (continuous_const.mul (continuous_clamp01.pow 7))

private lemma continuous_rampDeriv : Continuous rampDeriv := by
  unfold rampDeriv
  exact (continuous_const.mul (continuous_clamp01.pow 3)).mul
    ((continuous_const.sub continuous_clamp01).pow 3)

private lemma rampPoly_factor (t : ℝ) :
    rampPoly t = t ^ 4 * (20 * (1 - t) ^ 3 + 10 * (1 - t) ^ 2 + 4 * (1 - t) + 1) := by
  unfold rampPoly
  ring

private lemma ramp_bounds_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 4 ≤ ramp t ∧ ramp t ≤ 35 * t ^ 4 := by
  rw [ramp_of_mem_Icc ht0 ht1, rampPoly_factor]
  have h1 : 0 ≤ 1 - t := by linarith
  have h2 : 1 - t ≤ 1 := by linarith
  have hp2 : 0 ≤ (1 - t) ^ 2 ∧ (1 - t) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith only [h1, h2]⟩
  have hp3 : 0 ≤ (1 - t) ^ 3 ∧ (1 - t) ^ 3 ≤ 1 :=
    ⟨pow_nonneg h1 3, by nlinarith only [h1, h2, hp2.1, hp2.2]⟩
  have hfac_lo : 1 ≤ 20 * (1 - t) ^ 3 + 10 * (1 - t) ^ 2 + 4 * (1 - t) + 1 := by
    linarith [hp2.1, hp3.1]
  have hfac_hi : 20 * (1 - t) ^ 3 + 10 * (1 - t) ^ 2 + 4 * (1 - t) + 1 ≤ 35 := by
    linarith [hp2.2, hp3.2]
  have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
  exact ⟨by nlinarith only [ht4, hfac_lo], by nlinarith only [ht4, hfac_hi]⟩

private lemma hasDerivAt_rampPoly (t : ℝ) :
    HasDerivAt rampPoly (140 * t ^ 3 * (1 - t) ^ 3) t := by
  unfold rampPoly
  have h4 := ((hasDerivAt_pow 4 t).const_mul (35 : ℝ))
  have h5 := ((hasDerivAt_pow 5 t).const_mul (84 : ℝ))
  have h6 := ((hasDerivAt_pow 6 t).const_mul (70 : ℝ))
  have h7 := ((hasDerivAt_pow 7 t).const_mul (20 : ℝ))
  have heq : 35 * (↑(4 : ℕ) * t ^ (4 - 1)) - 84 * (↑(5 : ℕ) * t ^ (5 - 1)) +
      70 * (↑(6 : ℕ) * t ^ (6 - 1)) - 20 * (↑(7 : ℕ) * t ^ (7 - 1)) =
      140 * t ^ 3 * (1 - t) ^ 3 := by
    norm_num; ring
  rw [← heq]
  exact ((h4.sub h5).add h6).sub h7

private lemma hasDerivAt_ramp_zero : HasDerivAt ramp 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), slope ramp 0 s = 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≤ 0 := le_of_lt hs
      simp [slope, ramp_of_nonpos hs0, ramp_of_nonpos le_rfl]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖slope ramp 0 s‖ ≤ 35 * s ^ 3 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
      rw [slope_def_field, ramp_of_nonpos le_rfl, sub_zero, sub_zero, Real.norm_eq_abs]
      have hb := ramp_bounds_Icc hs.1.le hs.2.le
      have hnn : 0 ≤ ramp s := le_trans (pow_nonneg hs.1.le 4) hb.1
      rw [abs_of_nonneg (div_nonneg hnn hs.1.le), div_le_iff₀ hs.1]
      have : 35 * s ^ 3 * s = 35 * s ^ 4 := by ring
      linarith [hb.2]
    have htend0 : Tendsto (fun s : ℝ => 35 * s ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => (35 : ℝ) * s ^ 3) :=
        continuous_const.mul (continuous_pow 3)
      have h : Tendsto (fun s : ℝ => (35 : ℝ) * s ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 ((35 : ℝ) * (0 : ℝ) ^ 3))
        :=
        (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using h
    exact squeeze_zero_norm' hbound htend0

private lemma hasDerivAt_ramp (t : ℝ) : HasDerivAt ramp (rampDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [rampDeriv_of_nonpos ht0.le]
    have hev : ramp =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      exact ramp_of_nonpos (le_of_lt hs)
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [rampDeriv_of_nonpos le_rfl]
    exact hasDerivAt_ramp_zero
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [rampDeriv_of_mem_Icc ht0.le ht1.le]
      have hev : ramp =ᶠ[𝓝 t] rampPoly := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        exact ramp_of_mem_Icc hs.1.le hs.2.le
      exact (hasDerivAt_rampPoly t).congr_of_eventuallyEq hev
    · rw [rampDeriv_of_ge_one le_rfl]
      have hfun : ramp = fun s => 1 - ramp (1 - s) := by
        funext s; linarith [ramp_symm s]
      rw [hfun]
      have h0_at : HasDerivAt ramp 0 ((fun s : ℝ => 1 - s) 1) := by simpa using hasDerivAt_ramp_zero
      have hsub_d : HasDerivAt (fun s : ℝ => 1 - s) (-1) 1 := by
        have h01 : (0 : ℝ) - 1 = -1 := by norm_num
        rw [← h01]
        exact (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
      have hcomp : HasDerivAt (fun s : ℝ => ramp (1 - s)) 0 1 := by
        simpa [Function.comp_def] using h0_at.comp (1 : ℝ) hsub_d
      have h00 : (0 : ℝ) - 0 = 0 := by norm_num
      rw [← h00]
      exact (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hcomp
    · rw [rampDeriv_of_ge_one ht1.le]
      have hev : ramp =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        exact ramp_of_ge_one (le_of_lt hs)
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

private lemma deriv_ramp (t : ℝ) : deriv ramp t = rampDeriv t :=
  (hasDerivAt_ramp t).deriv

private lemma monotone_ramp : Monotone ramp :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_ramp t).differentiableAt)
    (fun t => by rw [deriv_ramp]; exact rampDeriv_nonneg t)

private lemma ramp_mem_Icc (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 := by
  constructor
  · rcases le_or_gt t 0 with ht | ht
    · rw [ramp_of_nonpos ht]
    · rw [← ramp_of_nonpos (le_refl (0 : ℝ))]; exact monotone_ramp ht.le
  · rcases le_or_gt 1 t with ht | ht
    · rw [ramp_of_ge_one ht]
    · rw [← ramp_of_ge_one (le_refl (1 : ℝ))]; exact monotone_ramp ht.le

private lemma ramp_pos_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < ramp t ∧ ramp t < 1 := by
  have hb := ramp_bounds_Icc ht0.le ht1.le
  have hb' := ramp_bounds_Icc (show 0 ≤ 1 - t by linarith) (show 1 - t ≤ 1 by linarith)
  have h1 : 0 < t ^ 4 := pow_pos ht0 4
  have h2 : 0 < (1 - t) ^ 4 := pow_pos (by linarith) 4
  have hsym := ramp_symm t
  exact ⟨by linarith, by linarith⟩

/-- Symmetry of `invPiece` under negation. -/
private lemma invPiece_neg (k : Fin 6) {w : ℂ} (hw : w ∈ H k) :
    invPiece (negIdx k) (-w) = -invPiece k w := by
  have hmem1 : -invPiece k w ∈ P (negIdx k) := (neg_mem_P_iff k _).mpr (invPiece_mem k hw)
  have hnw : -w ∈ H (negIdx k) := by
    have := cubicMap_mem_H (negIdx k) hmem1
    rwa [cubicMap_neg, cubicMap_invPiece k hw] at this
  exact cubicMap_injOn_P (negIdx k) (invPiece_mem (negIdx k) hnw) hmem1
    (by rw [cubicMap_invPiece (negIdx k) hnw, cubicMap_neg, cubicMap_invPiece k hw])

/-- Single geodesic segment inside piece `P k` from `a` to `b` parameterized by `ramp`. -/
private noncomputable def segCurve (k : Fin 6) (a b : ℂ) (t : ℝ) : ℂ :=
  invPiece k (((1 - ramp t : ℝ) : ℂ) * cubicMap a + ((ramp t : ℝ) : ℂ) * cubicMap b)

private noncomputable def segDeriv (k : Fin 6) (a b : ℂ) (t : ℝ) : ℂ :=
  if 0 < t ∧ t < 1 then
    ((rampDeriv t : ℝ) : ℂ) * (cubicMap b - cubicMap a) / ((segCurve k a b t) ^ 2 - 1)
  else 0

private lemma segLine_mem_H (k : Fin 6) {a b : ℂ} (ha : a ∈ P k) (hb : b ∈ P k) (t : ℝ) :
    ((1 - ramp t : ℝ) : ℂ) * cubicMap a + ((ramp t : ℝ) : ℂ) * cubicMap b ∈ H k := by
  have hma := cubicMap_mem_H k ha
  have hmb := cubicMap_mem_H k hb
  have hr := ramp_mem_Icc t
  have hr1 : 0 ≤ 1 - ramp t := by linarith [hr.2]
  have him : (((1 - ramp t : ℝ) : ℂ) * cubicMap a + ((ramp t : ℝ) : ℂ) * cubicMap b).im =
      (1 - ramp t) * (cubicMap a).im + ramp t * (cubicMap b).im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
  rcases fin6_eq k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [H, Set.mem_ofPred_eq] at hma hmb ⊢ <;> rw [him]
  · exact add_nonneg (mul_nonneg hr1 hma) (mul_nonneg hr.1 hmb)
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr1 hma)
      (mul_nonpos_of_nonneg_of_nonpos hr.1 hmb)
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr1 hma)
      (mul_nonpos_of_nonneg_of_nonpos hr.1 hmb)
  · exact add_nonneg (mul_nonneg hr1 hma) (mul_nonneg hr.1 hmb)
  · exact add_nonneg (mul_nonneg hr1 hma) (mul_nonneg hr.1 hmb)
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr1 hma)
      (mul_nonpos_of_nonneg_of_nonpos hr.1 hmb)

private lemma cubicMap_segCurve (k : Fin 6) {a b : ℂ} (ha : a ∈ P k) (hb : b ∈ P k) (t : ℝ) :
    cubicMap (segCurve k a b t) =
      ((1 - ramp t : ℝ) : ℂ) * cubicMap a + ((ramp t : ℝ) : ℂ) * cubicMap b :=
  cubicMap_invPiece k (segLine_mem_H k ha hb t)

private lemma segCurve_of_nonpos (k : Fin 6) {a b : ℂ} (ha : a ∈ P k) {t : ℝ} (ht : t ≤ 0) :
    segCurve k a b t = a := by
  unfold segCurve
  rw [ramp_of_nonpos ht]
  simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
  exact invPiece_cubicMap k ha

private lemma segCurve_of_ge_one (k : Fin 6) {a b : ℂ} (hb : b ∈ P k) {t : ℝ} (ht : 1 ≤ t) :
    segCurve k a b t = b := by
  unfold segCurve
  rw [ramp_of_ge_one ht]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add]
  exact invPiece_cubicMap k hb

private lemma segCurve_symm (k : Fin 6) (a b : ℂ) (t : ℝ) :
    segCurve k a b (1 - t) = segCurve k b a t := by
  unfold segCurve
  rw [ramp_symm]
  congr 1
  push_cast
  ring

private lemma segCurve_neg (k : Fin 6) {a b : ℂ} (ha : a ∈ P k) (hb : b ∈ P k) (t : ℝ) :
    segCurve (negIdx k) (-a) (-b) t = -segCurve k a b t := by
  unfold segCurve
  rw [cubicMap_neg, cubicMap_neg]
  have heq : ((1 - ramp t : ℝ) : ℂ) * -cubicMap a + ((ramp t : ℝ) : ℂ) * -cubicMap b =
      -(((1 - ramp t : ℝ) : ℂ) * cubicMap a + ((ramp t : ℝ) : ℂ) * cubicMap b) := by ring
  rw [heq, invPiece_neg k (segLine_mem_H k ha hb t)]

private lemma continuous_segCurve (k : Fin 6) {a b : ℂ} (ha : a ∈ P k) (hb : b ∈ P k) :
    Continuous (segCurve k a b) := by
  unfold segCurve
  have hL : Continuous (fun t : ℝ =>
      ((1 - ramp t : ℝ) : ℂ) * cubicMap a + ((ramp t : ℝ) : ℂ) * cubicMap b) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_ramp)).mul
      continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_ramp).mul continuous_const)
  exact (continuousOn_invPiece k).comp_continuous hL (segLine_mem_H k ha hb)

private lemma hasDerivAt_segLine (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((1 - ramp s : ℝ) : ℂ) * cubicMap a + ((ramp s : ℝ) : ℂ) * cubicMap b)
      (((rampDeriv t : ℝ) : ℂ) * (cubicMap b - cubicMap a)) t := by
  have hr : HasDerivAt (fun s : ℝ => (ramp s : ℂ)) (rampDeriv t : ℂ) t :=
    (hasDerivAt_ramp t).ofReal_comp
  have h1 : HasDerivAt (fun s : ℝ => ((1 - ramp s : ℝ) : ℂ) * cubicMap a)
      (-(rampDeriv t : ℂ) * cubicMap a) t := by
    have : (fun s : ℝ => ((1 - ramp s : ℝ) : ℂ) * cubicMap a) =
        fun s : ℝ => ((1 : ℂ) - (ramp s : ℂ)) * cubicMap a := by
      funext s; push_cast; rfl
    rw [this]
    simpa using ((hasDerivAt_const t (1 : ℂ)).sub hr).mul_const (cubicMap a)
  have h2 : HasDerivAt (fun s : ℝ => ((ramp s : ℝ) : ℂ) * cubicMap b)
      ((rampDeriv t : ℂ) * cubicMap b) t := hr.mul_const (cubicMap b)
  have heq : -(rampDeriv t : ℂ) * cubicMap a + (rampDeriv t : ℂ) * cubicMap b =
      ((rampDeriv t : ℝ) : ℂ) * (cubicMap b - cubicMap a) := by ring
  rw [← heq]
  exact h1.add h2

/-- First-principles derivative of any continuous branch `γ` of `cubicMap⁻¹ ∘ L` at
  a non-critical point! -/
private lemma hasDerivAt_of_cubicMap_comp {γ L : ℝ → ℂ} {t₀ : ℝ} {v : ℂ}
    (hγ_cont : ContinuousAt γ t₀) (hcomp : ∀ s, cubicMap (γ s) = L s)
    (hL : HasDerivAt L v t₀) (hcrit : (γ t₀) ^ 2 - 1 ≠ 0) :
    HasDerivAt γ (v / ((γ t₀) ^ 2 - 1)) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hL_slope : Tendsto (slope L t₀) (𝓝[≠] t₀) (𝓝 v) := hL.tendsto_slope
  let Q : ℝ → ℂ := fun s => ((γ s) ^ 2 + γ s * γ t₀ + (γ t₀) ^ 2 - 3) / 3
  have hQ_tend : Tendsto Q (𝓝[≠] t₀) (𝓝 ((γ t₀) ^ 2 - 1)) := by
    have hcontQ : ContinuousAt Q t₀ :=
      ((((hγ_cont.pow 2).add (hγ_cont.mul continuousAt_const)).add continuousAt_const).sub
        continuousAt_const).div_const 3
    have hQ0 : Q t₀ = (γ t₀) ^ 2 - 1 := by dsimp [Q]; ring
    rw [← hQ0]
    exact hcontQ.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun s => slope L t₀ s / Q s) (𝓝[≠] t₀) (𝓝 (v / ((γ t₀) ^ 2 - 1))) :=
    hL_slope.div hQ_tend hcrit
  have hev : ∀ᶠ s in 𝓝[≠] t₀, slope γ t₀ s = slope L t₀ s / Q s := by
    have hQne : ∀ᶠ s in 𝓝[≠] t₀, Q s ≠ 0 :=
      hQ_tend.eventually_ne hcrit
    filter_upwards [hQne] with s hQs
    have hfac : L s - L t₀ = (γ s - γ t₀) * Q s := by
      rw [← hcomp s, ← hcomp t₀]
      unfold cubicMap
      dsimp [Q]
      ring
    simp only [slope, vsub_eq_sub, Complex.real_smul]
    rw [hfac, mul_div_assoc, mul_div_cancel_right₀ _ hQs]
  exact hdiv.congr' (hev.mono fun _ h => h.symm)

/-- Branch-point derivative & continuity of `segDeriv` at `t = 0` when `a = 1`, `b ≠ 1`. -/
private lemma segCurve_branch_one (k : Fin 6) {b : ℂ} (h1 : (1 : ℂ) ∈ P k) (hb : b ∈ P k)
    (hb_ne : b ≠ 1)
    (hcrit : ∀ t ∈ Set.Ioo (0 : ℝ) 1, segCurve k 1 b t ≠ 1 ∧ segCurve k 1 b t ≠ -1) :
    HasDerivAt (segCurve k 1 b) 0 0 ∧ ContinuousAt (segDeriv k 1 b) 0 := by
  let γ := segCurve k 1 b
  have hγ_cont : Continuous γ := continuous_segCurve k h1 hb
  have hγ0 : γ 0 = 1 := segCurve_of_nonpos k h1 le_rfl
  have hf_ne : cubicMap b - cubicMap 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h => hb_ne (cubicMap_injOn_P k hb h1 h))
  set D : ℝ := ‖cubicMap b - cubicMap 1‖
  have hD_pos : 0 < D := norm_pos_iff.mpr hf_ne
  -- Key identity: `(γ s - 1)^2 * (γ s + 2) / 3 = ramp s * (cubicMap b - cubicMap 1)`
  have hkey : ∀ s : ℝ,
    (γ s - 1) ^ 2 * (γ s + 2) / 3 = ((ramp s : ℝ) : ℂ) * (cubicMap b - cubicMap 1) := by
    intro s
    rw [← cubicMap_add_two_thirds (γ s), cubicMap_segCurve k h1 hb s, cubicMap_one]
    push_cast; ring
  have hball : ∀ᶠ s in 𝓝 (0 : ℝ), ‖γ s - 1‖ < 1 / 2 := by
    have := (Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := 0))) (1 / 2) (by norm_num)
    obtain ⟨δ, hδ, h⟩ := this
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
    simpa [hγ0, dist_eq_norm] using h hs
  have hnorm_bounds : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Real.sqrt (3 / 4 * D) * s ^ 2 ≤ ‖γ s - 1‖ ∧
      ‖γ s - 1‖ ≤ Real.sqrt (105 / 2 * D) * s ^ 2 ∧
      1 ≤ ‖γ s + 1‖ := by
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs_ball hs_Ioo
    have h2_lo : (2 : ℝ) ≤ ‖γ s + 2‖ := by
      have htri : ‖(3 : ℂ)‖ - ‖γ s - 1‖ ≤ ‖(3 : ℂ) + (γ s - 1)‖ := by
        have := norm_sub_norm_le (3 : ℂ) (-(γ s - 1))
        rwa [sub_neg_eq_add, norm_neg] at this
      have h3 : (3 : ℂ) + (γ s - 1) = γ s + 2 := by ring
      have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [h3, hn3] at htri
      linarith
    have h2_hi : ‖γ s + 2‖ ≤ 4 := by
      have h3 : γ s + 2 = (3 : ℂ) + (γ s - 1) := by ring
      have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      have := norm_add_le (3 : ℂ) (γ s - 1)
      rw [← h3, hn3] at this
      linarith
    have h1_lo : (1 : ℝ) ≤ ‖γ s + 1‖ := by
      have htri : ‖(2 : ℂ)‖ - ‖γ s - 1‖ ≤ ‖(2 : ℂ) + (γ s - 1)‖ := by
        have := norm_sub_norm_le (2 : ℂ) (-(γ s - 1))
        rwa [sub_neg_eq_add, norm_neg] at this
      have h2 : (2 : ℂ) + (γ s - 1) = γ s + 1 := by ring
      have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2, hn2] at htri
      linarith
    have hnorm_eq : ‖γ s - 1‖ ^ 2 * ‖γ s + 2‖ / 3 = ramp s * D := by
      have h := congr_arg norm (hkey s)
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (ramp_mem_Icc s).1] at h
      have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rwa [hn3] at h
    have hrb := ramp_bounds_Icc hs_Ioo.1.le hs_Ioo.2.le
    have hsq_lo : 3 / 4 * D * s ^ 4 ≤ ‖γ s - 1‖ ^ 2 := by
      nlinarith only [hnorm_eq, hrb.1, h2_hi, hD_pos, norm_nonneg (γ s - 1)]
    have hsq_hi : ‖γ s - 1‖ ^ 2 ≤ 105 / 2 * D * s ^ 4 := by
      nlinarith only [hnorm_eq, hrb.2, h2_lo, hD_pos, norm_nonneg (γ s - 1)]
    have hlo : Real.sqrt (3 / 4 * D) * s ^ 2 ≤ ‖γ s - 1‖ := by
      have hsq : (Real.sqrt (3 / 4 * D) * s ^ 2) ^ 2 ≤ ‖γ s - 1‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
        simpa using hsq_lo
      have hprod : 0 ≤ Real.sqrt (3 / 4 * D) * s ^ 2 :=
        mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
      nlinarith only [hsq, hprod, norm_nonneg (γ s - 1)]
    have hhi : ‖γ s - 1‖ ≤ Real.sqrt (105 / 2 * D) * s ^ 2 := by
      have hsq : ‖γ s - 1‖ ^ 2 ≤ (Real.sqrt (105 / 2 * D) * s ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
        simpa using hsq_hi
      have hprod : 0 ≤ Real.sqrt (105 / 2 * D) * s ^ 2 :=
        mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
      nlinarith only [hsq, hprod, norm_nonneg (γ s - 1)]
    exact ⟨hlo, hhi, h1_lo⟩
  constructor
  · -- Prove `HasDerivAt γ 0 0`
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), slope γ 0 s = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [slope, γ, segCurve_of_nonpos k h1 (le_of_lt hs), segCurve_of_nonpos k h1 le_rfl]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · have hslope_bound : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          ‖slope γ 0 s‖ ≤ Real.sqrt (105 / 2 * D) * s := by
        filter_upwards [hnorm_bounds, self_mem_nhdsWithin] with s hs hs0
        have hs_pos : 0 < s := Set.mem_Ioi.mp hs0
        simp only [slope, vsub_eq_sub, sub_zero, hγ0, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hs_pos]
        rw [inv_mul_le_iff₀ hs_pos]
        have : s * (Real.sqrt (105 / 2 * D) * s) = Real.sqrt (105 / 2 * D) * s ^ 2 := by ring
        linarith [hs.2.1]
      have htend0 : Tendsto (fun s : ℝ => Real.sqrt (105 / 2 * D) * s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ => Real.sqrt (105 / 2 * D) * s) :=
          continuous_const.mul continuous_id
        have h : Tendsto (fun s : ℝ => Real.sqrt (105 / 2 * D) * s) (𝓝[>] (0 : ℝ))
            (𝓝 (Real.sqrt (105 / 2 * D) * (0 : ℝ))) :=
          (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa using h
      exact squeeze_zero_norm' hslope_bound htend0
  · -- Prove `ContinuousAt (segDeriv k 1 b) 0`
    rw [ContinuousAt]
    have hsd0 : segDeriv k 1 b 0 = 0 := by simp [segDeriv]
    rw [hsd0, ← nhdsLT_sup_nhdsGE (0 : ℝ), tendsto_sup]
    constructor
    · have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), segDeriv k 1 b s = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s < 0 := Set.mem_Iio.mp hs
        simp [segDeriv, not_lt_of_gt hs']
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · -- On `𝓝[≥] 0`: `s = 0` gives `0`; `s > 0` bounded by `C * s`!
      set C : ℝ := 140 * D / Real.sqrt (3 / 4 * D)
      have hsqrt_pos : 0 < Real.sqrt (3 / 4 * D) := Real.sqrt_pos.mpr (by positivity)
      have hbound : ∀ᶠ s in 𝓝[≥] (0 : ℝ), ‖segDeriv k 1 b s‖ ≤ C * s := by
        have hball_ge : ∀ᶠ s in 𝓝[≥] (0 : ℝ), ‖γ s - 1‖ < 1 / 2 :=
          hball.filter_mono nhdsWithin_le_nhds
        filter_upwards [hball_ge, Ico_mem_nhdsGE (show (0 : ℝ) < 1 by norm_num)] with
          s hs_ball hs_Ico
        rcases eq_or_lt_of_le hs_Ico.1 with rfl | hs_pos
        · simp [segDeriv]
        · have hs_Ioo : 0 < s ∧ s < 1 := ⟨hs_pos, hs_Ico.2⟩
          -- Re-derive the lower bound on `‖γ s - 1‖` and `‖γ s + 1‖` from `hs_ball`
          have h2_hi : ‖γ s + 2‖ ≤ 4 := by
            have h3 : γ s + 2 = (3 : ℂ) + (γ s - 1) := by ring
            have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
            have := norm_add_le (3 : ℂ) (γ s - 1)
            rw [← h3, hn3] at this; linarith
          have h1_lo : (1 : ℝ) ≤ ‖γ s + 1‖ := by
            have htri : ‖(2 : ℂ)‖ - ‖γ s - 1‖ ≤ ‖(2 : ℂ) + (γ s - 1)‖ := by
              have := norm_sub_norm_le (2 : ℂ) (-(γ s - 1))
              rwa [sub_neg_eq_add, norm_neg] at this
            have h2 : (2 : ℂ) + (γ s - 1) = γ s + 1 := by ring
            have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
            rw [h2, hn2] at htri; linarith
          have hnorm_eq : ‖γ s - 1‖ ^ 2 * ‖γ s + 2‖ / 3 = ramp s * D := by
            have h := congr_arg norm (hkey s)
            simp only [norm_div, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (ramp_mem_Icc s).1] at h
            have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
            rwa [hn3] at h
          have hrb := ramp_bounds_Icc hs_pos.le hs_Ico.2.le
          have hsq_lo : 3 / 4 * D * s ^ 4 ≤ ‖γ s - 1‖ ^ 2 := by
            nlinarith only [hnorm_eq, hrb.1, h2_hi, hD_pos, norm_nonneg (γ s - 1)]
          have hlo : Real.sqrt (3 / 4 * D) * s ^ 2 ≤ ‖γ s - 1‖ := by
            have hsq : (Real.sqrt (3 / 4 * D) * s ^ 2) ^ 2 ≤ ‖γ s - 1‖ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]; simpa using hsq_lo
            have hprod : 0 ≤ Real.sqrt (3 / 4 * D) * s ^ 2 := mul_nonneg hsqrt_pos.le (sq_nonneg _)
            nlinarith only [hsq, hprod, norm_nonneg (γ s - 1)]
          have hden_pos : 0 < ‖(γ s) ^ 2 - 1‖ := by
            have hc := hcrit s hs_Ioo
            have hfac : (γ s) ^ 2 - 1 = (γ s - 1) * (γ s + 1) := by ring
            rw [hfac, norm_mul]
            exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hc.1))
              (norm_pos_iff.mpr (by intro h; exact hc.2 (eq_neg_of_add_eq_zero_left h)))
          have hden_lo : Real.sqrt (3 / 4 * D) * s ^ 2 ≤ ‖(γ s) ^ 2 - 1‖ := by
            have hfac : (γ s) ^ 2 - 1 = (γ s - 1) * (γ s + 1) := by ring
            rw [hfac, norm_mul]
            nlinarith only [hlo, h1_lo, hsqrt_pos, sq_nonneg s, norm_nonneg (γ s - 1)]
          have hrd_le : rampDeriv s ≤ 140 * s ^ 3 := by
            rw [rampDeriv_of_mem_Icc hs_pos.le hs_Ico.2.le]
            have h1s : (1 - s) ^ 3 ≤ 1 := by
              have h1 : 0 ≤ 1 - s := by linarith [hs_Ico.2]
              have h2 : 1 - s ≤ 1 := by linarith [hs_pos]
              have hp2 : (1 - s) ^ 2 ≤ 1 := by nlinarith only [h1, h2]
              nlinarith only [h1, h2, hp2]
            nlinarith only [h1s, pow_nonneg hs_pos.le 3]
          simp only [segDeriv, if_pos hs_Ioo, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (rampDeriv_nonneg s)]
          rw [div_le_iff₀ hden_pos]
          have hCeq : C * (Real.sqrt (3 / 4 * D) * s ^ 2) = 140 * D * s ^ 2 := by
            dsimp [C]
            have hne : Real.sqrt (3 / 4 * D) ≠ 0 := ne_of_gt hsqrt_pos
            field_simp [hne]
          have hCnn : 0 ≤ C := by dsimp [C]; positivity
          calc rampDeriv s * ‖cubicMap b - cubicMap 1‖
              = rampDeriv s * D := rfl
            _ ≤ (140 * s ^ 3) * D := mul_le_mul_of_nonneg_right hrd_le hD_pos.le
            _ = C * s * (Real.sqrt (3 / 4 * D) * s ^ 2) := by
                  have h : C * s * (Real.sqrt (3 / 4 * D) * s ^ 2) =
                      (C * (Real.sqrt (3 / 4 * D) * s ^ 2)) * s := by ring
                  rw [h, hCeq]; ring
            _ ≤ C * s * ‖(γ s) ^ 2 - 1‖ :=
                  mul_le_mul_of_nonneg_left hden_lo (mul_nonneg hCnn hs_pos.le)
      have htend0 : Tendsto (fun s : ℝ => C * s) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ => C * s) := continuous_const.mul continuous_id
        have h : Tendsto (fun s : ℝ => C * s) (𝓝[≥] (0 : ℝ)) (𝓝 (C * (0 : ℝ))) :=
          (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa using h
      exact squeeze_zero_norm' hbound htend0

/-- Complete `C¹`, geodesic, and exact length characterization of a critical-free `segCurve`. -/
private lemma segCurve_good (k : Fin 6) {a b : ℂ} (ha : a ∈ P k) (hb : b ∈ P k)
    (hcrit : ∀ t ∈ Set.Ioo (0 : ℝ) 1, segCurve k a b t ≠ 1 ∧ segCurve k a b t ≠ -1) :
    ContDiff ℝ 1 (segCurve k a b) ∧
      (∀ t ≤ 0, segCurve k a b t = a) ∧
      (∀ t ≥ 1, segCurve k a b t = b) ∧
      IsPiecewiseGeodesic (segCurve k a b) ∧
      curveLength (segCurve k a b) = ‖cubicMap a - cubicMap b‖ := by
  have hle0 : ∀ t ≤ 0, segCurve k a b t = a := fun t ht => segCurve_of_nonpos k ha ht
  have hge1 : ∀ t ≥ 1, segCurve k a b t = b := fun t ht => segCurve_of_ge_one k hb ht
  have hgeo : IsPiecewiseGeodesic (segCurve k a b) := by
    refine ⟨1, ![0, 1], ?_, rfl, rfl, fun i => ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all
    · fin_cases i
      refine ⟨cubicMap a, cubicMap b, ramp, monotone_ramp.monotoneOn _,
        ramp_of_nonpos le_rfl, ramp_of_ge_one le_rfl, fun t _ => cubicMap_segCurve k ha hb t⟩
  by_cases hab : a = b
  · subst hab
    have hconst : segCurve k a a = fun _ => a := by
      funext t
      unfold segCurve
      have : ((1 - ramp t : ℝ) : ℂ) * cubicMap a + ((ramp t : ℝ) : ℂ) * cubicMap a = cubicMap a :=
        by
        push_cast; ring
      rw [this, invPiece_cubicMap k ha]
    refine ⟨by rw [hconst]; exact contDiff_const, hle0, hge1, hgeo, ?_⟩
    unfold curveLength
    rw [hconst, sub_self, norm_zero]
    simp [deriv_const]
  · -- `a ≠ b`: prove `HasDerivAt` and `Continuous (segDeriv k a b)`
    have hγ_cont : Continuous (segCurve k a b) := continuous_segCurve k ha hb
    -- Helper at `t = 0` for any `(k', a', b')` with `a' ≠ b'`:
    have hat0 : ∀ (k' : Fin 6) (a' b' : ℂ), a' ∈ P k' → b' ∈ P k' → a' ≠ b' →
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, segCurve k' a' b' t ≠ 1 ∧ segCurve k' a' b' t ≠ -1) →
        HasDerivAt (segCurve k' a' b') 0 0 ∧ ContinuousAt (segDeriv k' a' b') 0 := by
      intro k' a' b' ha' hb' hne' hc'
      by_cases ha1 : a' = 1
      · subst ha1; exact segCurve_branch_one k' ha' hb' (Ne.symm hne') hc'
      · by_cases ham1 : a' = -1
        · subst ham1
          have h1n : (1 : ℂ) ∈ P (negIdx k') := by
            have := (neg_mem_P_iff k' (-1)).mpr ha'; simpa using this
          have hbn : -b' ∈ P (negIdx k') := (neg_mem_P_iff k' b').mpr hb'
          have hc_neg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
              segCurve (negIdx k') 1 (-b') t ≠ 1 ∧ segCurve (negIdx k') 1 (-b') t ≠ -1 := by
            intro t ht
            have hsn : segCurve (negIdx k') 1 (-b') t = -segCurve k' (-1) b' t := by
              have := segCurve_neg k' ha' hb' t; simpa using this
            rw [hsn]
            exact ⟨fun h => (hc' t ht).2 (by linear_combination -h),
              fun h => (hc' t ht).1 (by linear_combination -h)⟩
          have hbr :=
            segCurve_branch_one (negIdx k') h1n hbn (fun h => hne' (by linear_combination h)) hc_neg
          have hcurve_eq : segCurve k' (-1) b' = -segCurve (negIdx k') 1 (-b') := by
            funext t
            have := segCurve_neg k' ha' hb' t
            simp only [neg_neg] at this
            simp only [Pi.neg_apply, this, neg_neg]
          have hderiv_eq : segDeriv k' (-1) b' = -segDeriv (negIdx k') 1 (-b') := by
            funext t
            simp only [Pi.neg_apply]
            unfold segDeriv
            split_ifs with ht
            · have hsn : segCurve (negIdx k') 1 (-b') t = -segCurve k' (-1) b' t := by
                have := segCurve_neg k' ha' hb' t; simpa using this
              rw [hsn, neg_sq, cubicMap_neg, cubicMap_neg, cubicMap_one]
              ring
            · simp
          rw [hcurve_eq, hderiv_eq]
          exact ⟨by simpa using hbr.1.neg, hbr.2.neg⟩
        · -- Non-critical `a' ≠ ±1`!
          have hnz : a' ^ 2 - 1 ≠ 0 := by
            have hfac : a' ^ 2 - 1 = (a' - 1) * (a' + 1) := by ring
            rw [hfac]
            exact mul_ne_zero (sub_ne_zero.mpr ha1) (fun h => ham1 (eq_neg_of_add_eq_zero_left h))
          have hγ0 : segCurve k' a' b' 0 = a' := segCurve_of_nonpos k' ha' le_rfl
          have hd0 : HasDerivAt (segCurve k' a' b') 0 0 := by
            have h := hasDerivAt_of_cubicMap_comp
              ((continuous_segCurve k' ha' hb').continuousAt (x := 0))
              (cubicMap_segCurve k' ha' hb') (hasDerivAt_segLine a' b' 0) (by rwa [hγ0])
            simpa [rampDeriv_of_nonpos le_rfl] using h
          have hc0 : ContinuousAt (segDeriv k' a' b') 0 := by
            let F : ℝ → ℂ := fun s =>
              ((rampDeriv s : ℝ) : ℂ) * (cubicMap b' - cubicMap a') /
                ((segCurve k' a' b' s) ^ 2 - 1)
            have hF_cont : ContinuousAt F 0 := by
              refine (((Complex.continuous_ofReal.comp continuous_rampDeriv).continuousAt).mul
                continuousAt_const).div ?_ (by rwa [hγ0])
              exact (((continuous_segCurve k' ha' hb').pow 2).sub continuous_const).continuousAt
            have hF0 : F 0 = 0 := by simp [F, rampDeriv_of_nonpos le_rfl]
            have hev : ∀ᶠ s in 𝓝 (0 : ℝ), segDeriv k' a' b' s = F s := by
              filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
              unfold segDeriv
              split_ifs with hIoo
              · rfl
              · have hs0 : s ≤ 0 := by
                  by_contra hgt; exact hIoo ⟨lt_of_not_ge hgt, hs⟩
                simp [F, rampDeriv_of_nonpos hs0]
            rw [ContinuousAt]
            have hsd0 : segDeriv k' a' b' 0 = 0 := by simp [segDeriv]
            rw [hsd0, ← hF0]
            exact hF_cont.tendsto.congr' (hev.mono fun _ h => h.symm)
          exact ⟨hd0, hc0⟩
    have hderiv_all : ∀ t : ℝ, HasDerivAt (segCurve k a b) (segDeriv k a b t) t := by
      intro t
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · have hsd : segDeriv k a b t = 0 := by simp [segDeriv, not_lt_of_gt ht0]
        rw [hsd]
        have hev : segCurve k a b =ᶠ[𝓝 t] fun _ => a := by
          filter_upwards [Iio_mem_nhds ht0] with s hs
          exact hle0 s (le_of_lt hs)
        exact (hasDerivAt_const t a).congr_of_eventuallyEq hev
      · have hsd : segDeriv k a b 0 = 0 := by simp [segDeriv]
        rw [hsd]
        exact (hat0 k a b ha hb hab hcrit).1
      · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
        · have hIoo : 0 < t ∧ t < 1 := ⟨ht0, ht1⟩
          have hsd : segDeriv k a b t =
              ((rampDeriv t : ℝ) : ℂ) * (cubicMap b - cubicMap a) / ((segCurve k a b t) ^ 2 - 1) :=
                by
            simp [segDeriv, hIoo]
          rw [hsd]
          have hnz : (segCurve k a b t) ^ 2 - 1 ≠ 0 := by
            have hc := hcrit t hIoo
            have hfac : (segCurve k a b t) ^ 2 - 1 =
              (segCurve k a b t - 1) * (segCurve k a b t + 1) := by ring
            rw [hfac]
            exact mul_ne_zero (sub_ne_zero.mpr hc.1) (fun h => hc.2 (eq_neg_of_add_eq_zero_left h))
          exact hasDerivAt_of_cubicMap_comp (hγ_cont.continuousAt) (cubicMap_segCurve k ha hb)
            (hasDerivAt_segLine a b t) hnz
        · -- `t = 1`: reduce to `t = 0` on reversed curve `segCurve k b a`!
          have hsd : segDeriv k a b 1 = 0 := by simp [segDeriv]
          rw [hsd]
          have hc_rev : ∀ s ∈ Set.Ioo (0 : ℝ) 1, segCurve k b a s ≠ 1 ∧ segCurve k b a s ≠ -1 := by
            intro s hs
            rw [← segCurve_symm k a b s]
            exact hcrit (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
          have h0 := (hat0 k b a hb ha (Ne.symm hab) hc_rev).1
          have hfun : segCurve k a b = fun s => segCurve k b a (1 - s) := by
            funext s; rw [← segCurve_symm k a b (1 - s), sub_sub_cancel]
          rw [hfun]
          have h0_at : HasDerivAt (segCurve k b a) 0 ((fun s : ℝ => 1 - s) 1) := by simpa using h0
          have hsub_d : HasDerivAt (fun s : ℝ => 1 - s) (-1) 1 := by
            have h01 : (0 : ℝ) - 1 = -1 := by norm_num
            rw [← h01]
            exact (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
          have hcomp := h0_at.scomp (1 : ℝ) hsub_d
          simpa [Function.comp_def] using hcomp
        · have hsd : segDeriv k a b t = 0 := by simp [segDeriv, not_lt_of_gt ht1]
          rw [hsd]
          have hev : segCurve k a b =ᶠ[𝓝 t] fun _ => b := by
            filter_upwards [Ioi_mem_nhds ht1] with s hs
            exact hge1 s (le_of_lt hs)
          exact (hasDerivAt_const t b).congr_of_eventuallyEq hev
    have hcont_deriv : Continuous (segDeriv k a b) := by
      rw [continuous_iff_continuousAt]
      intro t
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · have hev : segDeriv k a b =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
          filter_upwards [Iio_mem_nhds ht0] with s hs
          have hs' : s < 0 := Set.mem_Iio.mp hs
          simp [segDeriv, not_lt_of_gt hs']
        exact continuousAt_const.congr hev.symm
      · exact (hat0 k a b ha hb hab hcrit).2
      · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
        · let F : ℝ → ℂ := fun s =>
            ((rampDeriv s : ℝ) : ℂ) * (cubicMap b - cubicMap a) / ((segCurve k a b s) ^ 2 - 1)
          have hnz : (segCurve k a b t) ^ 2 - 1 ≠ 0 := by
            have hc := hcrit t ⟨ht0, ht1⟩
            have hfac : (segCurve k a b t) ^ 2 - 1 =
              (segCurve k a b t - 1) * (segCurve k a b t + 1) := by ring
            rw [hfac]
            exact mul_ne_zero (sub_ne_zero.mpr hc.1) (fun h => hc.2 (eq_neg_of_add_eq_zero_left h))
          have hF : ContinuousAt F t :=
            ((((Complex.continuous_ofReal.comp continuous_rampDeriv).continuousAt).mul
              continuousAt_const).div (((hγ_cont.pow 2).sub continuous_const).continuousAt) hnz)
          have hev : segDeriv k a b =ᶠ[𝓝 t] F := by
            filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
            simp [segDeriv, F, hs.1, hs.2]
          exact hF.congr hev.symm
        · -- `t = 1`: reduce continuity of `segDeriv k a b` at `1` to `segDeriv k b a` at `0`!
          have hc_rev : ∀ s ∈ Set.Ioo (0 : ℝ) 1, segCurve k b a s ≠ 1 ∧ segCurve k b a s ≠ -1 := by
            intro s hs
            rw [← segCurve_symm k a b s]
            exact hcrit (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
          have h0 := (hat0 k b a hb ha (Ne.symm hab) hc_rev).2
          have hfun : segDeriv k a b = fun s => -segDeriv k b a (1 - s) := by
            funext s
            unfold segDeriv
            have hIoo : (0 < s ∧ s < 1) ↔ (0 < 1 - s ∧ 1 - s < 1) := by
              constructor <;> intro h <;> constructor <;> linarith
            by_cases hs : 0 < s ∧ s < 1
            · rw [if_pos hs, if_pos (hIoo.mp hs), segCurve_symm k b a s]
              have hrd : rampDeriv (1 - s) = rampDeriv s := by
                unfold rampDeriv; rw [clamp01_symm]; ring
              rw [hrd]; ring
            · rw [if_neg hs, if_neg (fun h => hs (hIoo.mpr h)), neg_zero]
          rw [hfun]
          have h0_at : ContinuousAt (segDeriv k b a) ((fun s : ℝ => 1 - s) 1) := by simpa using h0
          have hsub_c : ContinuousAt (fun s : ℝ => 1 - s) 1 :=
            continuousAt_const.sub continuousAt_id
          have hcomp : ContinuousAt (fun s : ℝ => -segDeriv k b a (1 - s)) 1 :=
            (h0_at.comp hsub_c).neg
          exact hcomp
        · have hev : segDeriv k a b =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
            filter_upwards [Ioi_mem_nhds ht1] with s hs
            have hs' : 1 < s := Set.mem_Ioi.mp hs
            simp [segDeriv, not_lt_of_gt hs']
          exact continuousAt_const.congr hev.symm
    have hderiv_eq : deriv (segCurve k a b) = segDeriv k a b :=
      funext fun t => (hderiv_all t).deriv
    have hC1 : ContDiff ℝ 1 (segCurve k a b) :=
      contDiff_one_iff_deriv.mpr ⟨fun t => (hderiv_all t).differentiableAt, hderiv_eq ▸ hcont_deriv⟩
    refine ⟨hC1, hle0, hge1, hgeo, ?_⟩
    -- Compute exact `curveLength` via FTC!
    unfold curveLength
    have hint_eq : ∫ t in (0 : ℝ)..1,
        Real.sqrt (metricWeight (segCurve k a b t)) * ‖deriv (segCurve k a b) t‖ =
        ∫ t in (0 : ℝ)..1, rampDeriv t * ‖cubicMap b - cubicMap a‖ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [sqrt_metricWeight_eq, hderiv_eq]
      unfold segDeriv
      split_ifs with hIoo
      · have hnz : ‖(segCurve k a b t) ^ 2 - 1‖ ≠ 0 := by
          have hc := hcrit t hIoo
          have hfac : (segCurve k a b t) ^ 2 - 1 =
              (segCurve k a b t - 1) * (segCurve k a b t + 1) := by
            ring
          rw [hfac, norm_mul]
          exact mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hc.1))
            (norm_ne_zero_iff.mpr (fun h => hc.2 (eq_neg_of_add_eq_zero_left h)))
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rampDeriv_nonneg t)]
        field_simp [hnz]
      · have h0 : rampDeriv t = 0 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact rampDeriv_of_nonpos le_rfl
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact rampDeriv_of_ge_one le_rfl
            · exact absurd ⟨ht0, ht1⟩ hIoo
        rw [h0, norm_zero, mul_zero, zero_mul]
    rw [hint_eq]
    have hftc : ∫ t in (0 : ℝ)..1, rampDeriv t * ‖cubicMap b - cubicMap a‖ =
        ramp 1 * ‖cubicMap b - cubicMap a‖ - ramp 0 * ‖cubicMap b - cubicMap a‖ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hasDerivAt_ramp t).mul_const ‖cubicMap b - cubicMap a‖)
        ((continuous_rampDeriv.mul continuous_const).intervalIntegrable 0 1)
    rw [hftc, ramp_of_ge_one le_rfl, ramp_of_nonpos le_rfl, one_mul, zero_mul, sub_zero,
      norm_sub_rev]

/-- Predicate for a `C¹` piecewise-geodesic curve from `a` to `b` clamped outside `[0, 1]`. -/
private def GoodCurve (a b : ℂ) (L : ℝ) (γ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 γ ∧ (∀ t ≤ 0, γ t = a) ∧ (∀ t ≥ 1, γ t = b) ∧
    IsPiecewiseGeodesic γ ∧ curveLength γ = L

/-- Concatenation of two clamped curves on `[0, 1/2]` and `[1/2, 1]`. -/
private noncomputable def concatCurve (γ₁ γ₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

private lemma goodCurve_concat {a m b : ℂ} {L₁ L₂ : ℝ} {γ₁ γ₂ : ℝ → ℂ}
    (h1 : GoodCurve a m L₁ γ₁) (h2 : GoodCurve m b L₂ γ₂) :
    GoodCurve a b (L₁ + L₂) (concatCurve γ₁ γ₂) := by
  rcases h1 with ⟨hC1, h1_0, h1_1, hgeo1, hlen1⟩
  rcases h2 with ⟨hC2, h2_0, h2_1, hgeo2, hlen2⟩
  have hd1_zero : deriv γ₁ 1 = 0 := by
    have hR : Tendsto (slope γ₁ 1) (𝓝[>] (1 : ℝ)) (𝓝 (deriv γ₁ 1)) :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp (hC1.differentiable one_ne_zero 1).hasDerivAt).2
    have h0 : Tendsto (slope γ₁ 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hev : ∀ᶠ s in 𝓝[>] (1 : ℝ), slope γ₁ 1 s = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [slope, h1_1 s (le_of_lt (Set.mem_Ioi.mp hs)), h1_1 1 le_rfl]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hR h0
  have hd2_zero : deriv γ₂ 0 = 0 := by
    have hL : Tendsto (slope γ₂ 0) (𝓝[<] (0 : ℝ)) (𝓝 (deriv γ₂ 0)) :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp (hC2.differentiable one_ne_zero 0).hasDerivAt).1
    have h0 : Tendsto (slope γ₂ 0) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), slope γ₂ 0 s = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [slope, h2_0 s (le_of_lt (Set.mem_Iio.mp hs)), h2_0 0 le_rfl]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hL h0
  let dFun : ℝ → ℂ := fun t =>
    if t ≤ 1 / 2 then (2 : ℂ) * deriv γ₁ (2 * t) else (2 : ℂ) * deriv γ₂ (2 * t - 1)
  have hderiv_all : ∀ t : ℝ, HasDerivAt (concatCurve γ₁ γ₂) (dFun t) t := by
    intro t
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · have hdt : dFun t = (2 : ℂ) * deriv γ₁ (2 * t) := by dsimp only [dFun]; rw [if_pos ht.le]
      rw [hdt]
      have hev : concatCurve γ₁ γ₂ =ᶠ[𝓝 t] fun s => γ₁ (2 * s) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        dsimp only [concatCurve]; rw [if_pos (le_of_lt (Set.mem_Iio.mp hs))]
      have hmul2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hcomp := (hC1.differentiable one_ne_zero (2 * t)).hasDerivAt.scomp t hmul2
      have hcomp' : HasDerivAt (fun s => γ₁ (2 * s)) ((2 : ℂ) * deriv γ₁ (2 * t)) t := by
        simpa [Function.comp_def, Complex.real_smul] using hcomp
      exact hcomp'.congr_of_eventuallyEq hev
    · have hdt : dFun (1 / 2) = 0 := by
        dsimp only [dFun]
        rw [if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, hd1_zero, mul_zero]
      rw [hdt, hasDerivAt_iff_tendsto_slope_left_right]
      have hval : concatCurve γ₁ γ₂ (1 / 2) = m := by
        dsimp only [concatCurve]
        rw [if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, h1_1 1 le_rfl]
      constructor
      · have h1_at : HasDerivAt γ₁ 0 ((fun s : ℝ => 2 * s) (1 / 2)) := by
          have := (hC1.differentiable one_ne_zero 1).hasDerivAt
          simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num, hd1_zero] using this
        have hmul2 : HasDerivAt (fun s : ℝ => 2 * s) 2 (1 / 2) := by
          simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 : ℝ)
        have hL : HasDerivAt (fun s => γ₁ (2 * s)) 0 (1 / 2) := by
          simpa [Function.comp_def] using h1_at.scomp (1 / 2 : ℝ) hmul2
        have hev : ∀ᶠ s in 𝓝[<] (1 / 2 : ℝ), slope (concatCurve γ₁ γ₂) (1 / 2) s =
            slope (fun s => γ₁ (2 * s)) (1 / 2) s := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hs' : s < 1 / 2 := Set.mem_Iio.mp hs
          simp only [slope, vsub_eq_sub, hval]
          rw [show concatCurve γ₁ γ₂ s = γ₁ (2 * s) by dsimp only [concatCurve]; rw [if_pos hs'.le],
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, h1_1 1 le_rfl]
        exact (hasDerivAt_iff_tendsto_slope_left_right.mp hL).1.congr' (hev.mono fun _ h => h.symm)
      · have h2_at : HasDerivAt γ₂ 0 ((fun s : ℝ => 2 * s - 1) (1 / 2)) := by
          have := (hC2.differentiable one_ne_zero 0).hasDerivAt
          simpa [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, hd2_zero] using this
        have hmul2 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 (1 / 2) := by
          simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 : ℝ)).sub_const (1 : ℝ)
        have hR : HasDerivAt (fun s => γ₂ (2 * s - 1)) 0 (1 / 2) := by
          simpa [Function.comp_def] using h2_at.scomp (1 / 2 : ℝ) hmul2
        have hev : ∀ᶠ s in 𝓝[>] (1 / 2 : ℝ), slope (concatCurve γ₁ γ₂) (1 / 2) s =
            slope (fun s => γ₂ (2 * s - 1)) (1 / 2) s := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hs' : 1 / 2 < s := Set.mem_Ioi.mp hs
          simp only [slope, vsub_eq_sub, hval]
          rw [show concatCurve γ₁ γ₂ s =
            γ₂ (2 * s - 1) by dsimp only [concatCurve]; rw [if_neg (not_le_of_gt hs')],
            show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, h2_0 0 le_rfl]
        exact (hasDerivAt_iff_tendsto_slope_left_right.mp hR).2.congr' (hev.mono fun _ h => h.symm)
    · have hdt : dFun t = (2 : ℂ) * deriv γ₂ (2 * t - 1) := by
        dsimp only [dFun]; rw [if_neg (not_le_of_gt ht)]
      rw [hdt]
      have hev : concatCurve γ₁ γ₂ =ᶠ[𝓝 t] fun s => γ₂ (2 * s - 1) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        dsimp only [concatCurve]; rw [if_neg (not_le_of_gt (Set.mem_Ioi.mp hs))]
      have hmul2 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      have hcomp := (hC2.differentiable one_ne_zero (2 * t - 1)).hasDerivAt.scomp t hmul2
      have hcomp' : HasDerivAt (fun s => γ₂ (2 * s - 1)) ((2 : ℂ) * deriv γ₂ (2 * t - 1)) t := by
        simpa [Function.comp_def, Complex.real_smul] using hcomp
      exact hcomp'.congr_of_eventuallyEq hev
  have hd_eq : deriv (concatCurve γ₁ γ₂) = dFun := funext fun t => (hderiv_all t).deriv
  have hcont_d1 : Continuous (fun t : ℝ => (2 : ℂ) * deriv γ₁ (2 * t)) :=
    continuous_const.mul ((hC1.continuous_deriv le_rfl).comp (continuous_const.mul continuous_id))
  have hcont_d2 : Continuous (fun t : ℝ => (2 : ℂ) * deriv γ₂ (2 * t - 1)) :=
    continuous_const.mul ((hC2.continuous_deriv le_rfl).comp
      ((continuous_const.mul continuous_id).sub continuous_const))
  have hcont_d : Continuous dFun := by
    refine Continuous.if_le hcont_d1 hcont_d2 continuous_id continuous_const fun t ht => ?_
    rw [ht]
    simp [hd1_zero, hd2_zero]
  have hC : ContDiff ℝ 1 (concatCurve γ₁ γ₂) :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hderiv_all t).differentiableAt, hd_eq ▸ hcont_d⟩
  have h0 : ∀ t ≤ 0, concatCurve γ₁ γ₂ t = a := fun t ht => by
    dsimp only [concatCurve]; rw [if_pos (by linarith), h1_0 (2 * t) (by linarith)]
  have h1' : ∀ t ≥ 1, concatCurve γ₁ γ₂ t = b := fun t ht => by
    dsimp only [concatCurve]; rw [if_neg (by linarith), h2_1 (2 * t - 1) (by linarith)]
  -- Piecewise-geodesic partition
  have hgeo : IsPiecewiseGeodesic (concatCurve γ₁ γ₂) := by
    rcases hgeo1 with ⟨m₁, t₁, ht1_mono, ht1_0, ht1_last, hseg1⟩
    rcases hgeo2 with ⟨m₂, t₂, ht2_mono, ht2_0, ht2_last, hseg2⟩
    have hm2_pos : 0 < m₂ := by
      by_contra h0
      have hm2 : m₂ = 0 := Nat.eq_zero_of_not_pos h0
      subst hm2
      have : (0 : ℝ) = 1 := ht2_0.symm.trans ht2_last
      norm_num at this
    let t : Fin (m₁ + m₂ + 1) → ℝ := fun k =>
      if h : k.val ≤ m₁ then t₁ ⟨k.val, Nat.lt_succ_of_le h⟩ / 2
      else (t₂ ⟨k.val - m₁, by omega⟩ + 1) / 2
    have ht_mid : t ⟨m₁, by omega⟩ = 1 / 2 := by
      dsimp [t]; rw [dif_pos le_rfl]
      have : (⟨m₁, Nat.lt_succ_self m₁⟩ : Fin (m₁ + 1)) = Fin.last m₁ := rfl
      rw [this, ht1_last]
    have ht_mono : Monotone t := by
      intro x y hxy
      dsimp [t]
      split_ifs with hx hy hy
      · exact div_le_div_of_nonneg_right (ht1_mono (show (⟨x.val, _⟩ : Fin (m₁ + 1)) ≤ ⟨y.val,
          _⟩ from hxy))
          (by norm_num)
      · have h1le : t₁ ⟨x.val, Nat.lt_succ_of_le hx⟩ ≤ 1 := by
          rw [← ht1_last]; exact ht1_mono (Fin.le_last _)
        have h2ge : 0 ≤ t₂ ⟨y.val - m₁, by omega⟩ := by
          rw [← ht2_0]; exact ht2_mono (Fin.zero_le _)
        linarith
      · omega
      · exact div_le_div_of_nonneg_right
          (add_le_add (ht2_mono (show (⟨x.val - m₁, _⟩ : Fin (m₂ + 1)) ≤ ⟨y.val - m₁, _⟩ by
            exact Nat.sub_le_sub_right hxy m₁)) le_rfl) (by norm_num)
    refine ⟨m₁ + m₂, t, ht_mono, ?_, ?_, fun i => ?_⟩
    · dsimp [t]; rw [ht1_0, zero_div]
    · dsimp [t]
      have hnot : ¬ m₁ + m₂ ≤ m₁ := by omega
      rw [dif_neg hnot]
      have hlast : (⟨m₁ + m₂ - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ := by
        apply Fin.ext; simp [Fin.val_last]
      rw [hlast, ht2_last]; norm_num
    · by_cases hi : i.val < m₁
      · let i₁ : Fin m₁ := ⟨i.val, hi⟩
        rcases hseg1 i₁ with ⟨w₀, w₁, s₁, hs1_mono, hs1_a, hs1_b, hs1_eq⟩
        have hta : t i.castSucc = t₁ i₁.castSucc / 2 := by
          dsimp [t, i₁]; rw [dif_pos (le_of_lt hi)]
        have htb : t i.succ = t₁ i₁.succ / 2 := by
          dsimp [t, i₁]; rw [dif_pos (Nat.succ_le_of_lt hi)]
        have htb_le : t i.succ ≤ 1 / 2 := by
          rw [htb]
          have : t₁ i₁.succ ≤ 1 := by rw [← ht1_last]; exact ht1_mono (Fin.le_last _)
          linarith
        refine ⟨w₀, w₁, fun u => s₁ (2 * u), ?_, ?_, ?_, fun u hu => ?_⟩
        · intro x hx y hy hxy
          exact hs1_mono ⟨by linarith [hx.1, hta], by linarith [hx.2, htb]⟩
            ⟨by linarith [hy.1, hta], by linarith [hy.2, htb]⟩ (by linarith)
        · dsimp only; rw [hta, show 2 * (t₁ i₁.castSucc / 2) = t₁ i₁.castSucc by ring, hs1_a]
        · dsimp only; rw [htb, show 2 * (t₁ i₁.succ / 2) = t₁ i₁.succ by ring, hs1_b]
        · have hu_half : u ≤ 1 / 2 := le_trans hu.2 htb_le
          simp only [concatCurve, if_pos hu_half]
          exact hs1_eq (2 * u) ⟨by linarith [hu.1, hta], by linarith [hu.2, htb]⟩
      · let i₂ : Fin m₂ := ⟨i.val - m₁, by omega⟩
        rcases hseg2 i₂ with ⟨w₀, w₁, s₂, hs2_mono, hs2_a, hs2_b, hs2_eq⟩
        have hta : t i.castSucc = (t₂ i₂.castSucc + 1) / 2 := by
          dsimp [t, i₂]
          by_cases heq : i.val = m₁
          · rw [dif_pos (by omega)]
            have h1e : (⟨i.val, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ := by
              apply Fin.ext; simp [heq]
            have h2e : (⟨i.val - m₁, by omega⟩ : Fin (m₂ + 1)) = 0 := by
              apply Fin.ext; simp [heq]
            rw [h1e, ht1_last, h2e, ht2_0]; norm_num
          · rw [dif_neg (by omega)]
        have htb : t i.succ = (t₂ i₂.succ + 1) / 2 := by
          dsimp [t, i₂]
          rw [dif_neg (by omega)]
          have hfeq : (⟨i.val + 1 - m₁, by omega⟩ : Fin (m₂ + 1)) = ⟨i.val - m₁ + 1, by omega⟩ := by
            apply Fin.ext; simp; omega
          rw [hfeq]
        have hta_ge : 1 / 2 ≤ t i.castSucc := by
          rw [hta]
          have : 0 ≤ t₂ i₂.castSucc := by rw [← ht2_0]; exact ht2_mono (Fin.zero_le _)
          linarith
        refine ⟨w₀, w₁, fun u => s₂ (2 * u - 1), ?_, ?_, ?_, fun u hu => ?_⟩
        · intro x hx y hy hxy
          exact hs2_mono ⟨by linarith [hx.1, hta], by linarith [hx.2, htb]⟩
            ⟨by linarith [hy.1, hta], by linarith [hy.2, htb]⟩ (by linarith)
        · dsimp only
          rw [hta, show 2 * ((t₂ i₂.castSucc + 1) / 2) - 1 = t₂ i₂.castSucc by ring, hs2_a]
        · dsimp only; rw [htb, show 2 * ((t₂ i₂.succ + 1) / 2) - 1 = t₂ i₂.succ by ring, hs2_b]
        · have hcu : concatCurve γ₁ γ₂ u = γ₂ (2 * u - 1) := by
            unfold concatCurve
            split_ifs with hle
            · have hueq : u = 1 / 2 := le_antisymm hle (le_trans hta_ge hu.1)
              rw [hueq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, h1_1 1 le_rfl,
                h2_0 0 le_rfl]
            · rfl
          rw [hcu]
          exact hs2_eq (2 * u - 1) ⟨by linarith [hu.1, hta], by linarith [hu.2, htb]⟩
  -- Curve length additivity
  have hlen : curveLength (concatCurve γ₁ γ₂) = L₁ + L₂ := by
    unfold curveLength
    have hcont_int : Continuous (fun t : ℝ =>
        Real.sqrt (metricWeight (concatCurve γ₁ γ₂ t)) * ‖deriv (concatCurve γ₁ γ₂) t‖) := by
      have hsq : ∀ z, Real.sqrt (metricWeight z) = ‖z ^ 2 - 1‖ := sqrt_metricWeight_eq
      simp only [hsq]
      exact (((hC.continuous.pow 2).sub continuous_const).norm).mul
        (hC.continuous_deriv le_rfl).norm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_int.intervalIntegrable 0 (1 / 2)) (hcont_int.intervalIntegrable (1 / 2) 1)]
    have hpart1 : ∫ t in (0 : ℝ)..(1 / 2),
        Real.sqrt (metricWeight (concatCurve γ₁ γ₂ t)) * ‖deriv (concatCurve γ₁ γ₂) t‖ = L₁ := by
      have hcongr : ∫ t in (0 : ℝ)..(1 / 2),
          Real.sqrt (metricWeight (concatCurve γ₁ γ₂ t)) * ‖deriv (concatCurve γ₁ γ₂) t‖ =
          ∫ t in (0 : ℝ)..(1 / 2),
            (2 : ℝ) * (Real.sqrt (metricWeight (γ₁ (2 * t))) * ‖deriv γ₁ (2 * t)‖) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by norm_num)] at ht
        rw [hd_eq]
        simp only [concatCurve, dFun, if_pos ht.2, norm_mul]
        have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [hn2]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_mul_left
          (fun u => Real.sqrt (metricWeight (γ₁ u)) * ‖deriv γ₁ u‖) (2 : ℝ)]
      norm_num
      exact hlen1
    have hpart2 : ∫ t in (1 / 2 : ℝ)..1,
        Real.sqrt (metricWeight (concatCurve γ₁ γ₂ t)) * ‖deriv (concatCurve γ₁ γ₂) t‖ = L₂ := by
      have hcongr : ∫ t in (1 / 2 : ℝ)..1,
          Real.sqrt (metricWeight (concatCurve γ₁ γ₂ t)) * ‖deriv (concatCurve γ₁ γ₂) t‖ =
          ∫ t in (1 / 2 : ℝ)..1,
            (2 : ℝ) * (Real.sqrt (metricWeight (γ₂ (2 * t - 1))) * ‖deriv γ₂ (2 * t - 1)‖) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by norm_num)] at ht
        rw [hd_eq]
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · simp only [concatCurve, dFun, if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            sub_self, hd1_zero, hd2_zero, mul_zero, norm_zero]
        · simp only [concatCurve, dFun, if_neg (not_le_of_gt hgt), norm_mul]
          have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [hn2]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_mul_sub
          (fun u => Real.sqrt (metricWeight (γ₂ u)) * ‖deriv γ₂ u‖) (2 : ℝ) (1 : ℝ)]
      norm_num
      exact hlen2
    rw [hpart1, hpart2]
  exact ⟨hC, h0, h1', hgeo, hlen⟩

/-- Any two points in the same piece `P k` are joined by a `GoodCurve` of length `‖f a - f b‖`. -/
private lemma exists_goodCurve_same_piece (k : Fin 6) {a b : ℂ} (ha : a ∈ P k) (hb : b ∈ P k) :
    ∃ γ, GoodCurve a b ‖cubicMap a - cubicMap b‖ γ := by
  by_cases hcrit : ∀ t ∈ Set.Ioo (0 : ℝ) 1, segCurve k a b t ≠ 1 ∧ segCurve k a b t ≠ -1
  · exact ⟨segCurve k a b, segCurve_good k ha hb hcrit⟩
  · -- Some `t ∈ (0, 1)` maps to `±1`, so `cubicMap (segCurve k a b t) ∈ {-2/3, 2/3} ⊂ ℝ`.
    -- Hence BOTH `cubicMap a` and `cubicMap b` are real!
    push Not at hcrit
    obtain ⟨t₀, ht₀, hbad⟩ := hcrit
    have hr0 := ramp_pos_of_mem_Ioo ht₀.1 ht₀.2
    have hL_im : (1 - ramp t₀) * (cubicMap a).im + ramp t₀ * (cubicMap b).im = 0 := by
      have h1 := congr_arg Complex.im (cubicMap_segCurve k ha hb t₀)
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at h1
      by_cases h1e : segCurve k a b t₀ = 1
      · rw [h1e, cubicMap_one] at h1; simp at h1; linarith
      · have hm1 := hbad h1e
        rw [hm1, cubicMap_neg_one] at h1; simp at h1; linarith
    have him_ab : (cubicMap a).im = 0 ∧ (cubicMap b).im = 0 := by
      have hma := cubicMap_mem_H k ha
      have hmb := cubicMap_mem_H k hb
      rcases fin6_eq k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [H, Set.mem_ofPred_eq] at hma hmb <;>
        exact ⟨by nlinarith only [hL_im, hr0.1, hr0.2, hma, hmb],
          by nlinarith only [hL_im, hr0.1, hr0.2, hma, hmb]⟩
    -- Helper: real segment `[x, y]` in `H k` avoiding `±2/3` on `(0, 1)` is `GoodCurve`!
    have hreal_H : ∀ r : ℝ, (r : ℂ) ∈ H k := fun r => by
      rcases fin6_eq k with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [H]
    have hreal_clean : ∀ (x y : ℝ),
        (¬ (min x y < -(2 / 3) ∧ -(2 / 3) < max x y)) →
        (¬ (min x y < 2 / 3 ∧ 2 / 3 < max x y)) →
        ∃ γ, GoodCurve (invPiece k (x : ℂ)) (invPiece k (y : ℂ)) |x - y| γ := by
      intro x y hno1 hno2
      by_cases hxy : x = y
      · subst hxy
        refine ⟨fun _ => invPiece k (x : ℂ), contDiff_const, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
        · refine ⟨1, ![0, 1], fun u v huv => by fin_cases u <;> fin_cases v <;>
            simp_all, rfl, rfl, fun i => ?_⟩
          fin_cases i
          refine ⟨cubicMap (invPiece k (x : ℂ)), cubicMap (invPiece k (x : ℂ)), ramp,
            monotone_ramp.monotoneOn _, ramp_of_nonpos le_rfl, ramp_of_ge_one le_rfl, fun t _ => ?_⟩
          push_cast; ring
        · unfold curveLength; simp [deriv_const]
      · have hpx := invPiece_mem k (hreal_H x)
        have hpy := invPiece_mem k (hreal_H y)
        have hfx := cubicMap_invPiece k (hreal_H x)
        have hfy := cubicMap_invPiece k (hreal_H y)
        have hnorm : ‖cubicMap (invPiece k (x : ℂ)) - cubicMap (invPiece k (y : ℂ))‖ = |x - y| := by
          rw [hfx, hfy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [← hnorm]
        refine ⟨segCurve k (invPiece k (x : ℂ)) (invPiece k (y : ℂ)), segCurve_good k hpx hpy ?_⟩
        intro t ht
        have hrt := ramp_pos_of_mem_Ioo ht.1 ht.2
        have hval : cubicMap (segCurve k (invPiece k (x : ℂ)) (invPiece k (y : ℂ)) t) =
            (((1 - ramp t) * x + ramp t * y : ℝ) : ℂ) := by
          rw [cubicMap_segCurve k hpx hpy t, hfx, hfy]; push_cast; ring
        constructor
        · intro heq
          rw [heq, cubicMap_one] at hval
          have hre := congr_arg Complex.re hval
          simp only [Complex.neg_re, Complex.ofReal_re] at hre
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · apply hno1
            rw [min_eq_left hlt.le, max_eq_right hlt.le]
            exact ⟨by nlinarith only [hre, hlt, hrt.1, hrt.2],
              by nlinarith only [hre, hlt, hrt.1, hrt.2]⟩
          · apply hno1
            rw [min_eq_right hgt.le, max_eq_left hgt.le]
            exact ⟨by nlinarith only [hre, hgt, hrt.1, hrt.2],
              by nlinarith only [hre, hgt, hrt.1, hrt.2]⟩
        · intro heq
          rw [heq, cubicMap_neg_one] at hval
          have hre := congr_arg Complex.re hval
          simp only [Complex.ofReal_re] at hre
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · apply hno2
            rw [min_eq_left hlt.le, max_eq_right hlt.le]
            exact ⟨by nlinarith only [hre, hlt, hrt.1, hrt.2],
              by nlinarith only [hre, hlt, hrt.1, hrt.2]⟩
          · apply hno2
            rw [min_eq_right hgt.le, max_eq_left hgt.le]
            exact ⟨by nlinarith only [hre, hgt, hrt.1, hrt.2],
              by nlinarith only [hre, hgt, hrt.1, hrt.2]⟩
    -- General real-segment builder splitting at `-2/3` and/or `2/3`!
    have hreal_any : ∀ (x y : ℝ),
        ∃ γ, GoodCurve (invPiece k (x : ℂ)) (invPiece k (y : ℂ)) |x - y| γ := by
      intro x y
      have hsplit_one : ∀ (u v c : ℝ),
          min u v < c → c < max u v → |u - c| + |c - v| = |u - v| := by
        intro u v c h1 h2
        rcases le_total u v with hle | hle
        · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; ring
      -- Split at `-(2/3)` first, then each half has no `-(2/3)` strictly inside!
      have hno_neg : ∀ (u v : ℝ), ¬ (min u v < -(2 / 3) ∧ -(2 / 3) < max u v) →
          ∃ γ, GoodCurve (invPiece k (u : ℂ)) (invPiece k (v : ℂ)) |u - v| γ := by
        intro u v hno1
        by_cases h2 : min u v < 2 / 3 ∧ 2 / 3 < max u v
        · obtain ⟨γ₁, hγ₁⟩ := hreal_clean u (2 / 3)
            (by
              intro ⟨ha1, hb1⟩
              apply hno1
              exact ⟨lt_of_le_of_lt (le_min (min_le_left _ _) (by linarith [h2.1])) ha1,
                lt_of_lt_of_le hb1 (max_le (le_max_left _ _) (le_of_lt h2.2))⟩)
            (by
              intro ⟨ha2, hb2⟩
              rcases le_total u (2 / 3) with h | h <;>
                [rw [max_eq_right h] at hb2; rw [min_eq_right h] at ha2] <;> linarith)
          obtain ⟨γ₂, hγ₂⟩ := hreal_clean (2 / 3) v
            (by
              intro ⟨ha1, hb1⟩
              apply hno1
              exact ⟨lt_of_le_of_lt (le_min (by linarith [h2.1]) (min_le_right _ _)) ha1,
                lt_of_lt_of_le hb1 (max_le (le_of_lt h2.2) (le_max_right _ _))⟩)
            (by
              intro ⟨ha2, hb2⟩
              rcases le_total (2 / 3) v with h | h <;>
                [rw [min_eq_left h] at ha2; rw [max_eq_left h] at hb2] <;> linarith)
          refine ⟨concatCurve γ₁ γ₂, ?_⟩
          rw [← hsplit_one u v (2 / 3) h2.1 h2.2]
          exact goodCurve_concat hγ₁ hγ₂
        · exact hreal_clean u v hno1 h2
      by_cases h1 : min x y < -(2 / 3) ∧ -(2 / 3) < max x y
      · obtain ⟨γ₁, hγ₁⟩ := hno_neg x (-(2 / 3))
          (by
            intro ⟨ha1, hb1⟩
            rcases le_total x (-(2 / 3)) with h | h <;>
              [rw [max_eq_right h] at hb1; rw [min_eq_right h] at ha1] <;> linarith)
        obtain ⟨γ₂, hγ₂⟩ := hno_neg (-(2 / 3)) y
          (by
            intro ⟨ha1, hb1⟩
            rcases le_total (-(2 / 3)) y with h | h <;>
              [rw [min_eq_left h] at ha1; rw [max_eq_left h] at hb1] <;> linarith)
        refine ⟨concatCurve γ₁ γ₂, ?_⟩
        rw [← hsplit_one x y (-(2 / 3)) h1.1 h1.2]
        exact goodCurve_concat hγ₁ hγ₂
      · exact hno_neg x y h1
    set xa := (cubicMap a).re
    set xb := (cubicMap b).re
    have hfa : cubicMap a = (xa : ℂ) := Complex.ext rfl (by simp [him_ab.1])
    have hfb : cubicMap b = (xb : ℂ) := Complex.ext rfl (by simp [him_ab.2])
    have ha_eq : invPiece k (xa : ℂ) = a := by rw [← hfa, invPiece_cubicMap k ha]
    have hb_eq : invPiece k (xb : ℂ) = b := by rw [← hfb, invPiece_cubicMap k hb]
    have hnorm : ‖cubicMap a - cubicMap b‖ = |xa - xb| := by
      rw [hfa, hfb, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, ← ha_eq, ← hb_eq]
    exact hreal_any xa xb

private lemma exists_goodCurve_via (i j : Fin 6) {a b m : ℂ}
    (ha : a ∈ P i) (hmi : m ∈ P i) (hmj : m ∈ P j) (hb : b ∈ P j) :
    ∃ γ, GoodCurve a b (‖cubicMap a - cubicMap m‖ + ‖cubicMap m - cubicMap b‖) γ := by
  obtain ⟨γ₁, hγ₁⟩ := exists_goodCurve_same_piece i ha hmi
  obtain ⟨γ₂, hγ₂⟩ := exists_goodCurve_same_piece j hmj hb
  exact ⟨concatCurve γ₁ γ₂, goodCurve_concat hγ₁ hγ₂⟩

private lemma exists_real_Icc_eq_minSegIcc {a b : ℝ} (hab : a ≤ b) {w₁ w₂ : ℂ}
    (hopp : (0 ≤ w₁.im ∧ w₂.im ≤ 0) ∨ (w₁.im ≤ 0 ∧ 0 ≤ w₂.im)) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ minSegIcc a b w₁ w₂ = ‖w₁ - (t : ℂ)‖ + ‖(t : ℂ) - w₂‖ := by
  unfold minSegIcc
  by_cases him : w₁.im = w₂.im
  · rw [if_pos him]
    have hi1 : w₁.im = 0 := by rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hi2 : w₂.im = 0 := him.symm.trans hi1
    split_ifs with h1 h2
    · exact ⟨a, le_rfl, hab, by rw [norm_sub_rev (a : ℂ) w₂]⟩
    · exact ⟨b, hab, le_rfl, by rw [norm_sub_rev (b : ℂ) w₂]⟩
    · let t := max a (min b (max w₁.re w₂.re))
      have hle_b : min w₁.re w₂.re ≤ b := not_lt.mp h2
      have hge_a : a ≤ max w₁.re w₂.re := not_lt.mp h1
      have hmid : ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ min w₁.re w₂.re ≤ t ∧ t ≤ max w₁.re w₂.re :=
        ⟨max a (min w₁.re w₂.re), le_max_left _ _, max_le hab hle_b,
          le_max_right _ _, max_le hge_a min_le_max⟩
      obtain ⟨t, hta, htb, htlo, hthi⟩ := hmid
      refine ⟨t, hta, htb, ?_⟩
      have hn1 : ‖w₁ - (t : ℂ)‖ = |w₁.re - t| := by
        rw [show w₁ - (t : ℂ) = ((w₁.re - t : ℝ) : ℂ) by apply Complex.ext <;> simp [hi1],
          Complex.norm_real, Real.norm_eq_abs]
      have hn2 : ‖(t : ℂ) - w₂‖ = |t - w₂.re| := by
        rw [show (t : ℂ) - w₂ = ((t - w₂.re : ℝ) : ℂ) by apply Complex.ext <;> simp [hi2],
          Complex.norm_real, Real.norm_eq_abs]
      have hn12 : ‖w₁ - w₂‖ = |w₁.re - w₂.re| := by
        rw [show w₁ - w₂ = ((w₁.re - w₂.re : ℝ) : ℂ) by apply Complex.ext <;> simp [hi1, hi2],
          Complex.norm_real, Real.norm_eq_abs]
      rw [hn1, hn2, hn12]
      rcases le_total w₁.re w₂.re with hle | hle
      · rw [min_eq_left hle] at htlo; rw [max_eq_right hle] at hthi
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right hle] at htlo; rw [max_eq_left hle] at hthi
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
  · rw [if_neg him]
    split_ifs with h1 h2
    · exact ⟨a, le_rfl, hab, by rw [norm_sub_rev (a : ℂ) w₂]⟩
    · exact ⟨b, hab, le_rfl, by rw [norm_sub_rev (b : ℂ) w₂]⟩
    · have hge : a ≤ realCrossing w₁ w₂ := not_lt.mp h1
      have hle : realCrossing w₁ w₂ ≤ b := not_lt.mp h2
      have hms := exists_real_ge_eq_minSegGe (a := a) hopp
      obtain ⟨t, hta, hteq⟩ := hms
      have hge_eq : minSegGe a w₁ w₂ = ‖w₁ - w₂‖ := by
        unfold minSegGe; rw [if_neg him, if_pos hge]
      -- Directly compute at `t = realCrossing w₁ w₂` using `minSegGe_eq`!
      refine ⟨realCrossing w₁ w₂, hge, hle, ?_⟩
      set tstar := realCrossing w₁ w₂
      let s : ℝ := -w₁.im / (w₂.im - w₁.im)
      have hne : w₂.im - w₁.im ≠ 0 := sub_ne_zero.mpr (Ne.symm him)
      have hs0 : 0 ≤ s := by
        dsimp [s]
        rcases hopp with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
        · exact div_nonneg (by linarith) (by linarith)
      have hs1 : s ≤ 1 := by
        dsimp [s]
        rcases hopp with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [div_le_one_of_neg (lt_of_le_of_ne (by linarith) hne)]; linarith
        · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm hne))]; linarith
      have hpt : (tstar : ℂ) = ((1 - s : ℝ) : ℂ) * w₁ + ((s : ℝ) : ℂ) * w₂ := by
        apply Complex.ext
        · simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
            zero_mul, sub_zero, tstar, realCrossing, s]
          field_simp [hne]; ring
        · simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            zero_mul, add_zero, s]
          field_simp [hne]; ring
      have hA : w₁ - (tstar : ℂ) = ((s : ℝ) : ℂ) * (w₁ - w₂) := by rw [hpt]; push_cast; ring
      have hB : (tstar : ℂ) - w₂ = ((1 - s : ℝ) : ℂ) * (w₁ - w₂) := by rw [hpt]; push_cast; ring
      rw [hA, hB, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hs0, Real.norm_of_nonneg (by linarith)]
      ring

/-- Every pair `(p₁,
  p₂)` is joined by a `C¹` piecewise-geodesic curve attaining `explicitDist p₁ p₂`! -/
private lemma exists_minimizing_piecewise_geodesic (p₁ p₂ : ℂ) :
    ∃ γ : ℝ → ℂ, GoodCurve p₁ p₂ (explicitDist p₁ p₂) γ := by
  have hi : p₁ ∈ P (pieceIdx p₁) := mem_P_pieceIdx p₁
  have hj : p₂ ∈ P (pieceIdx p₂) := mem_P_pieceIdx p₂
  have hreal_H : ∀ (k : Fin 6) (t : ℝ), (t : ℂ) ∈ H k := fun k t => by
    rcases fin6_eq k with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [H]
  have hAC : ∀ (a b : ℂ) (ia ib : Fin 6), (ia = 0 ∨ ia = 1) → (ib = 4 ∨ ib = 5) →
      a ∈ P ia → b ∈ P ib →
      ∃ γ, GoodCurve a b (‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ + 4 / 3 +
        ‖cubicMap b + ((2 / 3 : ℝ) : ℂ)‖) γ := by
    intro a b ia ib hia hib ha hb
    have hm1 : (-1 : ℂ) ∈ P ia := by
      rcases hia with rfl | rfl; exact neg_one_mem_P0; exact neg_one_mem_P1
    have hp1 : (1 : ℂ) ∈ P ib := by rcases hib with rfl | rfl; exact one_mem_P4; exact one_mem_P5
    obtain ⟨γ₁, hγ₁⟩ := exists_goodCurve_same_piece ia ha hm1
    obtain ⟨γ₂, hγ₂⟩ := exists_goodCurve_same_piece 2 neg_one_mem_P2 one_mem_P2
    obtain ⟨γ₃, hγ₃⟩ := exists_goodCurve_same_piece ib hp1 hb
    have h12 := goodCurve_concat (goodCurve_concat hγ₁ hγ₂) hγ₃
    refine ⟨concatCurve (concatCurve γ₁ γ₂) γ₃, ?_⟩
    have hL1 : ‖cubicMap a - cubicMap (-1)‖ = ‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ := by
      rw [cubicMap_neg_one]
    have hL2 : ‖cubicMap (-1) - cubicMap 1‖ = 4 / 3 := by
      rw [cubicMap_neg_one, cubicMap_one, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real]
      norm_num
    have hL3 : ‖cubicMap 1 - cubicMap b‖ = ‖cubicMap b + ((2 / 3 : ℝ) : ℂ)‖ := by
      rw [cubicMap_one, norm_sub_rev, sub_neg_eq_add]
    rwa [hL1, hL2, hL3] at h12
  have hCA : ∀ (a b : ℂ) (ia ib : Fin 6), (ia = 4 ∨ ia = 5) → (ib = 0 ∨ ib = 1) →
      a ∈ P ia → b ∈ P ib →
      ∃ γ, GoodCurve a b (‖cubicMap a + ((2 / 3 : ℝ) : ℂ)‖ + 4 / 3 +
        ‖cubicMap b - ((2 / 3 : ℝ) : ℂ)‖) γ := by
    intro a b ia ib hia hib ha hb
    have hp1 : (1 : ℂ) ∈ P ia := by rcases hia with rfl | rfl; exact one_mem_P4; exact one_mem_P5
    have hm1 : (-1 : ℂ) ∈ P ib := by
      rcases hib with rfl | rfl; exact neg_one_mem_P0; exact neg_one_mem_P1
    obtain ⟨γ₁, hγ₁⟩ := exists_goodCurve_same_piece ia ha hp1
    obtain ⟨γ₂, hγ₂⟩ := exists_goodCurve_same_piece 2 one_mem_P2 neg_one_mem_P2
    obtain ⟨γ₃, hγ₃⟩ := exists_goodCurve_same_piece ib hm1 hb
    have h12 := goodCurve_concat (goodCurve_concat hγ₁ hγ₂) hγ₃
    refine ⟨concatCurve (concatCurve γ₁ γ₂) γ₃, ?_⟩
    have hL1 : ‖cubicMap a - cubicMap 1‖ = ‖cubicMap a + ((2 / 3 : ℝ) : ℂ)‖ := by
      rw [cubicMap_one, sub_neg_eq_add]
    have hL2 : ‖cubicMap 1 - cubicMap (-1)‖ = 4 / 3 := by
      rw [cubicMap_one, cubicMap_neg_one, norm_sub_rev, sub_neg_eq_add, ← Complex.ofReal_add,
        Complex.norm_real]
      norm_num
    have hL3 : ‖cubicMap (-1) - cubicMap b‖ = ‖cubicMap b - ((2 / 3 : ℝ) : ℂ)‖ := by
      rw [cubicMap_neg_one, norm_sub_rev]
    rwa [hL1, hL2, hL3] at h12
  have hvia_neg1 : ∀ (a b : ℂ) (ia ib : Fin 6), (-1 : ℂ) ∈ P ia → (-1 : ℂ) ∈ P ib →
      a ∈ P ia → b ∈ P ib →
      ∃ γ, GoodCurve a b (‖cubicMap a - ((2 / 3 : ℝ) : ℂ)‖ + ‖cubicMap b - ((2 / 3 : ℝ) : ℂ)‖) γ :=
        by
    intro a b ia ib h1 h2 ha hb
    obtain ⟨γ, hγ⟩ := exists_goodCurve_via ia ib ha h1 h2 hb
    refine ⟨γ, ?_⟩
    rwa [cubicMap_neg_one, norm_sub_rev ((2 / 3 : ℝ) : ℂ) (cubicMap b)] at hγ
  have hvia_one : ∀ (a b : ℂ) (ia ib : Fin 6), (1 : ℂ) ∈ P ia → (1 : ℂ) ∈ P ib →
      a ∈ P ia → b ∈ P ib →
      ∃ γ, GoodCurve a b (‖cubicMap a + ((2 / 3 : ℝ) : ℂ)‖ + ‖cubicMap b + ((2 / 3 : ℝ) : ℂ)‖) γ :=
        by
    intro a b ia ib h1 h2 ha hb
    obtain ⟨γ, hγ⟩ := exists_goodCurve_via ia ib ha h1 h2 hb
    refine ⟨γ, ?_⟩
    rwa [cubicMap_one, sub_neg_eq_add, norm_sub_rev (-((2 / 3 : ℝ) : ℂ)) (cubicMap b),
      sub_neg_eq_add] at hγ
  unfold explicitDist
  generalize pieceIdx p₁ = i at hi ⊢
  generalize pieceIdx p₂ = j at hj ⊢
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [distPiece, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_true, or_false, ↓reduceIte]
  · exact exists_goodCurve_same_piece 0 hi hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_le_eq_minSegLe (Or.inl ⟨cubicMap_mem_H 0 hi, cubicMap_mem_H 1 hj⟩)
    rw [heq]; set m := invPiece 0 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 0 (hreal_H 0 t)
    have hmj :=
      (P_real_boundary_mem 0 m (invPiece_mem 0 (hreal_H 0 t)) (by simp [hfm])).1 (Or.inl rfl)
        (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 0 1 hi hmj.1 hmj.2 hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_ge_eq_minSegGe (Or.inl ⟨cubicMap_mem_H 0 hi, cubicMap_mem_H 2 hj⟩)
    rw [heq]; set m := invPiece 0 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 0 (hreal_H 0 t)
    have hmj :=
      (P_real_boundary_mem 0 m (invPiece_mem 0 (hreal_H 0 t)) (by simp [hfm])).2.1 (Or.inl rfl)
        (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 0 2 hi hmj.1 hmj.2 hj
  · exact hvia_neg1 p₁ p₂ 0 3 neg_one_mem_P0 neg_one_mem_P3 hi hj
  · exact hAC p₁ p₂ 0 4 (Or.inl rfl) (Or.inl rfl) hi hj
  · exact hAC p₁ p₂ 0 5 (Or.inl rfl) (Or.inr rfl) hi hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_le_eq_minSegLe (Or.inr ⟨cubicMap_mem_H 1 hi, cubicMap_mem_H 0 hj⟩)
    rw [heq]; set m := invPiece 1 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 1 (hreal_H 1 t)
    have hmj :=
      (P_real_boundary_mem 1 m (invPiece_mem 1 (hreal_H 1 t)) (by simp [hfm])).1 (Or.inr rfl)
        (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 1 0 hi hmj.2 hmj.1 hj
  · exact exists_goodCurve_same_piece 1 hi hj
  · exact hvia_neg1 p₁ p₂ 1 2 neg_one_mem_P1 neg_one_mem_P2 hi hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_ge_eq_minSegGe (Or.inr ⟨cubicMap_mem_H 1 hi, cubicMap_mem_H 3 hj⟩)
    rw [heq]; set m := invPiece 1 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 1 (hreal_H 1 t)
    have hmj :=
      (P_real_boundary_mem 1 m (invPiece_mem 1 (hreal_H 1 t)) (by simp [hfm])).2.2.1 (Or.inl rfl)
        (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 1 3 hi hmj.1 hmj.2 hj
  · exact hAC p₁ p₂ 1 4 (Or.inr rfl) (Or.inl rfl) hi hj
  · exact hAC p₁ p₂ 1 5 (Or.inr rfl) (Or.inr rfl) hi hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_ge_eq_minSegGe (Or.inr ⟨cubicMap_mem_H 2 hi, cubicMap_mem_H 0 hj⟩)
    rw [heq]; set m := invPiece 2 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 2 (hreal_H 2 t)
    have hmj :=
      (P_real_boundary_mem 2 m (invPiece_mem 2 (hreal_H 2 t)) (by simp [hfm])).2.1 (Or.inr rfl)
        (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 2 0 hi hmj.2 hmj.1 hj
  · exact hvia_neg1 p₁ p₂ 2 1 neg_one_mem_P2 neg_one_mem_P1 hi hj
  · exact exists_goodCurve_same_piece 2 hi hj
  · obtain ⟨t, hlo, hhi, heq⟩ :=
      exists_real_Icc_eq_minSegIcc (a := -(2 / 3)) (b :=
        2 / 3) (by norm_num) (Or.inr ⟨cubicMap_mem_H 2 hi, cubicMap_mem_H 3 hj⟩)
    rw [heq]; set m := invPiece 2 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 2 (hreal_H 2 t)
    have hmj :=
      (P_real_boundary_mem 2 m (invPiece_mem 2 (hreal_H 2 t)) (by simp [hfm])).2.2.2.1 (Or.inl rfl)
        (by simp [hfm, hlo]) (by simp [hfm, hhi])
    simpa [hfm] using exists_goodCurve_via 2 3 hi hmj.1 hmj.2 hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_le_eq_minSegLe (Or.inr ⟨cubicMap_mem_H 2 hi, cubicMap_mem_H 4 hj⟩)
    rw [heq]; set m := invPiece 2 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 2 (hreal_H 2 t)
    have hmj :=
      (P_real_boundary_mem 2 m (invPiece_mem 2 (hreal_H 2 t)) (by simp [hfm])).2.2.2.2.1
        (Or.inl rfl) (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 2 4 hi hmj.1 hmj.2 hj
  · exact hvia_one p₁ p₂ 2 5 one_mem_P2 one_mem_P5 hi hj
  · exact hvia_neg1 p₁ p₂ 3 0 neg_one_mem_P3 neg_one_mem_P0 hi hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_ge_eq_minSegGe (Or.inl ⟨cubicMap_mem_H 3 hi, cubicMap_mem_H 1 hj⟩)
    rw [heq]; set m := invPiece 3 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 3 (hreal_H 3 t)
    have hmj :=
      (P_real_boundary_mem 3 m (invPiece_mem 3 (hreal_H 3 t)) (by simp [hfm])).2.2.1 (Or.inr rfl)
        (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 3 1 hi hmj.2 hmj.1 hj
  · obtain ⟨t, hlo, hhi, heq⟩ :=
      exists_real_Icc_eq_minSegIcc (a := -(2 / 3)) (b :=
        2 / 3) (by norm_num) (Or.inl ⟨cubicMap_mem_H 3 hi, cubicMap_mem_H 2 hj⟩)
    rw [heq]; set m := invPiece 3 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 3 (hreal_H 3 t)
    have hmj :=
      (P_real_boundary_mem 3 m (invPiece_mem 3 (hreal_H 3 t)) (by simp [hfm])).2.2.2.1 (Or.inr rfl)
        (by simp [hfm, hlo]) (by simp [hfm, hhi])
    simpa [hfm] using exists_goodCurve_via 3 2 hi hmj.2 hmj.1 hj
  · exact exists_goodCurve_same_piece 3 hi hj
  · exact hvia_one p₁ p₂ 3 4 one_mem_P3 one_mem_P4 hi hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_le_eq_minSegLe (Or.inl ⟨cubicMap_mem_H 3 hi, cubicMap_mem_H 5 hj⟩)
    rw [heq]; set m := invPiece 3 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 3 (hreal_H 3 t)
    have hmj :=
      (P_real_boundary_mem 3 m (invPiece_mem 3 (hreal_H 3 t)) (by simp [hfm])).2.2.2.2.2.1
        (Or.inl rfl) (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 3 5 hi hmj.1 hmj.2 hj
  · exact hCA p₁ p₂ 4 0 (Or.inl rfl) (Or.inl rfl) hi hj
  · exact hCA p₁ p₂ 4 1 (Or.inl rfl) (Or.inr rfl) hi hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_le_eq_minSegLe (Or.inl ⟨cubicMap_mem_H 4 hi, cubicMap_mem_H 2 hj⟩)
    rw [heq]; set m := invPiece 4 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 4 (hreal_H 4 t)
    have hmj :=
      (P_real_boundary_mem 4 m (invPiece_mem 4 (hreal_H 4 t)) (by simp [hfm])).2.2.2.2.1
        (Or.inr rfl) (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 4 2 hi hmj.2 hmj.1 hj
  · exact hvia_one p₁ p₂ 4 3 one_mem_P4 one_mem_P3 hi hj
  · exact exists_goodCurve_same_piece 4 hi hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_ge_eq_minSegGe (Or.inl ⟨cubicMap_mem_H 4 hi, cubicMap_mem_H 5 hj⟩)
    rw [heq]; set m := invPiece 4 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 4 (hreal_H 4 t)
    have hmj :=
      (P_real_boundary_mem 4 m (invPiece_mem 4 (hreal_H 4 t)) (by simp [hfm])).2.2.2.2.2.2
        (Or.inl rfl) (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 4 5 hi hmj.1 hmj.2 hj
  · exact hCA p₁ p₂ 5 0 (Or.inr rfl) (Or.inl rfl) hi hj
  · exact hCA p₁ p₂ 5 1 (Or.inr rfl) (Or.inr rfl) hi hj
  · exact hvia_one p₁ p₂ 5 2 one_mem_P5 one_mem_P2 hi hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_le_eq_minSegLe (Or.inr ⟨cubicMap_mem_H 5 hi, cubicMap_mem_H 3 hj⟩)
    rw [heq]; set m := invPiece 5 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 5 (hreal_H 5 t)
    have hmj :=
      (P_real_boundary_mem 5 m (invPiece_mem 5 (hreal_H 5 t)) (by simp [hfm])).2.2.2.2.2.1
        (Or.inr rfl) (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 5 3 hi hmj.2 hmj.1 hj
  · obtain ⟨t, ht, heq⟩ :=
      exists_real_ge_eq_minSegGe (Or.inr ⟨cubicMap_mem_H 5 hi, cubicMap_mem_H 4 hj⟩)
    rw [heq]; set m := invPiece 5 (t : ℂ); have hfm : cubicMap m = (t : ℂ) :=
      cubicMap_invPiece 5 (hreal_H 5 t)
    have hmj :=
      (P_real_boundary_mem 5 m (invPiece_mem 5 (hreal_H 5 t)) (by simp [hfm])).2.2.2.2.2.2
        (Or.inr rfl) (by simp [hfm, ht])
    simpa [hfm] using exists_goodCurve_via 5 4 hi hmj.2 hmj.1 hj
  · exact exists_goodCurve_same_piece 5 hi hj

private lemma intrinsicDist_eq_explicitDist (p₁ p₂ : ℂ) :
    intrinsicDist p₁ p₂ = explicitDist p₁ p₂ := by
  unfold intrinsicDist
  obtain ⟨γ₀, hC₀, h0₀, h1₀, _, hlen₀⟩ := exists_minimizing_piecewise_geodesic p₁ p₂
  have hmem : explicitDist p₁ p₂ ∈
      {L : ℝ | ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧ γ 0 = p₁ ∧ γ 1 = p₂ ∧ curveLength γ = L} :=
    ⟨γ₀, hC₀, h0₀ 0 le_rfl, h1₀ 1 le_rfl, hlen₀⟩
  have hlb : ∀ L ∈ {L : ℝ | ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧ γ 0 = p₁ ∧ γ 1 = p₂ ∧ curveLength γ = L},
      explicitDist p₁ p₂ ≤ L := by
    rintro L ⟨γ, hC, h0, h1, rfl⟩
    rw [← h0, ← h1]
    exact explicitDist_le_curveLength hC
  exact le_antisymm (csInf_le ⟨explicitDist p₁ p₂, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

theorem main_proof :
    (∀ z : ℂ, metricWeight z = ‖z ^ 2 - 1‖ ^ 2 ∧
      (metricWeight z = 0 ↔ z = 1 ∨ z = -1) ∧ 0 ≤ metricWeight z) ∧
    (∀ p₁ p₂ : ℂ, intrinsicDist p₁ p₂ = explicitDist p₁ p₂) ∧
    ((∀ p₁ p₂ : ℂ, intrinsicDist p₁ p₂ = 0 ↔ p₁ = p₂) ∧
      (∀ p₁ p₂ : ℂ, intrinsicDist p₁ p₂ = intrinsicDist p₂ p₁) ∧
      (∀ p₁ p₂ p₃ : ℂ, intrinsicDist p₁ p₃ ≤ intrinsicDist p₁ p₂ + intrinsicDist p₂ p₃)) ∧
    (∀ p₁ p₂ : ℂ, ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧ γ 0 = p₁ ∧ γ 1 = p₂ ∧
      IsPiecewiseGeodesic γ ∧ curveLength γ = intrinsicDist p₁ p₂) := by
  refine ⟨fun z => ⟨metricWeight_eq z, metricWeight_eq_zero z, metricWeight_nonneg z⟩,
    intrinsicDist_eq_explicitDist, ?_, ?_⟩
  · refine ⟨fun p₁ p₂ => by rw [intrinsicDist_eq_explicitDist]; exact explicitDist_eq_zero p₁ p₂,
      fun p₁ p₂ => by
        rw [intrinsicDist_eq_explicitDist, intrinsicDist_eq_explicitDist]
        exact explicitDist_symm p₁ p₂,
      fun p₁ p₂ p₃ => by
        rw [intrinsicDist_eq_explicitDist, intrinsicDist_eq_explicitDist,
          intrinsicDist_eq_explicitDist]
        exact explicitDist_triangle p₁ p₂ p₃⟩
  · intro p₁ p₂
    obtain ⟨γ, hC, h0, h1, hgeo, hlen⟩ := exists_minimizing_piecewise_geodesic p₁ p₂
    exact ⟨γ, hC, h0 0 le_rfl, h1 1 le_rfl, hgeo,
      hlen.trans (intrinsicDist_eq_explicitDist p₁ p₂).symm⟩

end OMA_mo_488780

theorem OMA.solution : type_of% @OMA.S_mo_488780.main :=
  OMA_mo_488780.main_proof
