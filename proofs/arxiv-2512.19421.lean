import OMAStatements.S_arxiv_2512_19421
import Mathlib

namespace OMA.P_arxiv_2512_19421

/-- Tangent-line inequality for the convex power function (`1 ≤ q`). -/
theorem tangent_ge {q x y : ℝ} (hq : 1 ≤ q) (hx : 0 < x) (hy : 0 < y) :
    x ^ q + q * x ^ (q - 1) * (y - x) ≤ y ^ q := by
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have hs : (-1 : ℝ) ≤ y / x - 1 := by
    have : 0 ≤ y / x := (div_pos hy hx).le
    linarith
  have hB := one_add_mul_self_le_rpow_one_add hs hq
  have h1 : (1 : ℝ) + (y / x - 1) = y / x := by ring
  rw [h1, Real.div_rpow hy.le hx.le] at hB
  rw [le_div_iff₀ hxq] at hB
  rw [Real.rpow_sub_one hx.ne']
  have h2 : x ^ q + q * (x ^ q / x) * (y - x) = (1 + q * (y / x - 1)) * x ^ q := by
    field_simp
  rw [h2]
  exact hB

/-- Tangent-line inequality for the concave power function (`0 ≤ q ≤ 1`). -/
theorem tangent_le {q x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    y ^ q ≤ x ^ q + q * x ^ (q - 1) * (y - x) := by
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have hs : (-1 : ℝ) ≤ y / x - 1 := by
    have : 0 ≤ y / x := (div_pos hy hx).le
    linarith
  have hB := rpow_one_add_le_one_add_mul_self hs hq0 hq1
  have h1 : (1 : ℝ) + (y / x - 1) = y / x := by ring
  rw [h1, Real.div_rpow hy.le hx.le] at hB
  rw [div_le_iff₀ hxq] at hB
  rw [Real.rpow_sub_one hx.ne']
  have h2 : x ^ q + q * (x ^ q / x) * (y - x) = (1 + q * (y / x - 1)) * x ^ q := by
    field_simp
  rw [h2]
  exact hB

theorem coef1 {q c₁ c₂ b : ℝ} (hq : 1 ≤ q) (hc : 0 < c₁) (h12 : c₁ ≤ c₂) (hb : c₁ ≤ b) :
    c₁ ^ q / c₂ ≤ b ^ (q - 1) := by
  have h1 : c₁ ^ q / c₂ ≤ c₁ ^ q / c₁ :=
    div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hc q).le hc h12
  have h2 : c₁ ^ (q - 1) = c₁ ^ q / c₁ := Real.rpow_sub_one hc.ne' q
  have h3 : c₁ ^ (q - 1) ≤ b ^ (q - 1) := Real.rpow_le_rpow hc.le hb (by linarith)
  linarith

theorem coef2 {q c₁ c₂ a : ℝ} (hq : 1 ≤ q) (hc : 0 < c₁) (h12 : c₁ ≤ c₂) (ha0 : 0 < a)
    (ha : a ≤ c₂) : a ^ (q - 1) ≤ c₂ ^ q / c₁ := by
  have hc2 : 0 < c₂ := lt_of_lt_of_le hc h12
  have h1 : c₂ ^ q / c₂ ≤ c₂ ^ q / c₁ :=
    div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hc2 q).le hc h12
  have h2 : c₂ ^ (q - 1) = c₂ ^ q / c₂ := Real.rpow_sub_one hc2.ne' q
  have h3 : a ^ (q - 1) ≤ c₂ ^ (q - 1) := Real.rpow_le_rpow ha0.le ha (by linarith)
  linarith

theorem rpow_sub_one_eq {q c : ℝ} (hc : 0 < c) : c ^ (q - 1) = c / c ^ (2 - q) := by
  have h : q - 1 = 1 - (2 - q) := by ring
  rw [h, Real.rpow_sub hc, Real.rpow_one]

theorem coef3 {q c₁ c₂ a : ℝ} (hq : q ≤ 1) (hc : 0 < c₁) (h12 : c₁ ≤ c₂) (ha0 : 0 < a)
    (ha : a ≤ c₂) : c₁ / c₂ ^ (2 - q) ≤ a ^ (q - 1) := by
  have hc2 : 0 < c₂ := lt_of_lt_of_le hc h12
  have h1 : c₁ / c₂ ^ (2 - q) ≤ c₂ / c₂ ^ (2 - q) :=
    div_le_div_of_nonneg_right h12 (Real.rpow_pos_of_pos hc2 (2 - q)).le
  have h2 : c₂ ^ (q - 1) = c₂ / c₂ ^ (2 - q) := rpow_sub_one_eq hc2
  have h3 : c₂ ^ (q - 1) ≤ a ^ (q - 1) := Real.rpow_le_rpow_of_nonpos ha0 ha (by linarith)
  linarith

theorem coef4 {q c₁ c₂ b : ℝ} (hq : q ≤ 1) (hc : 0 < c₁) (h12 : c₁ ≤ c₂) (hb : c₁ ≤ b) :
    b ^ (q - 1) ≤ c₂ / c₁ ^ (2 - q) := by
  have h1 : c₁ / c₁ ^ (2 - q) ≤ c₂ / c₁ ^ (2 - q) :=
    div_le_div_of_nonneg_right h12 (Real.rpow_pos_of_pos hc (2 - q)).le
  have h2 : c₁ ^ (q - 1) = c₁ / c₁ ^ (2 - q) := rpow_sub_one_eq hc
  have h3 : b ^ (q - 1) ≤ c₁ ^ (q - 1) := Real.rpow_le_rpow_of_nonpos hc hb (by linarith)
  linarith

end OMA.P_arxiv_2512_19421

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := by
  intro c₁ c₂ α β q hc hb hba ha
  have hβ : 0 < β := lt_of_lt_of_le hc hb
  have hα : 0 < α := lt_of_lt_of_le hβ hba
  have h12 : c₁ ≤ c₂ := le_trans hb (le_trans hba ha)
  have hd : 0 ≤ α - β := sub_nonneg.mpr hba
  refine ⟨fun hq => ⟨?_, ?_⟩, fun hq0 hq1 => ⟨?_, ?_⟩⟩
  · have hq0 : 0 ≤ q := by linarith
    have hT := OMA.P_arxiv_2512_19421.tangent_ge hq hβ hα
    have hC := OMA.P_arxiv_2512_19421.coef1 hq hc h12 hb
    have hM : q * (c₁ ^ q / c₂) * (α - β) ≤ q * β ^ (q - 1) * (α - β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hq0) hd
    linarith
  · have hq0 : 0 ≤ q := by linarith
    have hT := OMA.P_arxiv_2512_19421.tangent_ge hq hα hβ
    have hC := OMA.P_arxiv_2512_19421.coef2 hq hc h12 hα ha
    have hM : q * α ^ (q - 1) * (α - β) ≤ q * (c₂ ^ q / c₁) * (α - β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hq0) hd
    have hE : q * α ^ (q - 1) * (β - α) = -(q * α ^ (q - 1) * (α - β)) := by ring
    linarith
  · have hT := OMA.P_arxiv_2512_19421.tangent_le hq0.le hq1.le hα hβ
    have hC := OMA.P_arxiv_2512_19421.coef3 hq1.le hc h12 hα ha
    have hM : q * (c₁ / c₂ ^ (2 - q)) * (α - β) ≤ q * α ^ (q - 1) * (α - β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hq0.le) hd
    have hE : q * α ^ (q - 1) * (β - α) = -(q * α ^ (q - 1) * (α - β)) := by ring
    linarith
  · have hT := OMA.P_arxiv_2512_19421.tangent_le hq0.le hq1.le hβ hα
    have hC := OMA.P_arxiv_2512_19421.coef4 hq1.le hc h12 hb
    have hM : q * β ^ (q - 1) * (α - β) ≤ q * (c₂ / c₁ ^ (2 - q)) * (α - β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hq0.le) hd
    linarith
