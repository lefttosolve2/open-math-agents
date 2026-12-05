import OMAStatements.S_arxiv_2311_17052
import Mathlib

namespace OMA.S_arxiv_2311_17052

/-- The Laplace transform of the exponential density at a negative argument. -/
theorem L_neg_eq (ζ : ℝ) (h : ζ < 1) : L (-ζ) = 1 / (1 - ζ) := by
  unfold L
  have h1 : ∀ x : ℝ, Real.exp (-(-ζ) * x) * Real.exp (-x) = Real.exp ((ζ - 1) * x) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h1]
  rw [integral_exp_mul_Ioi (by linarith) 0]
  have h2 : ζ - 1 ≠ 0 := by linarith
  have h3 : 1 - ζ ≠ 0 := by linarith
  rw [mul_zero, Real.exp_zero, div_eq_div_iff h2 h3]
  ring

theorem v_eq (lam ζ : ℝ) (h0 : 0 < ζ) (h1 : ζ < 1) :
    v lam ζ = lam / (1 - ζ) + 1 / ζ := by
  unfold v
  rw [L_neg_eq ζ h1]
  have h2 : 1 - ζ ≠ 0 := by linarith
  have h3 : ζ ≠ 0 := by linarith
  field_simp
  ring

theorem v_sub (s ζ : ℝ) (h0 : 0 < ζ) (h1 : ζ < 1) :
    v (s ^ 2) ζ - (1 + s) ^ 2 = ((1 + s) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) := by
  rw [v_eq _ _ h0 h1]
  have h2 : 1 - ζ ≠ 0 := by linarith
  have h3 : ζ ≠ 0 := by linarith
  field_simp
  ring

/-- The speed function is injective on the interval left of its minimiser. -/
theorem inj_aux (s a b : ℝ) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (ha1 : (1 + s) * a ≤ 1) (hb1 : (1 + s) * b ≤ 1)
    (h : s ^ 2 / (1 - a) + 1 / a = s ^ 2 / (1 - b) + 1 / b) : a = b := by
  have hsa : 0 < s * a := mul_pos hs ha
  have hsb : 0 < s * b := mul_pos hs hb
  have ha2 : 0 < 1 - a := by linarith
  have hb2 : 0 < 1 - b := by linarith
  have h' : (s ^ 2 * a + (1 - a) * 1) * ((1 - b) * b)
      = (s ^ 2 * b + (1 - b) * 1) * ((1 - a) * a) := by
    rw [div_add_div _ _ ha2.ne' ha.ne', div_add_div _ _ hb2.ne' hb.ne',
      div_eq_div_iff (mul_pos ha2 ha).ne' (mul_pos hb2 hb).ne'] at h
    exact h
  have h1 : (a - b) * (s ^ 2 * a * b - (1 - a) * (1 - b)) = 0 := by
    linear_combination h'
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · have hp : 0 ≤ 1 - a - s * a := by linarith
    have hq : 0 ≤ 1 - b - s * b := by linarith
    have t1 : 0 ≤ s * a * (1 - b - s * b) := mul_nonneg hsa.le hq
    have t2 : 0 ≤ s * b * (1 - a - s * a) := mul_nonneg hsb.le hp
    have t3 : 0 ≤ (1 - a - s * a) * (1 - b - s * b) := mul_nonneg hp hq
    have t4 : s * a * (1 - b - s * b) + s * b * (1 - a - s * a)
        + (1 - a - s * a) * (1 - b - s * b) = 0 := by
      linear_combination (-1 : ℝ) * h2
    have e1 : s * a * (1 - b - s * b) = 0 := by linarith
    have e2 : s * b * (1 - a - s * a) = 0 := by linarith
    have q0 : 1 - b - s * b = 0 := by
      rcases mul_eq_zero.mp e1 with h3 | h3
      · exact absurd h3 hsa.ne'
      · exact h3
    have p0 : 1 - a - s * a = 0 := by
      rcases mul_eq_zero.mp e2 with h3 | h3
      · exact absurd h3 hsb.ne'
      · exact h3
    have h5 : (1 + s) * a = (1 + s) * b := by linarith
    exact mul_left_cancel₀ (by positivity : (1 + s) ≠ 0) h5

theorem quad_root (b w r : ℝ) (hw : w ≠ 0) (hr : r ^ 2 = b ^ 2 - 4 * w) :
    w * ((b - r) / (2 * w)) ^ 2 - b * ((b - r) / (2 * w)) + 1 = 0 := by
  have h1 : w * ((b - r) / (2 * w)) ^ 2 - b * ((b - r) / (2 * w)) + 1
      = (r ^ 2 - b ^ 2 + 4 * w) / (4 * w) := by
    field_simp
    ring
  have h2 : b ^ 2 - 4 * w - b ^ 2 + 4 * w = 0 := by ring
  rw [h1, hr, h2, zero_div]

theorem v_of_quad (s w z : ℝ) (h0 : 0 < z) (h1 : z < 1)
    (hq : w * z ^ 2 - (1 + w - s ^ 2) * z + 1 = 0) : s ^ 2 / (1 - z) + 1 / z = w := by
  have h2 : 1 - z ≠ 0 := by linarith
  have h3 : z ≠ 0 := h0.ne'
  rw [div_add_div _ _ h2 h3, div_eq_iff (mul_ne_zero h2 h3)]
  linear_combination hq

end OMA.S_arxiv_2311_17052

open OMA.S_arxiv_2311_17052

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hlam
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = lam :=
    ⟨Real.sqrt lam, Real.sqrt_pos.mpr hlam, Real.sq_sqrt hlam.le⟩
  have hsq : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs.le
  rw [hsq]
  have hne : (1 + s) ≠ 0 := by positivity
  have hz0 : (0 : ℝ) < 1 / (1 + s) := by positivity
  have hz1 : 1 / (1 + s) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hvz : v (s ^ 2) (1 / (1 + s)) = (1 + s) ^ 2 := by
    have e := v_sub s (1 / (1 + s)) hz0 hz1
    have e2 : (1 + s) * (1 / (1 + s)) - 1 = 0 := by
      rw [mul_one_div_cancel hne, sub_self]
    rw [e2] at e
    have e3 : (0 : ℝ) ^ 2 / (1 / (1 + s) * (1 - 1 / (1 + s))) = 0 := by
      rw [zero_pow (by norm_num), zero_div]
    rw [e3] at e
    linarith
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro ζ hζ
    exact v_eq _ _ hζ.1 hζ.2
  · exact ⟨1 / (1 + s), ⟨hz0, hz1⟩, hvz⟩
  · intro y hy
    obtain ⟨ζ, hζ, rfl⟩ := hy
    have e := v_sub s ζ hζ.1 hζ.2
    have h1 : 0 ≤ ((1 + s) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) :=
      div_nonneg (sq_nonneg _) (mul_nonneg hζ.1.le (by linarith [hζ.2]))
    linarith
  · intro ζ hζ
    have e := v_sub s ζ hζ.1 hζ.2
    constructor
    · intro h
      have h0 : ((1 + s) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) = 0 := by
        rw [← e, h, sub_self]
      have hd : ζ * (1 - ζ) ≠ 0 := (mul_pos hζ.1 (by linarith [hζ.2])).ne'
      have h1 : ((1 + s) * ζ - 1) ^ 2 = 0 := by
        rcases div_eq_zero_iff.mp h0 with h | h
        · exact h
        · exact absurd h hd
      have h2 : (1 + s) * ζ - 1 = 0 := (pow_eq_zero_iff (two_ne_zero)).mp h1
      rw [eq_div_iff hne]
      linarith
    · intro h
      rw [h]
      exact hvz
  · intro w hw
    have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
    have hD : (1 + w - s ^ 2) ^ 2 - 4 * w = (w - (1 + s) ^ 2) * (w - (1 - s) ^ 2) := by ring
    have hD0 : 0 ≤ (1 + w - s ^ 2) ^ 2 - 4 * w := by
      rw [hD]
      apply mul_nonneg (by linarith)
      nlinarith
    obtain ⟨r, hr0, hr2, hzdef⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = (1 + w - s ^ 2) ^ 2 - 4 * w ∧
        zetaInv (s ^ 2) w = ((1 + w - s ^ 2) - r) / (2 * w) :=
      ⟨Real.sqrt ((1 + w - s ^ 2) ^ 2 - 4 * w), Real.sqrt_nonneg _, Real.sq_sqrt hD0, rfl⟩
    have hbpos : 0 < 1 + w - s ^ 2 := by nlinarith
    have hrb : r < 1 + w - s ^ 2 := by
      by_contra hcon
      have h1 := mul_self_le_mul_self hbpos.le (not_lt.mp hcon)
      nlinarith
    have hzpos : 0 < zetaInv (s ^ 2) w := by
      rw [hzdef]
      apply div_pos
      · linarith
      · linarith
    have hzle : (1 + s) * zetaInv (s ^ 2) w ≤ 1 := by
      rw [hzdef, ← mul_div_assoc, div_le_one (by positivity)]
      by_contra hcon
      have hcon' := not_le.mp hcon
      have h1 : (1 + s) * r < (1 + s) * (1 + w - s ^ 2) - 2 * w := by linarith
      have h2 := mul_self_lt_mul_self (by positivity) h1
      have h3 : 0 ≤ w * s * (w - (1 + s) ^ 2) :=
        mul_nonneg (mul_nonneg hw0.le hs.le) (by linarith)
      have h4 : ((1 + s) * (1 + w - s ^ 2) - 2 * w) * ((1 + s) * (1 + w - s ^ 2) - 2 * w)
          - (1 + s) * r * ((1 + s) * r) = -4 * (w * s * (w - (1 + s) ^ 2)) := by
        linear_combination (-(1 + s) ^ 2) * hr2
      linarith
    have hz1' : zetaInv (s ^ 2) w ≤ 1 / (1 + s) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hzlt1 : zetaInv (s ^ 2) w < 1 := lt_of_le_of_lt hz1' hz1
    have hvzw : v (s ^ 2) (zetaInv (s ^ 2) w) = w := by
      rw [v_eq _ _ hzpos hzlt1]
      apply v_of_quad s w _ hzpos hzlt1
      rw [hzdef]
      exact quad_root _ _ _ hw0.ne' hr2
    refine ⟨⟨hzpos, hz1'⟩, ?_⟩
    intro ζ hζ
    constructor
    · intro h
      have hζ1 : ζ < 1 := lt_of_le_of_lt hζ.2 hz1
      have hζle : (1 + s) * ζ ≤ 1 := by
        have h5 := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + s)).mp hζ.2
        linarith
      apply inj_aux s ζ (zetaInv (s ^ 2) w) hs hζ.1 hzpos hζle hzle
      rw [← v_eq _ _ hζ.1 hζ1, ← v_eq _ _ hzpos hzlt1, h, hvzw]
    · intro h
      rw [h]
      exact hvzw
