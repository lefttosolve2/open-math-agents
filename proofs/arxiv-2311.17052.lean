import OMAStatements.S_arxiv_2311_17052
import Mathlib

open OMA.S_arxiv_2311_17052

namespace OMA.P_arxiv_2311_17052

theorem L_neg {ζ : ℝ} (h : ζ < 1) : L (-ζ) = 1 / (1 - ζ) := by
  unfold L
  have hf : ∀ x : ℝ, Real.exp (-(-ζ) * x) * Real.exp (-x) = Real.exp ((ζ - 1) * x) := by
    intro x; rw [← Real.exp_add]; ring_nf
  simp_rw [hf]
  rw [integral_exp_mul_Ioi (by linarith) 0]
  have : (1 : ℝ) - ζ ≠ 0 := by linarith
  have : ζ - 1 ≠ 0 := by linarith
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

theorem v_eq (lam : ℝ) {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1) :
    v lam ζ = lam / (1 - ζ) + 1 / ζ := by
  unfold v
  rw [L_neg h1]
  have : (1 : ℝ) - ζ ≠ 0 := by linarith
  have : ζ ≠ 0 := by linarith
  field_simp
  ring

/-- the key identity -/
theorem v_eq_iff (lam w : ℝ) {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1) :
    v lam ζ = w ↔ w * ζ ^ 2 - (1 + w - lam) * ζ + 1 = 0 := by
  rw [v_eq lam h0 h1]
  have : (1 : ℝ) - ζ ≠ 0 := by linarith
  have : ζ ≠ 0 := by linarith
  have e : lam / (1 - ζ) + 1 / ζ = (lam * ζ + (1 - ζ)) / (ζ * (1 - ζ)) := by
    field_simp
  rw [e, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

theorem key (lam s ζ : ℝ) (hs : s ^ 2 = lam) (h0 : 0 < ζ) (h1 : ζ < 1) :
    lam / (1 - ζ) + 1 / ζ - (1 + s) ^ 2 = (1 - (1 + s) * ζ) ^ 2 / (ζ * (1 - ζ)) := by
  have : (1 : ℝ) - ζ ≠ 0 := by linarith
  have : ζ ≠ 0 := by linarith
  subst hs
  field_simp
  ring

end OMA.P_arxiv_2311_17052

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hlam
  set s := Real.sqrt lam with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hlam
  have hs2 : s ^ 2 = lam := Real.sq_sqrt hlam.le
  have hzs0 : 0 < 1 / (1 + s) := by positivity
  have hzs1 : 1 / (1 + s) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  -- value at the minimizer
  have hvmin : v lam (1 / (1 + s)) = (1 + s) ^ 2 := by
    rw [OMA.P_arxiv_2311_17052.v_eq lam hzs0 hzs1, ← hs2]
    have h1 : (1 : ℝ) + s ≠ 0 := by linarith
    have h2 : (1 : ℝ) - 1 / (1 + s) = s / (1 + s) := by field_simp; ring
    rw [h2]
    field_simp
    ring
  -- characterization of equality
  have hge : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, (1 + s) ^ 2 ≤ v lam ζ := by
    rintro ζ ⟨h0, h1⟩
    have := OMA.P_arxiv_2311_17052.key lam s ζ hs2 h0 h1
    rw [OMA.P_arxiv_2311_17052.v_eq lam h0 h1]
    have : 0 ≤ (1 - (1 + s) * ζ) ^ 2 / (ζ * (1 - ζ)) := by
      apply div_nonneg (sq_nonneg _); apply mul_nonneg <;> linarith
    linarith
  refine ⟨fun ζ hζ => OMA.P_arxiv_2311_17052.v_eq lam hζ.1 hζ.2, ⟨⟨1 / (1 + s), ⟨hzs0, hzs1⟩, hvmin⟩, ?_⟩, ?_, ?_⟩
  · rintro y ⟨ζ, hζ, rfl⟩
    exact hge ζ hζ
  · rintro ζ ⟨h0, h1⟩
    constructor
    · intro hv
      have := OMA.P_arxiv_2311_17052.key lam s ζ hs2 h0 h1
      rw [← OMA.P_arxiv_2311_17052.v_eq lam h0 h1, hv, sub_self] at this
      have hpos : 0 < ζ * (1 - ζ) := by apply mul_pos <;> linarith
      have h2 : (1 - (1 + s) * ζ) ^ 2 = 0 := by
        have := this.symm
        rwa [div_eq_zero_iff, or_iff_left hpos.ne'] at this
      have h3 : 1 - (1 + s) * ζ = 0 := by simpa using h2
      field_simp
      linarith
    · rintro rfl; exact hvmin
  · intro w hw
    have hw0 : 0 < w := by nlinarith
    set B := 1 + w - lam with hBdef
    set D := B ^ 2 - 4 * w with hDdef
    have hD : D = (w - (1 + s) ^ 2) * (w - (1 - s) ^ 2) := by
      simp only [hDdef, hBdef]; rw [← hs2]; ring
    have hD0 : 0 ≤ D := by
      rw [hD]; apply mul_nonneg
      · linarith
      · nlinarith
    set r := Real.sqrt D with hrdef
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = D := Real.sq_sqrt hD0
    have hB : 0 < B := by simp only [hBdef]; rw [← hs2]; nlinarith
    have hBr : r < B := by nlinarith
    have hz : zetaInv lam w = (B - r) / (2 * w) := rfl
    set z0 := (B - r) / (2 * w) with hz0
    set z1 := (B + r) / (2 * w) with hz1
    have hsum : w * (z0 + z1) = B := by simp only [hz0, hz1]; field_simp; ring
    have hprod : w * (z0 * z1) = 1 := by
      simp only [hz0, hz1]; field_simp; linear_combination (-1 : ℝ) * hr2
    have hz01 : z0 ≤ z1 := by
      simp only [hz0, hz1]; apply div_le_div_of_nonneg_right _ (by linarith); linarith
    have hz0pos : 0 < z0 := by simp only [hz0]; apply div_pos <;> linarith
    have hz10 : r = 0 → z0 = z1 := by intro h0; simp only [hz0, hz1, h0, sub_zero, add_zero]
    clear_value z0 z1
    have hq : ∀ ζ : ℝ, w * ζ ^ 2 - B * ζ + 1 = w * (ζ - z0) * (ζ - z1) := by
      intro ζ; linear_combination ζ * hsum - hprod
    set t := 1 / (1 + s) with ht
    have hqt : w * t ^ 2 - B * t + 1 = s * ((1 + s) ^ 2 - w) / (1 + s) ^ 2 := by
      simp only [ht, hBdef]; rw [← hs2]; field_simp; ring
    have hqt0 : w * t ^ 2 - B * t + 1 ≤ 0 := by
      rw [hqt]; apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonneg_of_nonpos hs0.le; linarith
    have hz0t : z0 ≤ t := by
      by_contra h; push Not at h
      have := hq t
      have : 0 < w * (t - z0) * (t - z1) := by
        apply mul_pos_of_neg_of_neg
        · nlinarith
        · linarith
      linarith
    have hz1t : t ≤ z1 := by
      by_contra h; push Not at h
      have := hq t
      have : 0 < w * (t - z0) * (t - z1) := by
        apply mul_pos (mul_pos hw0 (by linarith)) (by linarith)
      linarith
    refine ⟨by rw [hz]; exact ⟨hz0pos, hz0t⟩, ?_⟩
    rintro ζ ⟨h0, h1⟩
    have h1' : ζ < 1 := lt_of_le_of_lt h1 hzs1
    rw [OMA.P_arxiv_2311_17052.v_eq_iff lam w h0 h1', hz, hq]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · linarith
        · linarith
      · -- ζ = z1 ≤ t ≤ z1, so t is a root, forcing w = (1+s)^2 and r = 0
        have hzt : z1 = t := by linarith
        have hq0 : w * t ^ 2 - B * t + 1 = 0 := by
          rw [hq t, ← hzt]; ring
        have hst : s * ((1 + s) ^ 2 - w) / (1 + s) ^ 2 = 0 := by rw [← hqt]; exact hq0
        rw [div_eq_zero_iff] at hst
        rcases hst with hst | hst
        · rcases mul_eq_zero.mp hst with hst | hst
          · linarith
          · have hw1 : w - (1 + s) ^ 2 = 0 := by linarith
            have hD' : D = 0 := by rw [hD, hw1]; ring
            have : r = 0 := by rw [hrdef, hD']; simp
            have := hz10 this
            linarith
        · have : (0:ℝ) < (1 + s) ^ 2 := by positivity
          linarith
    · intro h; rw [h]; ring
