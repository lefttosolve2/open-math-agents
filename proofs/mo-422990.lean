import OMAStatements.S_mo_422990
import Mathlib

namespace OMA.Sol422990
open OMA.S_mo_422990

theorem bessel {n : ℕ} (v e₁ e₂ : Fin n → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 ≤ dotProduct v v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hw : 0 ≤ dotProduct (v - (dotProduct v e₁) • e₁ - (dotProduct v e₂) • e₂)
      (v - (dotProduct v e₁) • e₁ - (dotProduct v e₂) • e₂) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have : dotProduct (v - (dotProduct v e₁) • e₁ - (dotProduct v e₂) • e₂)
      (v - (dotProduct v e₁) • e₁ - (dotProduct v e₂) • e₂) =
      dotProduct v v - (dotProduct v e₁) ^ 2 - (dotProduct v e₂) ^ 2 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm e₁ v, dotProduct_comm e₂ v, dotProduct_comm e₂ e₁, h1, h2, h3]
    ring
  linarith

theorem parseval2 (v e₁ e₂ : Fin 2 → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 = dotProduct v v := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [dotProduct, Fin.sum_univ_two] at h1 h2 h3 ⊢
  have P1 : e₁ 0 ^ 2 + e₂ 0 ^ 2 = 1 := by
    linear_combination (e₂ 1) ^ 2 * h1 + (1 - (e₁ 0) ^ 2) * h2 + (e₁ 0 * e₂ 0 - e₁ 1 * e₂ 1) * h3
  have P2 : e₁ 1 ^ 2 + e₂ 1 ^ 2 = 1 := by
    linear_combination (1 - (e₂ 1) ^ 2) * h1 + (e₁ 0) ^ 2 * h2 + (-(e₁ 0 * e₂ 0) + e₁ 1 * e₂ 1) * h3
  have P3 : e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1 = 0 := by
    linear_combination (-(e₂ 0 * e₂ 1)) * h1 + (-(e₁ 0 * e₁ 1)) * h2 + (e₁ 0 * e₂ 1 + e₁ 1 * e₂ 0) * h3
  linear_combination (v 0) ^ 2 * P1 + (v 1) ^ 2 * P2 + 2 * v 0 * v 1 * P3

theorem ne0 {n : ℕ} (e : Fin n → ℝ) (h : dotProduct e e = 1) : e ≠ 0 := by
  rintro rfl; simp at h

theorem h2one (e : Fin 2 → ℝ) :
    dotProduct e (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec e) = 2 * dotProduct e e := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

end OMA.Sol422990

/-- Bessel's inequality `(v·e₁)² + (v·e₂)² ≤ |v|²` (Parseval when `n = 2`, via orthogonality of the
rows of a 2×2 orthogonal matrix) controls the gradient term, so every curvature bound is a sign
argument on `e^{-2εf}·(K - ε(e₁He₁ + e₂He₂) - ε²·(nonneg))`; the examples are direct evaluations. -/
theorem OMA.solution : type_of% @OMA.S_mo_422990.main := by
  open OMA.S_mo_422990 OMA.Sol422990 in
  have mono : ∀ x y : ℝ, monkeySaddleCurv x y ≤ 0 := by
    intro x y
    have : monkeySaddleCurv x y = -(36 * (x ^ 2 + y ^ 2) / (1 + 9 * (x ^ 2 + y ^ 2) ^ 2) ^ 2) := by
      unfold monkeySaddleCurv; ring
    rw [this]; exact neg_nonpos.mpr (by positivity)
  refine ⟨fun v e₁ e₂ h => bessel v e₁ e₂ h, fun v e₁ e₂ h => parseval2 v e₁ e₂ h, ?_, ?_, ?_, ?_,
    ⟨mono, by simp [monkeySaddleCurv], ?_, ?_⟩, ?_⟩
  · intro n K f ε H grad e₁ e₂ hK hε he hH
    have b := bessel grad e₁ e₂ he
    have p1 := hH e₁ (ne0 e₁ he.1)
    have p2 := hH e₂ (ne0 e₂ he.2.1)
    unfold conformalSectionalCurv
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    nlinarith [sq_nonneg ε, mul_pos hε p1, mul_pos hε p2,
      mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr b)]
  · intro n K f ε c H grad e₁ e₂ hK hε he hH
    have b := bessel grad e₁ e₂ he
    have p1 := hH e₁
    have p2 := hH e₂
    rw [he.1] at p1; rw [he.2.1] at p2
    unfold conformalSectionalCurv
    have hb : K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) -
        ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2) ≤
        -2 * c * ε := by
      nlinarith [mul_le_mul_of_nonneg_left p1 hε.le, mul_le_mul_of_nonneg_left p2 hε.le,
        mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr b)]
    have := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-2 * ε * f)).le
    linarith
  · intro K f ε H grad e₁ e₂ he
    unfold conformalSectionalCurv
    have := parseval2 grad e₁ e₂ he
    have h0 : dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2 = 0 := by
      linarith
    rw [h0]; ring
  · intro f
    have hc : Continuous fun ε : ℝ => Real.exp (2 * ε * f) := by fun_prop
    simpa using hc.tendsto 0
  · intro x y ε e₁ e₂ hε he
    unfold conformalSectionalCurv
    have := parseval2 ![2 * x, 2 * y] e₁ e₂ he
    have h0 : dotProduct ![2 * x, 2 * y] ![2 * x, 2 * y] - (dotProduct ![2 * x, 2 * y] e₁) ^ 2 -
        (dotProduct ![2 * x, 2 * y] e₂) ^ 2 = 0 := by linarith
    rw [h0, h2one, h2one, he.1, he.2.1]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    have := mono x y
    nlinarith
  · intro ε e₁ e₂ he
    unfold conformalSectionalCurv
    rw [h2one, h2one, he.1, he.2.1]
    simp [monkeySaddleCurv]
    ring
  · intro ε x e₁ e₂ hε he
    have b := bessel x e₁ e₂ he
    have hx : Real.exp (-2 * ε * (dotProduct x x / 2)) = Real.exp (-ε * dotProduct x x) := by
      congr 1; ring
    have h1 : dotProduct e₁ ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec e₁) = 1 := by
      rw [Matrix.one_mulVec]; exact he.1
    have h2 : dotProduct e₂ ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec e₂) = 1 := by
      rw [Matrix.one_mulVec]; exact he.2.1
    unfold conformalSectionalCurv
    rw [hx, h1, h2]
    have hE := Real.exp_pos (-ε * dotProduct x x)
    have hB : 0 ≤ ε ^ 2 * (dotProduct x x - (dotProduct x e₁) ^ 2 - (dotProduct x e₂) ^ 2) :=
      mul_nonneg (sq_nonneg ε) (by linarith)
    constructor
    · nlinarith [mul_nonneg hE.le hB]
    · nlinarith [mul_nonneg hE.le hB, mul_pos hE hε]
