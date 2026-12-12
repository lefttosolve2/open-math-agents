import OMAStatements.S_mo_422990
import Mathlib

/-! Bessel inequality from the nonnegativity of the squared residual, Parseval in dimension two
from orthogonality of the 2x2 frame matrix, then the curvature sign estimates follow by
elementary real arithmetic. -/

open OMA.S_mo_422990 in
theorem OMA.solution : type_of% @OMA.S_mo_422990.main := by
  have key : ∀ {n : ℕ} (v e₁ e₂ : Fin n → ℝ) (a b : ℝ),
      ∑ i, (v i - a * e₁ i - b * e₂ i) ^ 2 =
        dotProduct v v - 2 * a * dotProduct v e₁ - 2 * b * dotProduct v e₂ +
          a ^ 2 * dotProduct e₁ e₁ + b ^ 2 * dotProduct e₂ e₂ +
          2 * a * b * dotProduct e₁ e₂ := by
    intro n v e₁ e₂ a b
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hB : ∀ {n : ℕ} (v e₁ e₂ : Fin n → ℝ), IsOrthonormalPair e₁ e₂ →
      (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 ≤ dotProduct v v := by
    intro n v e₁ e₂ h
    have hnn := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg (v i - dotProduct v e₁ * e₁ i - dotProduct v e₂ * e₂ i))
    rw [key v e₁ e₂ (dotProduct v e₁) (dotProduct v e₂), h.1, h.2.1, h.2.2] at hnn
    linarith
  have hR : ∀ a b c d p q : ℝ, a * a + b * b = 1 → c * c + d * d = 1 → a * c + b * d = 0 →
      (p * a + q * b) ^ 2 + (p * c + q * d) ^ 2 = p * p + q * q := by
    intro a b c d p q h1 h2 h3
    have had : a ^ 2 = d ^ 2 := by
      linear_combination (a * c - b * d) * h3 - a ^ 2 * h2 + d ^ 2 * h1
    have hA : a ^ 2 + c ^ 2 = 1 := by linear_combination had + h2
    have hBB : b ^ 2 + d ^ 2 = 1 := by linear_combination h1 - had
    have hC : a * b + c * d = 0 := by
      linear_combination a * b * had + a * d * h3 + c * b * h3 + c * d * h2 - c * d * hBB -
        (a * b + c * d) * hA
    linear_combination p ^ 2 * hA + 2 * p * q * hC + q ^ 2 * hBB
  have hP : ∀ (v e₁ e₂ : Fin 2 → ℝ), IsOrthonormalPair e₁ e₂ →
      (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 = dotProduct v v := by
    intro v e₁ e₂ h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [dotProduct, Fin.sum_univ_two] at h1 h2 h3 ⊢
    exact hR _ _ _ _ _ _ h1 h2 h3
  have hpos : ∀ {n : ℕ} (u : Fin n → ℝ), u ≠ 0 → 0 < dotProduct u u := by
    intro n u hu
    have hnn : 0 ≤ dotProduct u u := by
      unfold dotProduct
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))
    exact lt_of_le_of_ne hnn (fun h0 => hu (dotProduct_self_eq_zero.mp h0.symm))
  have hne : ∀ {n : ℕ} (e : Fin n → ℝ), dotProduct e e = 1 → e ≠ 0 := by
    intro n e he h0
    rw [h0, dotProduct_zero] at he
    exact zero_ne_one he
  have hpd : ∀ {n : ℕ} (c : ℝ) (u : Fin n → ℝ),
      dotProduct u ((c • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec u) = c * dotProduct u u := by
    intro n c u
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 : ∀ {n : ℕ} (K f ε : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (grad e₁ e₂ : Fin n → ℝ),
      K ≤ 0 → 0 < ε → IsOrthonormalPair e₁ e₂ →
      (∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u (H.mulVec u)) →
      conformalSectionalCurv K f ε H grad e₁ e₂ < 0 := by
    intro n K f ε H grad e₁ e₂ hK hε h hH
    have hA := hH e₁ (hne e₁ h.1)
    have hA2 := hH e₂ (hne e₂ h.2.1)
    have hG := hB grad e₁ e₂ h
    have t1 := mul_pos hε (add_pos hA hA2)
    have t2 := mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hG)
    unfold conformalSectionalCurv
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    linarith
  have h4 : ∀ {n : ℕ} (K f ε c : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (grad e₁ e₂ : Fin n → ℝ),
      K ≤ 0 → 0 < ε → IsOrthonormalPair e₁ e₂ →
      (∀ u : Fin n → ℝ, c * dotProduct u u ≤ dotProduct u (H.mulVec u)) →
      conformalSectionalCurv K f ε H grad e₁ e₂ ≤ -2 * c * ε * Real.exp (-2 * ε * f) := by
    intro n K f ε c H grad e₁ e₂ hK hε h hH
    have hA := hH e₁
    rw [h.1, mul_one] at hA
    have hA2 := hH e₂
    rw [h.2.1, mul_one] at hA2
    have hG := hB grad e₁ e₂ h
    have t1 := mul_le_mul_of_nonneg_left hA hε.le
    have t1' := mul_le_mul_of_nonneg_left hA2 hε.le
    have t2 := mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hG)
    have hin : K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) -
        ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2) ≤
        -2 * c * ε := by
      linarith
    have hm := mul_le_mul_of_nonneg_left hin (Real.exp_pos (-2 * ε * f)).le
    unfold conformalSectionalCurv
    linarith
  have h5 : ∀ (K f ε : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) (grad e₁ e₂ : Fin 2 → ℝ),
      IsOrthonormalPair e₁ e₂ →
      conformalSectionalCurv K f ε H grad e₁ e₂ =
        Real.exp (-2 * ε * f) *
          (K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂))) := by
    intro K f ε H grad e₁ e₂ h
    unfold conformalSectionalCurv
    rw [← hP grad e₁ e₂ h]
    ring
  have h6 : ∀ f : ℝ, Filter.Tendsto (fun ε : ℝ => Real.exp (2 * ε * f)) (nhds 0) (nhds 1) := by
    intro f
    have hc : Continuous (fun ε : ℝ => Real.exp (2 * ε * f)) := by fun_prop
    have h0 : Real.exp (2 * (0 : ℝ) * f) = 1 := by rw [mul_zero, zero_mul, Real.exp_zero]
    rw [← h0]
    exact hc.tendsto 0
  have hm : ∀ x y : ℝ, monkeySaddleCurv x y ≤ 0 := by
    intro x y
    unfold monkeySaddleCurv
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x, sq_nonneg y]) (sq_nonneg _)
  have hm0 : monkeySaddleCurv 0 0 = 0 := by
    unfold monkeySaddleCurv
    norm_num
  have h7c : ∀ (x y ε : ℝ) (e₁ e₂ : Fin 2 → ℝ), 0 < ε → IsOrthonormalPair e₁ e₂ →
      conformalSectionalCurv (monkeySaddleCurv x y) (x ^ 2 + y ^ 2) ε
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![2 * x, 2 * y] e₁ e₂ < 0 := by
    intro x y ε e₁ e₂ hε h
    refine h3 _ _ ε _ _ e₁ e₂ (hm x y) hε h (fun u hu => ?_)
    rw [hpd]
    have hu2 := hpos u hu
    linarith
  have hz : (![0, 0] : Fin 2 → ℝ) = 0 := by
    funext i
    fin_cases i <;> rfl
  have h7d : ∀ (ε : ℝ) (e₁ e₂ : Fin 2 → ℝ), IsOrthonormalPair e₁ e₂ →
      conformalSectionalCurv (monkeySaddleCurv 0 0) 0 ε
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![0, 0] e₁ e₂ = -4 * ε := by
    intro ε e₁ e₂ h
    unfold conformalSectionalCurv
    rw [hpd, hpd, h.1, h.2.1, hm0, hz, zero_dotProduct, zero_dotProduct, zero_dotProduct,
      mul_zero, Real.exp_zero]
    ring
  have h8 : ∀ (ε : ℝ) (x e₁ e₂ : Fin 3 → ℝ), 0 < ε → IsOrthonormalPair e₁ e₂ →
      conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ ≤
        -2 * ε * Real.exp (-ε * dotProduct x x) ∧
      conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ < 0 := by
    intro ε x e₁ e₂ hε h
    have hh := h4 0 (dotProduct x x / 2) ε 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ le_rfl hε h
      (fun u => by rw [Matrix.one_mulVec, one_mul])
    have e : -2 * ε * (dotProduct x x / 2) = -ε * dotProduct x x := by ring
    rw [e, mul_one] at hh
    have hE := mul_pos hε (Real.exp_pos (-ε * dotProduct x x))
    exact ⟨hh, lt_of_le_of_lt hh (by linarith)⟩
  exact ⟨hB, hP, h3, h4, h5, h6, ⟨hm, hm0, h7c, h7d⟩, h8⟩
