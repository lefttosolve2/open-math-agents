import OMAStatements.S_mo_422990
import Mathlib.Tactic

open OMA.S_mo_422990

namespace OMA.P_mo_422990

def residual {n : ℕ} (v e₁ e₂ : Fin n → ℝ) : Fin n → ℝ :=
  v - (dotProduct v e₁ • e₁ + dotProduct v e₂ • e₂)

lemma residual_sq {n : ℕ} (v e₁ e₂ : Fin n → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    dotProduct (residual v e₁ e₂) (residual v e₁ e₂) =
      dotProduct v v - (dotProduct v e₁) ^ 2 - (dotProduct v e₂) ^ 2 := by
  rcases h with ⟨h₁, h₂, h₁₂⟩
  have h₂₁ : dotProduct e₂ e₁ = 0 := (dotProduct_comm _ _).trans h₁₂
  simp only [residual, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, h₁, h₂, h₁₂, h₂₁, smul_eq_mul,
    dotProduct_comm e₁ v, dotProduct_comm e₂ v]
  ring

lemma bessel {n : ℕ} (v e₁ e₂ : Fin n → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 ≤ dotProduct v v := by
  have hp : 0 ≤ dotProduct (residual v e₁ e₂) (residual v e₁ e₂) := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [residual_sq v e₁ e₂ h] at hp
  linarith

lemma parseval (v e₁ e₂ : Fin 2 → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 = dotProduct v v := by
  let r := residual v e₁ e₂
  have hr := residual_sq v e₁ e₂ h
  rcases h with ⟨h₁, h₂, h₁₂⟩
  have h₂₁ : dotProduct e₂ e₁ = 0 := (dotProduct_comm _ _).trans h₁₂
  have hr₁ : dotProduct r e₁ = 0 := by
    simp [r, residual, sub_dotProduct, add_dotProduct, h₁, h₂₁, smul_eq_mul]
  have hr₂ : dotProduct r e₂ = 0 := by
    simp [r, residual, sub_dotProduct, add_dotProduct, h₂, h₁₂, smul_eq_mul]
  simp only [dotProduct, Fin.sum_univ_two] at h₁ h₂ h₁₂ hr₁ hr₂
  let d := e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0
  have hd : d ^ 2 = 1 := calc
    d ^ 2 = (e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1) * (e₂ 0 * e₂ 0 + e₂ 1 * e₂ 1) -
        (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) ^ 2 := by dsimp [d]; ring
    _ = 1 := by rw [h₁, h₂, h₁₂]; norm_num
  have hdn : d ≠ 0 := by
    intro hz
    norm_num [hz] at hd
  have hz₀ : r 0 = 0 := by
    refine (mul_eq_zero.mp (show d * r 0 = 0 from ?_)).resolve_left hdn
    dsimp [d]
    linear_combination e₂ 1 * hr₁ - e₁ 1 * hr₂
  have hz₁ : r 1 = 0 := by
    refine (mul_eq_zero.mp (show d * r 1 = 0 from ?_)).resolve_left hdn
    dsimp [d]
    linear_combination e₁ 0 * hr₂ - e₂ 0 * hr₁
  have hz : dotProduct r r = 0 := by
    simp [dotProduct, Fin.sum_univ_two, hz₀, hz₁]
  change dotProduct r r = _ at hr
  rw [hz] at hr
  linarith

lemma curvature_neg {n : ℕ} (K f ε : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (grad e₁ e₂ : Fin n → ℝ) (hK : K ≤ 0) (hε : 0 < ε) (he : IsOrthonormalPair e₁ e₂)
    (hH : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u (H.mulVec u)) :
    conformalSectionalCurv K f ε H grad e₁ e₂ < 0 := by
  have hn (u : Fin n → ℝ) (hu : dotProduct u u = 1) : u ≠ 0 := by
    rintro rfl
    simp at hu
  have ht := mul_pos hε (add_pos (hH _ (hn _ he.1)) (hH _ (hn _ he.2.1)))
  have hq := mul_nonneg (sq_nonneg ε)
    (show 0 ≤ dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2 by
      linarith [bessel grad e₁ e₂ he])
  unfold conformalSectionalCurv
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)

lemma curvature_bound {n : ℕ} (K f ε c : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (grad e₁ e₂ : Fin n → ℝ) (hK : K ≤ 0) (hε : 0 < ε) (he : IsOrthonormalPair e₁ e₂)
    (hH : ∀ u : Fin n → ℝ, c * dotProduct u u ≤ dotProduct u (H.mulVec u)) :
    conformalSectionalCurv K f ε H grad e₁ e₂ ≤ -2 * c * ε * Real.exp (-2 * ε * f) := by
  have ht := add_le_add (hH e₁) (hH e₂)
  rw [he.1, he.2.1] at ht
  have ht' := mul_le_mul_of_nonneg_left ht hε.le
  have hq := mul_nonneg (sq_nonneg ε)
    (show 0 ≤ dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2 by
      linarith [bessel grad e₁ e₂ he])
  unfold conformalSectionalCurv
  rw [mul_comm (-2 * c * ε)]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

lemma curvature_two (K f ε : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (grad e₁ e₂ : Fin 2 → ℝ) (he : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv K f ε H grad e₁ e₂ =
      Real.exp (-2 * ε * f) * (K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂))) := by
  have hq : dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2 = 0 := by
    linarith [parseval grad e₁ e₂ he]
  simp only [conformalSectionalCurv, hq, mul_zero, sub_zero]

lemma saddle_nonpos (x y : ℝ) : monkeySaddleCurv x y ≤ 0 := by
  unfold monkeySaddleCurv
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (sq_nonneg _)

lemma saddle_zero : monkeySaddleCurv 0 0 = 0 := by
  norm_num [monkeySaddleCurv]

end OMA.P_mo_422990

open OMA.P_mo_422990

theorem OMA.solution : type_of% @OMA.S_mo_422990.main := by
  refine ⟨@bessel, parseval, @curvature_neg, @curvature_bound, curvature_two, ?_,
    ⟨saddle_nonpos, saddle_zero, ?_, ?_⟩, ?_⟩
  · intro f
    have hc : Continuous (fun ε : ℝ => Real.exp (2 * ε * f)) := by fun_prop
    have hc₀ := hc.continuousAt (x := (0 : ℝ))
    change Filter.Tendsto _ _ (nhds (Real.exp (2 * (0 : ℝ) * f))) at hc₀
    simpa only [mul_zero, zero_mul, Real.exp_zero] using hc₀
  · intro x y ε e₁ e₂ hε he
    rw [curvature_two _ _ _ _ _ _ _ he]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, he.1, he.2.1]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    linarith [saddle_nonpos x y]
  · intro ε e₁ e₂ he
    rw [curvature_two _ _ _ _ _ _ _ he]
    simp [saddle_zero, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul, he.1, he.2.1]
    ring
  · intro ε x e₁ e₂ hε he
    have hb := curvature_bound 0 (dotProduct x x / 2) ε 1 1 x e₁ e₂ le_rfl hε he
      (fun u => by simp [Matrix.one_mulVec])
    have harg : -2 * ε * (dotProduct x x / 2) = -ε * dotProduct x x := by ring
    rw [harg, mul_one] at hb
    exact ⟨hb, hb.trans_lt (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _))⟩
