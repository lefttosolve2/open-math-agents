-- Upstream: statements/mo-422990.lean (declaration OMA.S_mo_422990.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_422990
import Mathlib

open OMA.S_mo_422990 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_422990.main := by
  have bessel : ∀ {n : ℕ} (v e₁ e₂ : Fin n → ℝ), IsOrthonormalPair e₁ e₂ →
      (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 ≤ dotProduct v v := by
    intro n v e₁ e₂ ⟨h1, h2, h3⟩
    have hw : 0 ≤ dotProduct (v - (dotProduct v e₁) • e₁ - (dotProduct v e₂) • e₂)
        (v - (dotProduct v e₁) • e₁ - (dotProduct v e₂) • e₂) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm e₁ v, dotProduct_comm e₂ v, dotProduct_comm e₂ e₁, h1, h2, h3] at hw
    nlinarith [hw]
  have fin2 : ∀ (v e₁ e₂ : Fin 2 → ℝ), IsOrthonormalPair e₁ e₂ →
      (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 = dotProduct v v := by
    intro v e₁ e₂ ⟨h1, h2, h3⟩
    simp only [dotProduct, Fin.sum_univ_two] at h1 h2 h3 ⊢
    linear_combination
      (v 0 ^ 2 * (1 - e₂ 0 ^ 2) + v 1 ^ 2 * e₂ 0 ^ 2 - 2 * v 0 * v 1 * e₂ 0 * e₂ 1) * h1 +
      (v 0 ^ 2 * e₁ 1 ^ 2 + v 1 ^ 2 * (1 - e₁ 1 ^ 2) - 2 * v 0 * v 1 * e₁ 0 * e₁ 1) * h2 +
      ((v 0 ^ 2 - v 1 ^ 2) * (e₂ 0 * e₁ 0 - e₁ 1 * e₂ 1) +
        2 * v 0 * v 1 * (e₁ 0 * e₂ 1 + e₁ 1 * e₂ 0)) * h3
  have ne0 : ∀ {n : ℕ} (e₁ e₂ : Fin n → ℝ), IsOrthonormalPair e₁ e₂ → e₁ ≠ 0 ∧ e₂ ≠ 0 := by
    intro n e₁ e₂ ⟨h1, h2, _⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at h1; simp at h1
    · rw [h] at h2; simp at h2
  have P3 : ∀ {n : ℕ} (K f ε : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (grad e₁ e₂ : Fin n → ℝ),
      K ≤ 0 → 0 < ε → IsOrthonormalPair e₁ e₂ →
      (∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u (H.mulVec u)) →
      conformalSectionalCurv K f ε H grad e₁ e₂ < 0 := by
    intro n K f ε H grad e₁ e₂ hK hε ho hH
    have hA1 := hH e₁ (ne0 e₁ e₂ ho).1
    have hA2 := hH e₂ (ne0 e₁ e₂ ho).2
    have hS : 0 ≤ ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 -
        (dotProduct grad e₂) ^ 2) := mul_nonneg (sq_nonneg _) (by linarith [bessel grad e₁ e₂ ho])
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    nlinarith [mul_pos hε hA1, mul_pos hε hA2]
  have Hpos : ∀ u : Fin 2 → ℝ, u ≠ 0 →
      0 < dotProduct u (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec u) := by
    intro u hu
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have h0 : 0 ≤ dotProduct u u := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    have h1 : dotProduct u u ≠ 0 := fun h => hu (dotProduct_self_eq_zero.mp h)
    have : 0 < dotProduct u u := lt_of_le_of_ne h0 (Ne.symm h1)
    linarith
  have mneg : ∀ x y : ℝ, monkeySaddleCurv x y ≤ 0 := by
    intro x y
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg x, sq_nonneg y]
    · exact sq_nonneg _
  refine ⟨fun v e₁ e₂ ho => bessel v e₁ e₂ ho, fin2, P3, ?_, ?_, ?_, ⟨mneg, ?_, ?_, ?_⟩, ?_⟩
  · intro n K f ε c H grad e₁ e₂ hK hε ho hH
    obtain ⟨h1, h2, _⟩ := ho
    have hA1 := hH e₁
    have hA2 := hH e₂
    rw [h1] at hA1
    rw [h2] at hA2
    have hS : 0 ≤ ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 -
        (dotProduct grad e₂) ^ 2) :=
      mul_nonneg (sq_nonneg _) (by linarith [bessel grad e₁ e₂ ⟨h1, h2, by assumption⟩])
    have hin : K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) -
        ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2)
        ≤ -2 * c * ε := by nlinarith
    have := mul_le_mul_of_nonneg_left hin (Real.exp_pos (-2 * ε * f)).le
    simp only [conformalSectionalCurv]
    linarith
  · intro K f ε H grad e₁ e₂ ho
    simp only [conformalSectionalCurv]
    rw [← fin2 grad e₁ e₂ ho]
    ring
  · intro f
    have hc : Continuous (fun ε : ℝ => Real.exp (2 * ε * f)) := by fun_prop
    simpa using hc.tendsto 0
  · simp [monkeySaddleCurv]
  · intro x y ε e₁ e₂ hε ho
    exact P3 _ _ _ _ _ _ _ (mneg x y) hε ho Hpos
  · intro ε e₁ e₂ ⟨h1, h2, h3⟩
    simp only [conformalSectionalCurv, monkeySaddleCurv, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, h1, h2]
    simp
    ring
  · intro ε x e₁ e₂ hε ho
    obtain ⟨h1, h2, h3⟩ := ho
    have hS : 0 ≤ ε ^ 2 * (dotProduct x x - (dotProduct x e₁) ^ 2 - (dotProduct x e₂) ^ 2) :=
      mul_nonneg (sq_nonneg _) (by linarith [bessel x e₁ e₂ ⟨h1, h2, h3⟩])
    have he : Real.exp (-2 * ε * (dotProduct x x / 2)) = Real.exp (-ε * dotProduct x x) := by
      congr 1; ring
    have hp := Real.exp_pos (-ε * dotProduct x x)
    have key : conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ ≤
        -2 * ε * Real.exp (-ε * dotProduct x x) := by
      simp only [conformalSectionalCurv, Matrix.one_mulVec, h1, h2, he]
      nlinarith [mul_nonneg hp.le hS]
    exact ⟨key, lt_of_le_of_lt key (by nlinarith)⟩
