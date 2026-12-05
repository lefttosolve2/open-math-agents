import OMAStatements.S_mo_221751

open Matrix OMA.S_mo_221751

private theorem formula (a b : ℝ) (h : feasible a b) :
    residual a b =
      ![![a * (1 + b) / (a + b + a * b), -a / (a + b + a * b)],
        ![-b / (a + b + a * b), b * (1 + a) / (a + b + a * b)]] := by
  let U := S + perturbation a b
  have hU : IsUnit U.det := isUnit_iff_ne_zero.mpr h.2.2.det_pos.ne'
  have hdet : U.det = a + b + a * b := by
    simp [U, S, perturbation, Matrix.det_fin_two]
    ring
  have hmul : residual a b = perturbation a b * U⁻¹ := by
    unfold OMA.S_mo_221751.residual
    change 1 - S * U⁻¹ = perturbation a b * U⁻¹
    rw [← Matrix.mul_nonsing_inv U hU, ← sub_mul]
    congr 1
    simp [U]
  rw [hmul, Matrix.inv_def, Ring.inverse_eq_inv, hdet, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, S, perturbation, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_221751.main := by
  constructor
  · intro a b h
    let d := a + b + a * b
    have hd : d ≠ 0 := by
      have hh := h.2.2.det_pos
      simp [S, perturbation, Matrix.det_fin_two] at hh
      exact fun hzero => by dsimp [d] at hzero; nlinarith
    rw [formula a b h]
    change 1 / 2 < max (max |a * (1 + b) / d| |(-a) / d|)
      (max |(-b) / d| |b * (1 + a) / d|)
    by_contra! hbound
    have h₁ := (abs_le.mp (max_le_iff.mp (max_le_iff.mp hbound).1).1).2
    have h₂ := (abs_le.mp (max_le_iff.mp (max_le_iff.mp hbound).1).2).1
    have h₃ := (abs_le.mp (max_le_iff.mp (max_le_iff.mp hbound).2).1).1
    have h₄ := (abs_le.mp (max_le_iff.mp (max_le_iff.mp hbound).2).2).2
    have he₁ : a * (1 + b) / d - (-b) / d = 1 := by
      rw [← sub_div, div_eq_iff hd]
      dsimp [d]
      ring
    have he₂ : b * (1 + a) / d - (-a) / d = 1 := by
      rw [← sub_div, div_eq_iff hd]
      dsimp [d]
      ring
    have hea : a * (1 + b) / d = 1 / 2 := by linarith
    have heb : (-a) / d = -(1 / 2) := by linarith
    have hz : a * b / d = 0 := by
      have hs : a * b / d = a * (1 + b) / d + (-a) / d := by
        rw [← add_div]
        congr 1
        ring
      rw [hs, hea, heb, add_neg_cancel]
    exact (div_ne_zero (mul_ne_zero h.1 h.2.1) hd) hz
  · intro ε hε
    let t := ε / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have hP : feasible t t := by
      refine ⟨ht.ne', ht.ne', ?_⟩
      have hD : (perturbation t t).PosDef := by
        apply Matrix.PosDef.diagonal
        intro i
        fin_cases i <;> simpa using ht
      have hS : S.PosSemidef := by
        convert Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 2 => (1 : ℝ)) using 1
        ext i j
        simp [S, Matrix.vecMulVec_apply]
      exact hD.posSemidef_add hS
    refine ⟨t, t, hP, ?_⟩
    rw [formula t t hP]
    have hd : 0 < t + t + t * t := by positivity
    change max (max |t * (1 + t) / (t + t + t * t)| |(-t) / (t + t + t * t)|)
      (max |(-t) / (t + t + t * t)| |t * (1 + t) / (t + t + t * t)|) < 1 / 2 + ε
    have h1 : |t * (1 + t) / (t + t + t * t)| < 1 / 2 + ε := by
      rw [abs_of_nonneg (by positivity), div_lt_iff₀ hd]
      have hεt : 2 * t = ε := by dsimp [t]; ring
      have hs := mul_pos (show 0 < t ^ 2 by positivity) (show 0 < 3 / 2 + t by positivity)
      nlinarith
    have h2 : |(-t) / (t + t + t * t)| < 1 / 2 + ε := by
      rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
      have hle : t ≤ t * (1 + t) := by nlinarith
      have h1' := h1
      rw [abs_of_nonneg (by positivity)] at h1'
      exact (div_le_div_of_nonneg_right hle hd.le).trans_lt h1'
    exact max_lt (max_lt h1 h2) (max_lt h2 h1)
