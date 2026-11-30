import OMAStatements.S_mo_392271
import Mathlib.Tactic

-- Problem: exp(-‖x - x'‖^γ) is not PSD on spheres for large γ (MathOverflow 392271)
-- Credit: @yhay81
-- γ = 40, points (1,0), (3/5,4/5), (-7/25,24/25) on the circle in the first two coordinates of
-- ℝ^d, a = (1,-2,1): squared distances 4/5, 4/5, 64/25, and the quadratic form is
-- 6 - 8 exp(-(4/5)^20) + 2 exp(-(64/25)^20) < 6 - 8·(49/50) + 1 < 0.

namespace OMA.P392271

/-- The point `p e₀ + q e₁` of `ℝ^d`. -/
noncomputable def pt {d : ℕ} (i0 i1 : Fin d) (p q : ℝ) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i0 p + EuclideanSpace.single i1 q

theorem norm_pt_sq {d : ℕ} (i0 i1 : Fin d) (h : i0 ≠ i1) (p q : ℝ) :
    ‖pt i0 i1 p q‖ ^ 2 = p ^ 2 + q ^ 2 := by
  unfold pt
  rw [norm_add_sq_real, PiLp.norm_single, PiLp.norm_single,
    EuclideanSpace.inner_single_left]
  simp [h, sq_abs]

theorem pt_sub {d : ℕ} (i0 i1 : Fin d) (p q p' q' : ℝ) :
    pt i0 i1 p q - pt i0 i1 p' q' = pt i0 i1 (p - p') (q - q') := by
  unfold pt
  ext k
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.single_apply]
  split_ifs <;> ring

theorem dist_pow {d : ℕ} (i0 i1 : Fin d) (h : i0 ≠ i1) (p q p' q' : ℝ) :
    dist (pt i0 i1 p q) (pt i0 i1 p' q') ^ (40 : ℝ) = ((p - p') ^ 2 + (q - q') ^ 2) ^ 20 := by
  rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, dist_eq_norm, pt_sub,
    show (40 : ℕ) = 2 * 20 by norm_num, pow_mul, norm_pt_sq i0 i1 h]

theorem norm_pt_one {d : ℕ} (i0 i1 : Fin d) (h : i0 ≠ i1) (p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) :
    ‖pt i0 i1 p q‖ = 1 := by
  have e := norm_pt_sq i0 i1 h p q
  rw [hpq] at e
  have := norm_nonneg (pt i0 i1 p q)
  nlinarith

end OMA.P392271

open OMA.P392271 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392271.main) := by
  rintro ⟨D, hD⟩
  set d := max D 2
  have h2 : 2 ≤ d := le_max_right _ _
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let x : Fin 3 → EuclideanSpace ℝ (Fin d) :=
    ![pt i0 i1 1 0, pt i0 i1 (3 / 5) (4 / 5), pt i0 i1 (-7 / 25) (24 / 25)]
  have n0 := norm_pt_one i0 i1 hne 1 0 (by norm_num)
  have n1 := norm_pt_one i0 i1 hne (3 / 5) (4 / 5) (by norm_num)
  have n2 := norm_pt_one i0 i1 hne (-7 / 25) (24 / 25) (by norm_num)
  have hx : ∀ i, ‖x i‖ = 1 := by
    intro i
    fin_cases i
    · exact n0
    · exact n1
    · exact n2
  have H := hD d (le_max_left _ _) 40 (by norm_num) 3 x hx ![1, -2, 1]
  simp only [Fin.sum_univ_three] at H
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dist_pow i0 i1 hne] at H
  norm_num at H
  have ey : 49 / 50 ≤ Real.exp (-(1099511627776 / 95367431640625)) := by
    linarith [Real.add_one_le_exp (-(1099511627776 / 95367431640625 : ℝ))]
  have ez : Real.exp (-(1329227995784915872903807060280344576 / 9094947017729282379150390625))
      ≤ 1 / 2 := by
    have : 2 ≤ Real.exp (1329227995784915872903807060280344576 / 9094947017729282379150390625) := by
      linarith [Real.add_one_le_exp
        (1329227995784915872903807060280344576 / 9094947017729282379150390625 : ℝ)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  linarith
