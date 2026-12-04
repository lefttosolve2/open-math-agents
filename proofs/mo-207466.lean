import OMAStatements.S_mo_207466

-- Credit: @Oceanswave

/-!
# Smooth unbounded domain homeomorphic but not bi-Lipschitz to the unit ball (MathOverflow 207466)

Take `g = id : ℝ → ℝ` and `U = {x : ℝ | 0 < x}`. Then `g` is `C¹` with
`deriv g x = 1 ≠ 0` everywhere, `U` is homeomorphic to `Metric.ball (0 : ℝ) 1 = (-1, 1)`
via the Möbius map `x ↦ (x - 1) / (x + 1)` with inverse `y ↦ (1 + y) / (1 - y)`,
and `U` cannot be bi-Lipschitz equivalent to `Metric.ball (0 : ℝ) 1` because the open
unit ball has diameter at most `2` whereas `U` is unbounded.
-/

namespace OMA.P_mo_207466

private def U : Set ℝ := {x : ℝ | 0 < x}

private lemma mem_ball_of_pos {x : ℝ} (hx : 0 < x) :
    (x - 1) / (x + 1) ∈ Metric.ball (0 : ℝ) 1 := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  have hden : 0 < x + 1 := by linarith
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_iff₀ hden).mpr (by linarith)⟩

private lemma pos_of_mem_ball {y : ℝ} (hy : y ∈ Metric.ball (0 : ℝ) 1) :
    0 < (1 + y) / (1 - y) := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy
  exact div_pos (by linarith) (by linarith)

private noncomputable def homeo : U ≃ₜ Metric.ball (0 : ℝ) 1 where
  toFun x := ⟨(x.1 - 1) / (x.1 + 1), mem_ball_of_pos x.2⟩
  invFun y := ⟨(1 + y.1) / (1 - y.1), pos_of_mem_ball y.2⟩
  left_inv x := by
    apply Subtype.ext
    have hden : x.1 + 1 ≠ 0 := ne_of_gt (by linarith [show (0 : ℝ) < x.1 from x.2])
    have h1 : 1 + (x.1 - 1) / (x.1 + 1) = (2 * x.1) / (x.1 + 1) := by
      rw [eq_div_iff hden, add_mul, one_mul, div_mul_cancel₀ _ hden]
      ring
    have h2 : 1 - (x.1 - 1) / (x.1 + 1) = 2 / (x.1 + 1) := by
      rw [eq_div_iff hden, sub_mul, one_mul, div_mul_cancel₀ _ hden]
      ring
    change (1 + (x.1 - 1) / (x.1 + 1)) / (1 - (x.1 - 1) / (x.1 + 1)) = x.1
    rw [h1, h2, div_div_div_cancel_right₀ hden]
    ring
  right_inv y := by
    apply Subtype.ext
    have hy : -1 < y.1 ∧ y.1 < 1 := by
      have := y.2
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at this
    have hden : 1 - y.1 ≠ 0 := ne_of_gt (by linarith)
    have h1 : (1 + y.1) / (1 - y.1) - 1 = (2 * y.1) / (1 - y.1) := by
      rw [eq_div_iff hden, sub_mul, one_mul, div_mul_cancel₀ _ hden]
      ring
    have h2 : (1 + y.1) / (1 - y.1) + 1 = 2 / (1 - y.1) := by
      rw [eq_div_iff hden, add_mul, one_mul, div_mul_cancel₀ _ hden]
      ring
    change ((1 + y.1) / (1 - y.1) - 1) / ((1 + y.1) / (1 - y.1) + 1) = y.1
    rw [h1, h2, div_div_div_cancel_right₀ hden]
    ring
  continuous_toFun :=
    Continuous.subtype_mk
      ((continuous_subtype_val.sub continuous_const).div
        (continuous_subtype_val.add continuous_const)
        fun x => ne_of_gt (by show (0 : ℝ) < x.1 + 1; linarith [show (0 : ℝ) < x.1 from x.2]))
      _
  continuous_invFun :=
    Continuous.subtype_mk
      ((continuous_const.add continuous_subtype_val).div
        (continuous_const.sub continuous_subtype_val)
        fun y => by
          have hy := y.2
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy
          exact ne_of_gt (by show (0 : ℝ) < 1 - y.1; linarith))
      _

private lemma not_biLipschitz :
    ¬ ∃ (f : U → Metric.ball (0 : ℝ) 1) (K : ℝ), 0 < K ∧ Function.Surjective f ∧
      ∀ x y, dist x y ≤ K * dist (f x) (f y) ∧ dist (f x) (f y) ≤ K * dist x y := by
  rintro ⟨f, K, hK, _, hlip⟩
  let x : U := ⟨1, by show (0 : ℝ) < 1; positivity⟩
  let y : U := ⟨2 * K + 2, by show (0 : ℝ) < 2 * K + 2; linarith⟩
  have hxy : dist x y = 2 * K + 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(1 : ℝ) - (2 * K + 2)| = 2 * K + 1
    rw [show (1 : ℝ) - (2 * K + 2) = -(2 * K + 1) by ring, abs_neg, abs_of_pos (by linarith)]
  have hfx : dist (f x).1 (0 : ℝ) < 1 := Metric.mem_ball.mp (f x).2
  have hfy : dist (f y).1 (0 : ℝ) < 1 := Metric.mem_ball.mp (f y).2
  have hdiam : dist (f x) (f y) < 2 := by
    rw [Subtype.dist_eq]
    have htri := dist_triangle (f x).1 (0 : ℝ) (f y).1
    rw [dist_comm (0 : ℝ) (f y).1] at htri
    linarith
  have hbound := (hlip x y).1
  nlinarith

end OMA.P_mo_207466

theorem OMA.solution : type_of% @OMA.S_mo_207466.main :=
  ⟨OMA.P_mo_207466.U, id, contDiff_id, rfl,
    fun _ _ => by rw [deriv_id]; exact one_ne_zero,
    ⟨OMA.P_mo_207466.homeo⟩, OMA.P_mo_207466.not_biLipschitz⟩
