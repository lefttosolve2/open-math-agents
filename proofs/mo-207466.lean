import OMAStatements.S_mo_207466

/-!
# Proof for `mo-207466`

We take the unbounded half-line `U = (0, ∞) = {x : ℝ | 0 < x}` defined by the `C¹` function
`g x = x` (with `deriv g x = 1 ≠ 0` everywhere). The rational map `x ↦ (x - 1) / (x + 1)` gives a
homeomorphism `U ≃ₜ Metric.ball (0 : ℝ) 1`, whereas no surjective map `f : U → Metric.ball 0 1`
can be bi-Lipschitz because `dist (f x) (f y) < 2` while `U` is unbounded.
-/

namespace OMA.P_mo_207466

theorem solution_proof : type_of% @OMA.S_mo_207466.main := by
  refine ⟨Set.Ioi (0 : ℝ), id, contDiff_id, rfl, ?_, ?_, ?_⟩
  · intro x _
    simp
  · refine ⟨{
      toFun := fun x => ⟨(x.1 - 1) / (x.1 + 1), by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div]
        have hx : 0 < x.1 := x.2
        rw [abs_of_pos (add_pos hx zero_lt_one), div_lt_one (add_pos hx zero_lt_one), abs_lt]
        exact ⟨by linarith, by linarith⟩⟩
      invFun := fun y => ⟨(1 + y.1) / (1 - y.1), by
        have hy : |y.1| < 1 := by
          rw [← Real.norm_eq_abs, ← dist_zero_right, ← Metric.mem_ball]
          exact y.2
        have hyb := abs_lt.mp hy
        exact Set.mem_Ioi.mpr (div_pos (by linarith [hyb.1]) (by linarith [hyb.2]))⟩
      left_inv := fun x => by
        ext
        have hx : x.1 + 1 ≠ 0 := (add_pos x.2 zero_lt_one).ne'
        have hden : 1 - (x.1 - 1) / (x.1 + 1) ≠ 0 := by
          have : 1 - (x.1 - 1) / (x.1 + 1) = 2 / (x.1 + 1) := by
            field_simp [hx]
            ring
          rw [this]
          positivity
        field_simp [hx, hden]
        ring
      right_inv := fun y => by
        ext
        have hy : |y.1| < 1 := by
          rw [← Real.norm_eq_abs, ← dist_zero_right, ← Metric.mem_ball]
          exact y.2
        have hy1 : 1 - y.1 ≠ 0 := by linarith [(abs_lt.mp hy).2]
        have hden : (1 + y.1) / (1 - y.1) + 1 ≠ 0 := by
          have : (1 + y.1) / (1 - y.1) + 1 = 2 / (1 - y.1) := by
            field_simp [hy1]
            ring
          rw [this]
          have : 0 < 1 - y.1 := by linarith [(abs_lt.mp hy).2]
          positivity
        field_simp [hy1, hden]
        ring
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.sub continuous_const).div
          (continuous_subtype_val.add continuous_const)
          fun x => (add_pos x.2 zero_lt_one).ne'
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine (continuous_const.add continuous_subtype_val).div
          (continuous_const.sub continuous_subtype_val) fun y => ?_
        have hy : |y.1| < 1 := by
          rw [← Real.norm_eq_abs, ← dist_zero_right, ← Metric.mem_ball]
          exact y.2
        linarith [(abs_lt.mp hy).2]
    }⟩
  · rintro ⟨f, K, hK, _, hlip⟩
    let x : Set.Ioi (0 : ℝ) := ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
    let y : Set.Ioi (0 : ℝ) := ⟨2 * K + 2, Set.mem_Ioi.mpr (by positivity)⟩
    have hxy := (hlip x y).1
    have hdist_xy : dist x y = 2 * K + 1 := by
      change |(1 : ℝ) - (2 * K + 2)| = 2 * K + 1
      rw [show (1 : ℝ) - (2 * K + 2) = -(2 * K + 1) by ring, abs_neg,
        abs_of_pos (by positivity)]
    have hdist_f : dist (f x) (f y) < 2 := by
      have hx_b : dist (f x).1 0 < 1 := Metric.mem_ball.mp (f x).2
      have hy_b : dist (f y).1 0 < 1 := Metric.mem_ball.mp (f y).2
      calc
        dist (f x) (f y) = dist (f x).1 (f y).1 := rfl
        _ ≤ dist (f x).1 0 + dist 0 (f y).1 := dist_triangle _ _ _
        _ < 1 + 1 := add_lt_add hx_b (by simpa [dist_comm] using hy_b)
        _ = 2 := by norm_num
    have hle : 2 * K + 1 ≤ K * 2 := by
      calc
        2 * K + 1 = dist x y := hdist_xy.symm
        _ ≤ K * dist (f x) (f y) := hxy
        _ ≤ K * 2 := mul_le_mul_of_nonneg_left hdist_f.le hK.le
    linarith

end OMA.P_mo_207466

theorem OMA.solution : type_of% @OMA.S_mo_207466.main :=
  OMA.P_mo_207466.solution_proof
