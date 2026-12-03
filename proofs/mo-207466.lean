import OMAStatements.S_mo_207466

namespace OMA.X_mo_207466

theorem X_main :
    ∃ (U : Set ℝ) (g : ℝ → ℝ),
      ContDiff ℝ 1 g ∧ U = {x | 0 < g x} ∧ (∀ x, g x = 0 → deriv g x ≠ 0) ∧
      Nonempty (U ≃ₜ Metric.ball (0 : ℝ) 1) ∧
      ¬ ∃ (f : U → Metric.ball (0 : ℝ) 1) (K : ℝ), 0 < K ∧ Function.Surjective f ∧
        ∀ x y, dist x y ≤ K * dist (f x) (f y) ∧ dist (f x) (f y) ≤ K * dist x y := by
  refine ⟨Set.univ, fun _ => 1, contDiff_const, ?_, ?_, ?_, ?_⟩
  · ext x; simp
  · intro x h; norm_num at h
  · have hb : Set.Ioo (-1 : ℝ) 1 = Metric.ball (0 : ℝ) 1 := by
      rw [Real.ball_eq_Ioo]; norm_num
    exact ⟨((Homeomorph.Set.univ ℝ).trans (orderIsoIooNegOneOne ℝ).toHomeomorph).trans
      (Homeomorph.setCongr hb)⟩
  · rintro ⟨f, K, hK, -, hf⟩
    let x : (Set.univ : Set ℝ) := ⟨0, trivial⟩
    let y : (Set.univ : Set ℝ) := ⟨2 * K, trivial⟩
    have h1 := (hf x y).1
    have hxy : dist x y = 2 * K := by
      rw [Subtype.dist_eq]
      simp only [x, y, Real.dist_eq, zero_sub, abs_neg]
      exact abs_of_pos (by linarith)
    have hfx := (f x).2
    have hfy := (f y).2
    rw [Metric.mem_ball] at hfx hfy
    have h2 : dist (f x) (f y) < 2 := by
      rw [Subtype.dist_eq]
      calc dist (f x : ℝ) (f y) ≤ dist (f x : ℝ) 0 + dist (0 : ℝ) (f y) := dist_triangle _ _ _
        _ < 1 + 1 := by rw [dist_comm (0 : ℝ)]; exact add_lt_add hfx hfy
        _ = 2 := by norm_num
    rw [hxy] at h1
    nlinarith

end OMA.X_mo_207466

theorem OMA.solution : type_of% @OMA.S_mo_207466.main := OMA.X_mo_207466.X_main
