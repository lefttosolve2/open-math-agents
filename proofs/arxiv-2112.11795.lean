-- Adapted from lefttosolve2/open-math-agents#88668 (Apache-2.0); modified.
import OMAStatements.S_arxiv_2112_11795

open OMA.S_arxiv_2112_11795

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11795.main := by
  intro X _ _ _ S Y hS
  let Fix (T : X →L[ℝ] X) := ∀ y ∈ Y, T y = y
  have fix_convex : Convex ℝ {T : X →L[ℝ] X | Fix T} := by
    intro P hP Q hQ a b _ _ hab y hy
    change a • P y + b • Q y = y
    rw [hP y hy, hQ y hy, ← add_smul, hab, one_smul]
  have hback : convexHull ℝ (stabilizer S Y) ⊆ stabilizer (convexHull ℝ S) Y := by
    apply convexHull_min
    · exact fun T hT => ⟨subset_convexHull ℝ S hT.1, hT.2⟩
    · exact (convex_convexHull ℝ S).inter fix_convex
  let C : Set (X →L[ℝ] X) :=
    {T | (∀ x, ‖T x‖ ≤ ‖x‖) ∧ (Fix T → T ∈ convexHull ℝ (stabilizer S Y))}
  have hC : Convex ℝ C := by
    intro P hP Q hQ a b ha hb hab
    change (∀ x, ‖(a • P + b • Q) x‖ ≤ ‖x‖) ∧
      (Fix (a • P + b • Q) → a • P + b • Q ∈ convexHull ℝ (stabilizer S Y))
    refine ⟨?_, ?_⟩
    · intro x
      change ‖a • P x + b • Q x‖ ≤ ‖x‖
      calc
        _ ≤ ‖a • P x‖ + ‖b • Q x‖ := norm_add_le _ _
        _ = a * ‖P x‖ + b * ‖Q x‖ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg, ha, hb]
        _ ≤ a * ‖x‖ + b * ‖x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (hP.1 x) ha)
            (mul_le_mul_of_nonneg_left (hQ.1 x) hb)
        _ = _ := by rw [← add_mul, hab, one_mul]
    · intro h
      by_cases hza : a = 0
      · have hqb : b = 1 := by linarith
        simpa [hza, hqb] using hQ.2 (by simpa [hza, hqb] using h)
      by_cases hzb : b = 0
      · have hpa : a = 1 := by linarith
        simpa [hpa, hzb] using hP.2 (by simpa [hpa, hzb] using h)
      have heq (y : X) (hy : y ∈ Y) : P y = y ∧ Q y = y := by
        have hfix : a • P y + b • Q y = y := h y hy
        have hpq : P y = Q y := by
          by_contra hne
          have hlt := norm_combo_lt_of_ne (hP.1 y) (hQ.1 y) hne
            (lt_of_le_of_ne ha (Ne.symm hza)) (lt_of_le_of_ne hb (Ne.symm hzb)) hab
          rw [hfix] at hlt
          exact (lt_irrefl _ hlt)
        rw [hpq, ← add_smul, hab, one_smul] at hfix
        exact ⟨hpq.trans hfix, hfix⟩
      exact (convex_convexHull ℝ _)
        (hP.2 (fun y hy => (heq y hy).1)) (hQ.2 (fun y hy => (heq y hy).2)) ha hb hab
  have hsubset : S ⊆ C := fun T hT =>
    ⟨hS T hT, fun hFix => subset_convexHull ℝ _ ⟨hT, hFix⟩⟩
  have hstab : stabilizer (convexHull ℝ S) Y = convexHull ℝ (stabilizer S Y) :=
    Set.Subset.antisymm (fun T hT => (convexHull_min hsubset hC hT.1).2 hT.2) hback
  refine ⟨hstab, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx T hT
    rw [hstab] at hT
    let ev : (X →L[ℝ] X) →ₗ[ℝ] X := ContinuousLinearMap.apply ℝ X x
    have he : ev T ∈ convexHull ℝ (ev '' stabilizer S Y) := by
      rw [← ev.image_convexHull]
      exact ⟨T, hT, rfl⟩
    have hs : ev '' stabilizer S Y ⊆ {x} := by
      rintro _ ⟨Q, hQ, rfl⟩
      exact hx Q hQ
    exact (convexHull_min hs (convex_singleton x)) he
  · exact fun x hx T hT => hx T ⟨subset_convexHull ℝ S hT.1, hT.2⟩
