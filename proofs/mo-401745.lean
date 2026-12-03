import OMAStatements.S_mo_401745

open MeasureTheory
open OMA.S_mo_401745

private theorem moment_synthesis {m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hc : ∀ i, Continuous (φ i))
    (ho : ∀ i j, moment (φ i) (φ j) = if i = j then 1 else 0)
    (a : Fin m → ℝ) (i : Fin m) :
    moment (φ i) (synthesis φ a) = a i := by
  calc
    moment (φ i) (synthesis φ a) =
        ∫ y in (0 : ℝ)..1, ∑ j : Fin m, a j * (φ i y * φ j y) := by
      unfold moment synthesis
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j : Fin m, a j * moment (φ i) (φ j) := by
      rw [intervalIntegral.integral_finsetSum]
      · simp only [moment, intervalIntegral.integral_const_mul]
      · intro j _
        exact (continuous_const.mul ((hc i).mul (hc j))).intervalIntegrable _ _
    _ = a i := by
      simp [ho, mul_ite]

theorem OMA.solution : type_of% @OMA.S_mo_401745.main := by
  intro m φ ev hc hp ho
  have on_span (t : ℝ) (a : Fin m → ℝ) :
      transform φ ev t (synthesis φ a) =
        synthesis φ (fun i => ev i ^ t * a i) := by
    simp only [transform, moment_synthesis hc ho]
  refine ⟨?_, ?_, on_span, ?_⟩
  · intro t f hf x
    calc
      transform φ ev t f x =
          ∑ i : Fin m, (ev i ^ t * φ i x) * moment (φ i) f := by
        unfold transform synthesis
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∫ y in (0 : ℝ)..1, ∑ i : Fin m,
          (ev i ^ t * φ i x) * (φ i y * f y) := by
        rw [intervalIntegral.integral_finsetSum]
        · simp only [moment, intervalIntegral.integral_const_mul]
        · intro i _
          exact (continuous_const.mul ((hc i).mul hf)).intervalIntegrable _ _
      _ = ∫ y in (0 : ℝ)..1, kernel φ ev t x y * f y := by
        apply intervalIntegral.integral_congr
        intro y _
        unfold kernel
        dsimp only
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
  · intro s t f
    change transform φ ev s (synthesis φ _) = _
    rw [on_span]
    unfold transform
    congr 1
    funext i
    rw [Real.rpow_add (hp i)]
    ring
  · intro a
    rw [on_span]
    simp
