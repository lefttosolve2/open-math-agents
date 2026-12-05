import OMAStatements.S_arxiv_2609_28498
import Mathlib

theorem OMA.aux_fderiv (x y : ℝ → (Fin 4 → ℝ)) (r s ρ a : ℝ) (t u : Fin 4 → ℝ)
    (hx : HasDerivAt x t s) (hy : HasDerivAt y u a) :
    ∃ D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt (fun p : Fin 4 → ℝ => p 0 • x (p 1) - p 2 • y (p 3)) D ![r, s, ρ, a] ∧
      ∀ v : Fin 4 → ℝ, D v = v 0 • x s + (r * v 1) • t - (v 2 • y a + (ρ * v 3) • u) := by
  have h0 : HasFDerivAt (fun p : Fin 4 → ℝ => p 0) _ ![r, s, ρ, a] :=
    hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) (![r, s, ρ, a] : Fin 4 → ℝ)
  have h1 : HasFDerivAt (fun p : Fin 4 → ℝ => p 1) _ ![r, s, ρ, a] :=
    hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) (![r, s, ρ, a] : Fin 4 → ℝ)
  have h2 : HasFDerivAt (fun p : Fin 4 → ℝ => p 2) _ ![r, s, ρ, a] :=
    hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) (![r, s, ρ, a] : Fin 4 → ℝ)
  have h3 : HasFDerivAt (fun p : Fin 4 → ℝ => p 3) _ ![r, s, ρ, a] :=
    hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) (![r, s, ρ, a] : Fin 4 → ℝ)
  have hx' : HasFDerivAt x (ContinuousLinearMap.toSpanSingleton ℝ t)
      ((fun p : Fin 4 → ℝ => p 1) ![r, s, ρ, a]) := by
    simpa using hx.hasFDerivAt
  have hy' : HasFDerivAt y (ContinuousLinearMap.toSpanSingleton ℝ u)
      ((fun p : Fin 4 → ℝ => p 3) ![r, s, ρ, a]) := by
    simpa using hy.hasFDerivAt
  have hxc : HasFDerivAt (fun p : Fin 4 → ℝ => x (p 1)) _ ![r, s, ρ, a] :=
    HasFDerivAt.comp (![r, s, ρ, a] : Fin 4 → ℝ) hx' h1
  have hyc : HasFDerivAt (fun p : Fin 4 → ℝ => y (p 3)) _ ![r, s, ρ, a] :=
    HasFDerivAt.comp (![r, s, ρ, a] : Fin 4 → ℝ) hy' h3
  refine ⟨_, (h0.smul hxc).sub (h2.smul hyc), ?_⟩
  intro v
  simp [ContinuousLinearMap.toSpanSingleton_apply, mul_smul]
  abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28498.main := by
  intro x y r s ρ a t u hr hρ hx hy _ _ _ _
  obtain ⟨D, hD, hDv⟩ := OMA.aux_fderiv x y r s ρ a t u hx hy
  unfold OMA.S_arxiv_2609_28498.jacobian
  rw [hD.fderiv]
  have hM : (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)))
      D.toLinearMap =
      (Matrix.of ![x s, t, y a, u]).transpose * Matrix.diagonal ![1, r, -1, -ρ] := by
    ext i j
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_apply, Matrix.mul_diagonal]
    simp only [ContinuousLinearMap.coe_coe, hDv]
    fin_cases j <;> simp [mul_comm]
  rw [hM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpos : 0 < r * ρ := mul_pos hr hρ
  have e : (Matrix.of ![x s, t, y a, u]).det * (1 * r * -1 * -ρ) =
      r * ρ * (Matrix.of ![x s, t, y a, u]).det := by ring
  rw [e, abs_mul, abs_of_pos hpos]
