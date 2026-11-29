import OMAStatements.S_mo_203155

/-!
# Proof of MO 203155

For each natural number `n`, the paired composition `f (2 * n + 2) ∘ f (2 * n + 1)` is
`K`-Lipschitz because `f (2 * n + 2)` is `L (2 * n + 2)`-Lipschitz, `f (2 * n + 1)` is
`L (2 * n + 1)`-Lipschitz, and `L (2 * n + 2) * L (2 * n + 1) ≤ K`. A family of maps with
a common Lipschitz constant `K` is uniformly equicontinuous: given `ε > 0`, choosing
`δ = ε / (K + 1) > 0` gives `dist (g n x) (g n y) ≤ K * dist x y ≤ K * δ < (K + 1) * δ = ε`
whenever `dist x y < δ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203155.main := by
  intro X _ _ f L K hL hK
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  refine ⟨ε / ((K : ℝ) + 1), by positivity, fun x y hxy n => ?_⟩
  have hcomp : LipschitzWith K (fun z => f (2 * n + 2) (f (2 * n + 1) z)) :=
    ((hL (2 * n + 2)).comp (hL (2 * n + 1))).weaken (hK n)
  have hdist : dist (f (2 * n + 2) (f (2 * n + 1) x)) (f (2 * n + 2) (f (2 * n + 1) y)) ≤
      (K : ℝ) * dist x y := hcomp.dist_le_mul x y
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  calc dist (f (2 * n + 2) (f (2 * n + 1) x)) (f (2 * n + 2) (f (2 * n + 1) y))
      ≤ (K : ℝ) * dist x y := hdist
    _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1)) := by gcongr
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := by
        gcongr
        linarith
    _ = ε := by field_simp
