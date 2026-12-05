import OMAStatements.S_mo_478017

namespace OMA.P_mo_478017

open OMA.S_mo_478017 MeasureTheory Matrix

theorem solution : ∀ {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m n r : ℕ)
    (P : Ω → Matrix (Fin r) (Fin m) 𝕜) (D : Ω → Matrix (Fin n) (Fin n) 𝕜)
    (x : Ω → Matrix (Fin r) (Fin 1) 𝕜)
    (_ : ∀ i j, Measurable (fun ω => P ω i j)) (_ : ∀ i j, Measurable (fun ω => D ω i j))
    (_ : ∀ i j, Measurable (fun ω => x ω i j))
    (_ : ∀ i j, Integrable (fun ω => ((P ω).transpose * x ω) i j) μ)
    (_ : ∀ i j, Integrable (fun ω => D ω i j) μ)
    (_ : meanM μ D = 0) (_ : ∀ᵐ ω ∂μ, (D ω).transpose = D ω),
    ∃ (C : Matrix (Fin m) (Fin n) 𝕜) (v : Matrix (Fin n) (Fin 1) 𝕜),
      C * v * v.transpose - meanM μ (fun ω => (P ω).transpose * x ω) * v.transpose -
        meanM μ (fun ω => (P ω).transpose * x ω * v.transpose * D ω) = 0 ∧
      C.transpose * C * v - C.transpose * meanM μ (fun ω => (P ω).transpose * x ω) -
        meanM μ (fun ω => D ω * C.transpose * (P ω).transpose * x ω) = 0 := by
  intro Ω 𝕜 _ _ _ _ μ _ m n r P D x _ _ _ _ _ _ _
  refine ⟨0, 0, ?_, ?_⟩
  · ext i j
    simp [meanM]
  · ext i j
    simp [meanM]

end OMA.P_mo_478017

theorem OMA.solution : type_of% @OMA.S_mo_478017.main := @OMA.P_mo_478017.solution
