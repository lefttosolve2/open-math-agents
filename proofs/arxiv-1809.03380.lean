import OMAStatements.S_arxiv_1809_03380
import Mathlib

/-!
Multiplication by a fixed matrix is a continuous linear map, so it commutes with the integral of
an integrable function. Hence `Y` has mean `A (μ₀ - μ₀) + D 0 = 0`, `U` has mean `V`, and `X` has
mean `A μ₀ + B V`. Subtracting, `X - E X = A (x₀ - μ₀) + D W + B K Y = (1 + B K) Y`.
-/

open MeasureTheory Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03380.main := by
  intro Ω _ P _ n m r s A B D K x₀ W μ₀ V hx hw hμ hW Y U X
  have hint : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (f : Ω → Fin q → ℝ), Integrable f P →
      Integrable (fun ω => M *ᵥ f ω) P ∧ (∫ ω, M *ᵥ f ω ∂P) = M *ᵥ (∫ ω, f ω ∂P) := by
    intro p q M f hf
    exact ⟨(LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).integrable_comp hf,
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).integral_comp_comm hf⟩
  have hsub : Integrable (fun ω => x₀ ω - μ₀) P := hx.sub (integrable_const μ₀)
  have hA1 : Integrable (fun ω => A *ᵥ (x₀ ω - μ₀)) P := (hint A _ hsub).1
  have hD : Integrable (fun ω => D *ᵥ W ω) P := (hint D W hw).1
  have hYint : Integrable (fun ω => Y ω) P := hA1.add hD
  have hYmean : ∫ ω, Y ω ∂P = 0 := by
    show ∫ ω, (A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω) ∂P = 0
    rw [integral_add hA1 hD, (hint A _ hsub).2, (hint D W hw).2,
      integral_sub hx (integrable_const μ₀), hμ, hW, integral_const]
    simp
  have hKY : Integrable (fun ω => K *ᵥ Y ω) P := (hint K (fun ω => Y ω) hYint).1
  have hUint : Integrable (fun ω => U ω) P := (integrable_const V).add hKY
  have hUmean : ∫ ω, U ω ∂P = V := by
    show ∫ ω, (V + K *ᵥ Y ω) ∂P = V
    rw [integral_add (integrable_const V) hKY, (hint K (fun ω => Y ω) hYint).2, hYmean,
      integral_const]
    simp
  have hAx : Integrable (fun ω => A *ᵥ x₀ ω) P := (hint A x₀ hx).1
  have hBU : Integrable (fun ω => B *ᵥ U ω) P := (hint B (fun ω => U ω) hUint).1
  have hAB : Integrable (fun ω => A *ᵥ x₀ ω + B *ᵥ U ω) P := hAx.add hBU
  have hXmean : ∫ ω, X ω ∂P = A *ᵥ μ₀ + B *ᵥ V := by
    show ∫ ω, (A *ᵥ x₀ ω + B *ᵥ U ω + D *ᵥ W ω) ∂P = A *ᵥ μ₀ + B *ᵥ V
    rw [integral_add hAB hD, integral_add hAx hBU, (hint A x₀ hx).2,
      (hint B (fun ω => U ω) hUint).2, (hint D W hw).2, hμ, hUmean, hW]
    simp
  refine ⟨hXmean, fun ω => ?_⟩
  rw [hXmean]
  show A *ᵥ x₀ ω + B *ᵥ (V + K *ᵥ Y ω) + D *ᵥ W ω - (A *ᵥ μ₀ + B *ᵥ V) = (1 + B * K) *ᵥ Y ω
  have hY : Y ω = A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω := rfl
  rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, hY,
    Matrix.mulVec_sub]
  abel
