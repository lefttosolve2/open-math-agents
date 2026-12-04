import OMAStatements.S_arxiv_1809_03380
import Mathlib

/-!
Closed-loop mean and fluctuation of a linear system with affine feedback.

`X = A x₀ + B (V + K Y) + D W` with `Y = A (x₀ - μ₀) + D W`. Since `E x₀ = μ₀` and `E W = 0`,
we get `E Y = 0`, hence `E X = A μ₀ + B V`. Then
`X - E X = A (x₀ - μ₀) + D W + B K Y = Y + B K Y = (1 + B K) Y`.
Expectations commute with the (continuous linear) maps `v ↦ M *ᵥ v`.
-/

open MeasureTheory Matrix

/-- The integral of `M *ᵥ f` is `M *ᵥ ∫ f`. -/
lemma integral_mulVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) (f : Ω → Fin b → ℝ) (hf : Integrable f P) :
    ∫ ω, M *ᵥ f ω ∂P = M *ᵥ ∫ ω, f ω ∂P := by
  have := (Matrix.mulVecLin M).toContinuousLinearMap.integral_comp_comm hf
  simpa using this

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03380.main := by
  intro Ω _ P _ n m r s A B D K x₀ W μ₀ V hx hw hμ hW
  intro Y U X
  have hxμ : Integrable (fun ω => x₀ ω - μ₀) P := hx.sub (integrable_const μ₀)
  have hAY : Integrable (fun ω => A *ᵥ (x₀ ω - μ₀)) P :=
    (Matrix.mulVecLin A).toContinuousLinearMap.integrable_comp hxμ
  have hDW : Integrable (fun ω => D *ᵥ W ω) P :=
    (Matrix.mulVecLin D).toContinuousLinearMap.integrable_comp hw
  have hY : Integrable Y P := hAY.add hDW
  -- `E Y = 0`.
  have hEY : ∫ ω, Y ω ∂P = 0 := by
    show ∫ ω, (A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω) ∂P = 0
    rw [integral_add hAY hDW, integral_mulVec A _ hxμ, integral_mulVec D _ hw,
      integral_sub hx (integrable_const μ₀), hμ, hW]
    simp
  -- `X = A μ₀ + B V + (1 + B K) Y` pointwise.
  have hXY : ∀ ω, X ω = (A *ᵥ μ₀ + B *ᵥ V) + (1 + B * K) *ᵥ Y ω := by
    intro ω
    simp only [X, U, Y, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
    abel
  have hEX : ∫ ω, X ω ∂P = A *ᵥ μ₀ + B *ᵥ V := by
    have hKY : Integrable (fun ω => ((1 : Matrix (Fin n) (Fin n) ℝ) + B * K) *ᵥ Y ω) P :=
      (Matrix.mulVecLin ((1 : Matrix (Fin n) (Fin n) ℝ) + B * K)).toContinuousLinearMap.integrable_comp hY
    rw [show X = fun ω => (A *ᵥ μ₀ + B *ᵥ V) + (1 + B * K) *ᵥ Y ω from funext hXY,
      integral_add (integrable_const _) hKY, integral_mulVec _ _ hY, hEY]
    simp
  refine ⟨hEX, fun ω => ?_⟩
  rw [hEX, hXY ω]; abel
