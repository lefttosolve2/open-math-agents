import OMAStatements.S_arxiv_1809_03380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03380.main := by
  intro Ω _ P _ n m r s A B D K x₀ W μ₀ V hx hw hμ hW Y U X
  have hI : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (φ : Ω → Fin b → ℝ),
      MeasureTheory.Integrable φ P →
      (∫ ω, M.mulVec (φ ω) ∂P) = M.mulVec (∫ ω, φ ω ∂P) :=
    fun M φ hφ => ((Matrix.mulVecLin M).toContinuousLinearMap).integral_comp_comm hφ
  have hInt : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (φ : Ω → Fin b → ℝ),
      MeasureTheory.Integrable φ P →
      MeasureTheory.Integrable (fun ω => M.mulVec (φ ω)) P :=
    fun M φ hφ => ((Matrix.mulVecLin M).toContinuousLinearMap).integrable_comp hφ
  have hc : MeasureTheory.Integrable (fun ω => x₀ ω - μ₀) P :=
    hx.sub (MeasureTheory.integrable_const μ₀)
  have hc0 : (∫ ω, (x₀ ω - μ₀) ∂P) = 0 := by
    rw [MeasureTheory.integral_sub hx (MeasureTheory.integrable_const μ₀), hμ]
    simp
  have hY : MeasureTheory.Integrable Y P := (hInt A _ hc).add (hInt D W hw)
  have hY0 : (∫ ω, Y ω ∂P) = 0 := by
    show (∫ ω, (A.mulVec (x₀ ω - μ₀) + D.mulVec (W ω)) ∂P) = 0
    rw [MeasureTheory.integral_add (hInt A _ hc) (hInt D W hw), hI A _ hc, hI D W hw, hc0, hW]
    simp
  have hU : MeasureTheory.Integrable U P :=
    (MeasureTheory.integrable_const V).add (hInt K Y hY)
  have hU0 : (∫ ω, U ω ∂P) = V := by
    show (∫ ω, (V + K.mulVec (Y ω)) ∂P) = V
    rw [MeasureTheory.integral_add (MeasureTheory.integrable_const V) (hInt K Y hY),
      hI K Y hY, hY0]
    simp
  have hX : (∫ ω, X ω ∂P) = A.mulVec μ₀ + B.mulVec V := by
    show (∫ ω, (A.mulVec (x₀ ω) + B.mulVec (U ω) + D.mulVec (W ω)) ∂P) = _
    have hAB : MeasureTheory.Integrable (fun ω => A.mulVec (x₀ ω) + B.mulVec (U ω)) P :=
      (hInt A x₀ hx).add (hInt B U hU)
    rw [MeasureTheory.integral_add hAB (hInt D W hw),
      MeasureTheory.integral_add (hInt A x₀ hx) (hInt B U hU), hI A x₀ hx, hI B U hU,
      hI D W hw, hμ, hU0, hW]
    simp
  refine ⟨hX, fun ω => ?_⟩
  rw [hX]
  show A.mulVec (x₀ ω) + B.mulVec (V + K.mulVec (A.mulVec (x₀ ω - μ₀) + D.mulVec (W ω)))
      + D.mulVec (W ω) - (A.mulVec μ₀ + B.mulVec V)
    = (1 + B * K).mulVec (A.mulVec (x₀ ω - μ₀) + D.mulVec (W ω))
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec]
  abel
