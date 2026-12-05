import OMAStatements.S_arxiv_1809_03380

open MeasureTheory Matrix

lemma OMA.int_mulVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) (f : Ω → Fin b → ℝ) (hf : Integrable f P) :
    (∫ ω, M *ᵥ f ω ∂P) = M *ᵥ ∫ ω, f ω ∂P := by
  have := ContinuousLinearMap.integral_comp_comm (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)) hf
  simpa using this

lemma OMA.int_mulVec_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) (f : Ω → Fin b → ℝ) (hf : Integrable f P) :
    Integrable (fun ω => M *ᵥ f ω) P :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).integrable_comp hf

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03380.main := by
  intro Ω _ P _ n m r s A B D K x₀ W μ₀ V hx hw hμ hW Y U X
  have hY : Integrable Y P :=
    (OMA.int_mulVec_int P A _ (hx.sub (integrable_const μ₀))).add (OMA.int_mulVec_int P D _ hw)
  have h1 : Integrable (fun ω => x₀ ω - μ₀) P := hx.sub (integrable_const μ₀)
  have hYi : (∫ ω, Y ω ∂P) = 0 := by
    show (∫ ω, (A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω) ∂P) = 0
    rw [integral_add (OMA.int_mulVec_int P A _ h1) (OMA.int_mulVec_int P D _ hw),
      OMA.int_mulVec P A _ h1, OMA.int_mulVec P D _ hw,
      integral_sub hx (integrable_const μ₀), hμ, hW]
    simp
  have hXe : ∀ ω, X ω = (A *ᵥ μ₀ + B *ᵥ V) + (1 + B * K) *ᵥ Y ω := by
    intro ω
    simp only [X, U, Y, add_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]
    abel
  have hXi : (∫ ω, X ω ∂P) = A *ᵥ μ₀ + B *ᵥ V := by
    simp_rw [hXe]
    rw [integral_add (integrable_const _) (OMA.int_mulVec_int P _ _ hY), OMA.int_mulVec P _ _ hY, hYi]
    simp
  refine ⟨hXi, fun ω => ?_⟩
  rw [hXi, hXe ω]
  abel
