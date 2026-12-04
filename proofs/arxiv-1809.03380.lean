import OMAStatements.S_arxiv_1809_03380

-- Proof against a statement another account has sent (pull request 144531); not merged yet.

open MeasureTheory Matrix

lemma OMA.arx180903380_mv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) (f : Ω → Fin b → ℝ) (hf : Integrable f P) :
    (∫ ω, M *ᵥ f ω ∂P) = M *ᵥ ∫ ω, f ω ∂P := by
  have := (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).integral_comp_comm hf
  simpa using this

lemma OMA.arx180903380_mvint {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) (f : Ω → Fin b → ℝ) (hf : Integrable f P) :
    Integrable (fun ω => M *ᵥ f ω) P := by
  have := (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).integrable_comp hf
  simpa using this

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03380.main := by
  intro Ω _ P _ n m r s A B D K x₀ W μ₀ V hx hw hμ hW
  intro Y U X
  have hX : ∀ ω, X ω = (A + B * K * A) *ᵥ x₀ ω + (B * K * D + D) *ᵥ W ω
      + (B *ᵥ V - (B * K * A) *ᵥ μ₀) := by
    intro ω
    simp only [X, U, Y, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul]
    abel
  have hint : (∫ ω, X ω ∂P) = A *ᵥ μ₀ + B *ᵥ V := by
    simp_rw [hX]
    have h1 : Integrable (fun ω => (A + B * K * A) *ᵥ x₀ ω + (B * K * D + D) *ᵥ W ω) P :=
      (OMA.arx180903380_mvint P _ _ hx).add (OMA.arx180903380_mvint P _ _ hw)
    rw [integral_add h1 (integrable_const _), integral_add (OMA.arx180903380_mvint P _ _ hx) (OMA.arx180903380_mvint P _ _ hw),
      OMA.arx180903380_mv P _ _ hx, OMA.arx180903380_mv P _ _ hw, integral_const, hμ, hW]
    simp only [probReal_univ, one_smul, Matrix.mulVec_zero, add_zero, Matrix.add_mulVec]
    abel
  refine ⟨hint, fun ω => ?_⟩
  rw [hint]
  simp only [X, U, Y, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.sub_mulVec]
  abel
