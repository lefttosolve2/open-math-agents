import OMAStatements.S_mo_402314

-- Reduction mo-402314.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_402314_R1

open OMA.S_mo_402314

def H1 : Prop := (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : H →L[ℝ] H), IsCompactOperator T → T.IsPositive →
        ∃! lam : ℕ → ℝ, IsOrderedPosEigenvalues T lam)

def H2 : Prop := (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : H →L[ℝ] H), IsCompactOperator T → T.IsPositive →
        ∀ k : ℕ, (∃ e : Fin k → H, Orthonormal ℝ e) →
          kyFanTopEigSum T k =
            ⨆ e : {e : Fin k → H // Orthonormal ℝ e}, ∑ i : Fin k, inner ℝ (T (e.1 i)) (e.1 i))

def H3 : Prop := (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (A B : H →L[ℝ] H), IsCompactOperator A → A.IsPositive →
        IsCompactOperator B → B.IsPositive →
        IsCompactOperator (A + B) ∧ (A + B).IsPositive ∧
          ∀ k : ℕ, kyFanTopEigSum (A + B) k ≤ kyFanTopEigSum A k + kyFanTopEigSum B k)

def H4 : Prop := (∀ (X : Type*) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      [MeasureTheory.IsFiniteMeasure μ] (K₁ K₂ : MercerKernel μ),
        ∃! T₁ : (MeasureTheory.Lp ℝ 2 μ) →L[ℝ] (MeasureTheory.Lp ℝ 2 μ),
          IsCompactOperator T₁ ∧ T₁.IsPositive ∧ IsKernelOperator μ K₁.k T₁ ∧
            ∃! T₂ : (MeasureTheory.Lp ℝ 2 μ) →L[ℝ] (MeasureTheory.Lp ℝ 2 μ),
              IsCompactOperator T₂ ∧ T₂.IsPositive ∧ IsKernelOperator μ K₂.k T₂ ∧
              IsCompactOperator (T₁ + T₂) ∧ (T₁ + T₂).IsPositive ∧
              IsKernelOperator μ (fun x y => K₁.k x y + K₂.k x y) (T₁ + T₂) ∧
              ∀ k : ℕ, kyFanTopEigSum (T₁ + T₂) k ≤ kyFanTopEigSum T₁ k + kyFanTopEigSum T₂ k)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_402314.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_402314_R1
