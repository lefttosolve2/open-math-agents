import OMAStatements.S_mo_100962

-- Reduction mo-100962.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_100962_R1

open OMA.S_mo_100962

def H1 : Prop := (∀ (f : H → V → A), FormalAction f → Function.Injective f →
      ∃ a b : ℝ, (b = 0 ∨ b = 1) ∧ RowsSpan (coordEntry f (parabola a b)))

def H2 : Prop := (∀ (f k : H → V → A), FormalAction f → FormalAction k →
      Function.Injective f → Function.Injective k →
      (CoordConjugate f k ↔ coordSignature f = coordSignature k) ∧
      (CoordConjugate f k ↔ ∃ K, K ∈ coordSignature f ∧ K ∈ coordSignature k) ∧
      (∀ q : RawArc, RowsSpan (coordEntry f q) →
        (CoordConjugate f k ↔ rowKernel (coordEntry f q) ∈ coordSignature k)))

def H3 : Prop := (∀ f : H → V → A, FormalAction f → Function.Injective f →
      ∃ (U : RawTable) (W : D → Weight),
        Permitted U ∧ ReadsCoefficients U W ∧ representative U W = f)

def H4 : Prop := (∀ S : Set Parameter,
      (∃ f : H → V → A, FormalAction f ∧ Function.Injective f ∧ coordSignature f = S) ↔
      ∃ (U : RawTable) (W : D → Weight),
        Permitted U ∧ ReadsCoefficients U W ∧ parameterFamily U W = S) ∧ (∀ (U : RawTable) (W : D → Weight), Permitted U → ReadsCoefficients U W →
      FormalAction (representative U W) ∧ Function.Injective (representative U W) ∧
      rowKernel (tableEntry U) ∈ coordSignature (representative U W) ∧
      coordSignature (representative U W) = parameterFamily U W ∧
      ∀ W' : D → Weight, ReadsCoefficients U W' → representative U W' = representative U W) ∧ (∀ (f k : H → V → A) (q r : RawArc) (W : D → Weight),
      FormalAction f → FormalAction k → (∀ d, ReadsOne (coordEntry f q) d (W d)) →
      RowsSpan (coordEntry k r) → rowKernel (coordEntry f q) = rowKernel (coordEntry k r) →
      FormalPair (conjugatingPair k r W) ∧ ∀ g,
        composePair (conjugatingPair k r W) (f g) = composePair (k g) (conjugatingPair k r W))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_100962.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_100962_R1
