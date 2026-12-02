import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# A proposed density criterion for two adjacent tensor factors

Source: https://mathoverflow.net/questions/495775

The product bases identify the tensor powers with functions on pairs and triples
of indices. Density uses the usual complex topology on the special linear group.
-/

namespace OMA.S_mo_495775

open scoped Kronecker

abbrev SL (ι : Type) [Fintype ι] [DecidableEq ι] := Matrix.SpecialLinearGroup ι ℂ
abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Triple (n : ℕ) := Pair n × Fin n

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The tensor product in the indicated product bases. -/
noncomputable def tensorSL (A : SL ι) (B : SL κ) : SL (ι × κ) :=
  ⟨A.val ⊗ₖ B.val, by rw [Matrix.det_kronecker, A.property, B.property]; simp⟩

/-- Extend a two-factor operator by the identity on the third factor. -/
noncomputable def leftLift {n : ℕ} (g : SL (Pair n)) : SL (Triple n) :=
  tensorSL g (1 : SL (Fin n))

/-- Extend a two-factor operator by the identity on the first factor. -/
noncomputable def rightLift {n : ℕ} (g : SL (Pair n)) : SL (Triple n) :=
  let e := Equiv.prodAssoc (Fin n) (Fin n) (Fin n)
  let A := tensorSL (1 : SL (Fin n)) g
  ⟨A.val.submatrix e e, (Matrix.det_submatrix_equiv_self e _).trans A.property⟩

noncomputable def adjacentGroup {n : ℕ} (G : Subgroup (SL (Pair n))) : Subgroup (SL (Triple n)) :=
  Subgroup.closure (leftLift '' (G : Set _) ∪ rightLift '' (G : Set _))

/-- There is a basis in which each element permutes the basis lines. -/
def ActsMonomially {n : ℕ} (G : Subgroup (SL (Pair n))) : Prop :=
  ∃ b : Module.Basis (Pair n) ℂ (Pair n → ℂ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Pair n),
    ∀ i, ∃ c : ℂ, c ≠ 0 ∧ g.val.mulVec (b i) = c • b (σ i)

/-- Every invariant complex linear subspace is zero or the whole space. -/
def ActsIrreducibly {n : ℕ} (H : Subgroup (SL (Pair n))) : Prop :=
  ∀ W : Submodule ℂ (Pair n → ℂ),
    (∀ h ∈ H, ∀ x ∈ W, h.val.mulVec x ∈ W) → W = ⊥ ∨ W = ⊤

/-- Must a group acting nonmonomially either normalize an irreducible subgroup
of the tensor product of the special linear groups or generate a dense subgroup
through its two adjacent lifts? -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ G : Subgroup (SL (Pair n)), ¬ ActsMonomially G →
      (∃ H : Subgroup (SL (Pair n)),
        (∀ h ∈ H, ∃ A B : SL (Fin n), h = tensorSL A B) ∧
          ActsIrreducibly H ∧ G ≤ Subgroup.normalizer (H : Set _)) ∨
      Dense (adjacentGroup G : Set (SL (Triple n))) := by
  sorry

end OMA.S_mo_495775
