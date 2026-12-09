import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Order.PiLex

/-!
# A permutation-invariant matrix representation of a family of vectors

Source: https://mathoverflow.net/questions/204074 (Nick)
Credit: @SimonkingCat

The n vectors in real dimension d are based at the origin. Different inputs
must be distinguished exactly when they are inequivalent: no invariant can
separate two differently labelled copies of the same configuration.

For rotations in the strict sense take proper = true. The Gram convention
in the question also allows reflections, covered by proper = false.
Redundant coordinates are allowed, as in the question. No independence,
generic-position, or distinctness assumption is made.
-/

namespace OMA.S_mo_204074

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Family (n d : ℕ) := Fin n → Space d
abbrev Slot (n d : ℕ) := (Fin n × Fin n) ⊕ (Fin d → Fin n)
abbrev Code (n d : ℕ) := Lex (Fin (Fintype.card (Slot n d)) → ℝ)

/-- Gram entries, and for proper rotations the signed volumes of ordered
d-tuples. The two blocks always share the very same labelling. -/
noncomputable def entries {n d : ℕ} (proper : Bool) (x : Family n d) : Slot n d → ℝ :=
  Sum.elim (fun ij => Matrix.gram ℝ x ij.1 ij.2)
    (fun a => if proper then (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det (x ∘ a) else 0)

/-- Flatten using a single fixed enumeration of the slots. -/
noncomputable def code {n d : ℕ} (proper : Bool) (x : Family n d) : Code n d :=
  toLex (entries proper x ∘ (Fintype.equivFin (Slot n d)).symm)

/-- Permute the vectors and then apply one common orthogonal map. -/
def equivalent {n d : ℕ} (proper : Bool) (x y : Family n d) : Prop :=
  ∃ (p : Equiv.Perm (Fin n)) (U : Space d ≃ₗᵢ[ℝ] Space d),
    (proper = true → LinearMap.det U.toLinearMap = 1) ∧ ∀ i, U (x (p i)) = y i

/-- A single normal form for every input, realized by a relabelling and
separating precisely the orbits for the selected rotation convention. -/
theorem main : ∀ (n d : ℕ) (proper : Bool),
    ∃ F : Family n d → Code n d,
      (∀ x, ∃ p : Equiv.Perm (Fin n), F x = code proper (x ∘ p)) ∧
      (∀ x y, F x = F y ↔ equivalent proper x y) := by
  sorry

end OMA.S_mo_204074
