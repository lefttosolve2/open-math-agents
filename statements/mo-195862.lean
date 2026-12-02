import Mathlib

/-!
# Relative hooks of two Young diagrams

Source: https://mathoverflow.net/questions/195862
Credit: @grp06

Cells use zero-based (row, column) coordinates. The two consecutive product
signs in the definition of Z are nested as printed. `coefficient` expands
f_A + f_B + f_A f_B (q + q⁻¹ - 2) at exponent k. The second diagram in this
coefficient is transposed as requested. Equality at regular complex values
of b expresses equality as rational functions. `indices` contains every
exponent of the finite Laurent polynomials, including possible cancellations.
-/

namespace OMA.S_mo_195862

abbrev Cell := ℕ × ℕ

def content (s : Cell) : ℤ := (s.2 : ℤ) - s.1

/-- Relative leg from B, arm from A, plus one. -/
def hook (A B : YoungDiagram) (s : Cell) : ℤ :=
  ((B.col s.2).card : ℤ) - s.1 - 1 + ((A.row s.1).card : ℤ) - s.2

def delta (k t : ℤ) : ℤ := if k = t then 1 else 0

def coefficient (A B : YoungDiagram) (k : ℤ) : ℤ :=
  (∑ s ∈ A.cells, delta k (content s)) + (∑ t ∈ B.cells, delta k (content t)) +
  ∑ s ∈ A.cells, ∑ t ∈ B.cells,
    let u := content s + content t
    delta k (u + 1) + delta k (u - 1) - 2 * delta k u

def indices (A B : YoungDiagram) : Finset ℤ :=
  A.cells.image content ∪ B.cells.image content ∪
  (A.cells ×ˢ B.cells).biUnion (fun st =>
    let u := content st.1 + content st.2
    {u + 1, u - 1, u})

noncomputable def linearFactor (b : ℂ) (k : ℤ) : ℂ := 1 + b * (k : ℂ)

/-- The domain where every displayed factor with nonzero exponent is defined
and nonzero, sufficient to test equality of the rational functions. -/
def Regular (A B : YoungDiagram) (b : ℂ) : Prop :=
  (∀ s ∈ A.cells, linearFactor b (-hook A B s) ≠ 0) ∧
  (∀ t ∈ B.cells, linearFactor b (hook B A t) ≠ 0) ∧
  (∀ k ∈ indices A B.transpose, coefficient A B.transpose k ≠ 0 → linearFactor b k ≠ 0)

noncomputable def Z (A B : YoungDiagram) (b : ℂ) : ℂ :=
  ∏ s ∈ A.cells, ∏ t ∈ B.cells,
    (linearFactor b (-hook A B s))⁻¹ * (linearFactor b (hook B A t))⁻¹

noncomputable def predicted (A B : YoungDiagram) (b : ℂ) : ℂ :=
  ∏ k ∈ indices A B.transpose, (linearFactor b k) ^ (-coefficient A B.transpose k)

theorem main : ∀ (A B : YoungDiagram) (b : ℂ), Regular A B b → Z A B b = predicted A B b := by
  sorry

end OMA.S_mo_195862
