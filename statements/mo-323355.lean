import Mathlib

/-!
# A balanced labeling of torus points which no Laplace eigenfunction realizes

Source: https://mathoverflow.net/questions/323355

Use coordinates on the flat torus with period `2π`. A real Laplace
eigenfunction is expressed in its usual trigonometric form, as a finite
sum of sines and cosines with integer frequencies of one squared length.
The eight points of the half-period cube suffice for a counterexample.
-/

namespace OMA.S_mo_323355

abbrev Vertex := Fin 3 → Bool
abbrev Frequency := Fin 3 → ℤ

noncomputable def point (b : Vertex) (i : Fin 3) : ℝ :=
  if b i then Real.pi else 0

def positiveLabel (b : Vertex) : Bool :=
  if b 1 = b 2 then b 0 else (b 0 == b 1)

noncomputable def mode (k : Frequency) (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  a * Real.cos (∑ i, (k i : ℝ) * x i) +
    b * Real.sin (∑ i, (k i : ℝ) * x i)

theorem main :
    Function.Injective point ∧
    ∑ b : Vertex, (if positiveLabel b then (1 : ℤ) else -1) = 0 ∧
    ¬ ∃ (s : Finset Frequency) (eigenvalue : ℤ) (a b : Frequency → ℝ),
      (∀ k ∈ s, ∑ i, (k i)^2 = eigenvalue) ∧
      (∀ v : Vertex,
        if positiveLabel v then 0 < ∑ k ∈ s, mode k (a k) (b k) (point v)
        else (∑ k ∈ s, mode k (a k) (b k) (point v)) < 0) := by
  sorry

end OMA.S_mo_323355
