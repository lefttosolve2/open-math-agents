import Mathlib

/-! Chepoi, Knauer and Philibert, *Ample completions of oriented matroids
and complexes of uniform oriented matroids*, Conjecture 1.
Source: https://arxiv.org/abs/2007.12527 -/

namespace OMA.S_arxiv_2007_12527

/-- Coordinatewise covector composition uses the second sign wherever the first is zero. -/
def compose {m : ℕ} (X Y : Fin m → SignType) : Fin m → SignType :=
  fun e => if X e = 0 then Y e else X e

/-- The source's simplicity conditions, face symmetry, and strong elimination
for a nonempty system of covectors on a finite ground set (Section 2.3). -/
def IsSimpleCOM {m : ℕ} (L : Finset (Fin m → SignType)) : Prop :=
  L.Nonempty ∧
  (∀ (e : Fin m) (s : SignType), ∃ X ∈ L, X e = s) ∧
  (∀ e f : Fin m, e ≠ f →
    (∃ X ∈ L, X e * X f = 1) ∧ (∃ Y ∈ L, Y e * Y f = -1)) ∧
  (∀ X ∈ L, ∀ Y ∈ L, compose X (-Y) ∈ L) ∧
  ∀ X ∈ L, ∀ Y ∈ L, ∀ e : Fin m, X e * Y e = -1 →
    ∃ Z ∈ L, Z e = 0 ∧ ∀ f : Fin m, X f * Y f ≠ -1 → Z f = compose X Y f

/-- A full-support covector is identified with the set of its positive coordinates. -/
noncomputable def topes {m : ℕ} (L : Finset (Fin m → SignType)) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter fun s => (fun e => if e ∈ s then SignType.pos else SignType.neg) ∈ L

/-- Conjecture 1, using the set-family description in Sections 2.1 and 2.3.3.
Both families induce their graphs in the same hypercube. A family is ample
exactly when its cardinality equals the number of coordinate sets it shatters. -/
theorem main :
    ∀ (m : ℕ) (L : Finset (Fin m → SignType)), IsSimpleCOM L →
      ∃ A : Finset (Finset (Fin m)),
        topes L ⊆ A ∧ A.card = A.shatterer.card ∧ A.vcDim = (topes L).vcDim := by
  sorry

end OMA.S_arxiv_2007_12527
