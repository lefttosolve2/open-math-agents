import Mathlib

/-!
# Linear hypergraphs whose intersection graph has chromatic number `n`

Source: https://mathoverflow.net/questions/261348

Question (MathOverflow 261348). A linear hypergraph on `{1, …, n}` is a family `L` of subsets,
each of size at least `2`, any two of which share at most one point. Its intersection graph
`G_π` has vertex set `L`, two distinct members being adjacent when they meet. The only examples
with `χ(G_π) = n` known to the asker are (1) near-pencils, (2) the edge set of `K_n` (for odd
`n`), and (3) projective planes. Are there any other examples?

`main` states that there are none: every linear hypergraph on `n ≥ 2` points with
`χ(G_π) = n` is a near-pencil, the edge set of `K_n`, or a projective plane.

Conventions:
* Points are `Fin n`; `L : Finset (Finset (Fin n))`.
* The near-pencil with centre `j` consists of all pairs `{j, x}`, `x ≠ j`, together with the
  set of all points other than `j`.
* A projective plane: any two distinct points lie in exactly one member of `L`, any two distinct
  members meet in exactly one point, and some four points have no three in a common member.
* `χ` is `SimpleGraph.chromaticNumber` (valued in `ℕ∞`).
-/

namespace OMA.S_mo_261348

/-- `L` is a linear hypergraph. -/
def IsLinear {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ L, 2 ≤ e.card) ∧ ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- The intersection graph `G_π` on the members of `L`. -/
def interGraph {n : ℕ} (L : Finset (Finset (Fin n))) : SimpleGraph L :=
  SimpleGraph.fromRel fun a b => ((a : Finset (Fin n)) ∩ b).Nonempty

/-- `L` is a near-pencil. -/
def IsNearPencil {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  ∃ j : Fin n, L = insert (Finset.univ.erase j)
    ((Finset.univ.erase j).image fun x => ({j, x} : Finset (Fin n)))

/-- `L` is a projective plane. -/
def IsProjectivePlane {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  (∀ x y : Fin n, x ≠ y → ∃! e, e ∈ L ∧ x ∈ e ∧ y ∈ e) ∧
    (∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → (e₁ ∩ e₂).card = 1) ∧
    ∃ s : Finset (Fin n), s.card = 4 ∧ ∀ e ∈ L, (e ∩ s).card ≤ 2

/-- The only linear hypergraphs on `n` points with `χ(G_π) = n` are near-pencils, the edge set
of `K_n`, and projective planes. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ L : Finset (Finset (Fin n)), IsLinear L →
      (interGraph L).chromaticNumber = n →
        IsNearPencil L ∨ L = (Finset.univ : Finset (Fin n)).powersetCard 2 ∨
          IsProjectivePlane L := by
  sorry

end OMA.S_mo_261348
