import Mathlib

/-!
# Is the minimal Chern number of a toric manifold at least two?

https://mathoverflow.net/questions/334580

We use the question's integral lattice formulation for compact symplectic
toric manifolds. Delzant's correspondence encodes the manifold by its moment
polytope. The integer relations among its primitive inward facet normals
give the second homology lattice, and the first Chern class evaluates on
a relation by summing its coefficients. A minimal positive Chern number
of at least two is equivalent to the absence of a relation with sum one.
-/

namespace OMA.S_mo_334580

/-- The pairing of an integral normal with a real point. -/
def evalNormal {d : ℕ} (u : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  ∑ j, (u j : ℝ) * x j

def Inside {d n : ℕ} (u : Matrix (Fin n) (Fin d) ℤ)
    (c : Fin n → ℝ) (x : Fin d → ℝ) : Prop :=
  ∀ i, c i ≤ evalNormal (u i) x

/-- A bounded full-dimensional polytope given by its irredundant facet
inequalities. At each point its active normals extend to a unimodular
basis chosen from the facet normals. At vertices this says precisely
that the active normals are a lattice basis. At other points it follows
by choosing a vertex of the containing face. -/
structure IsDelzant {d n : ℕ} (u : Matrix (Fin n) (Fin d) ℤ) (c : Fin n → ℝ) : Prop where
  interior : ∃ x, ∀ i, c i < evalNormal (u i) x
  bounded : ∃ R : ℝ, ∀ x, Inside u c x → ∀ j, |x j| ≤ R
  facets : ∀ i, ∃ x, evalNormal (u i) x = c i ∧
    ∀ k, k ≠ i → c k < evalNormal (u k) x
  smooth : ∀ x, Inside u c x → ∃ e : Fin d → Fin n,
    |(Matrix.of (fun j k => u (e j) k)).det| = 1 ∧
      ∀ i, evalNormal (u i) x = c i → ∃ j, e j = i

theorem main :
    ∀ {d n : ℕ} (u : Matrix (Fin n) (Fin d) ℤ) (c : Fin n → ℝ),
      IsDelzant u c →
      ∀ z : Fin n → ℤ, (∀ j, ∑ i, z i * u i j = 0) → ∑ i, z i ≠ 1 := by
  sorry

end OMA.S_mo_334580
