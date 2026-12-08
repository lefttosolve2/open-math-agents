import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The four-party quantum Zhang–Yeung problem

Sites 0, 1, 2, 3 are A, B, C, D. The four local basis types are arbitrary finite
types. A global matrix is indexed by assignments of one basis index per site.
For a marginal on a subset of sites, the same complementary index is summed
on the row and column. Entropies use natural logarithms, which multiply both
sides of the inequality in bits by the same positive constant.
-/

namespace OMA.Physics.quantum_zhang_yeung_inequality_von_neumann_entropy

open scoped BigOperators ComplexOrder

abbrev Sites := Finset (Fin 4)

variable (α : Fin 4 → Type) [∀ i, Fintype (α i)]

/-- Complete the kept indices by an assignment on all traced-out sites. -/
private def assemble (s : Sites)
    (x : (i : {i // i ∈ s}) → α i.val) (z : (i : {i // i ∉ s}) → α i.val)
    (i : Fin 4) : α i :=
  if h : i ∈ s then x ⟨i, h⟩ else z ⟨i, h⟩

/-- The partial trace of a four-site matrix onto the sites in `s`. -/
def marginal (ρ : Matrix ((i : Fin 4) → α i) ((i : Fin 4) → α i) ℂ)
    (s : Sites) :
    Matrix ((i : {i // i ∈ s}) → α i.val) ((i : {i // i ∈ s}) → α i.val) ℂ :=
  fun x y => ∑ z : (i : {i // i ∉ s}) → α i.val,
    ρ (assemble α s x z) (assemble α s y z)

private theorem marginal_hermitian
    {ρ : Matrix ((i : Fin 4) → α i) ((i : Fin 4) → α i) ℂ}
    (hρ : ρ.IsHermitian) (s : Sites) : (marginal α ρ s).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simp only [marginal, star_sum]
  exact Finset.sum_congr rfl (fun z _ => hρ.apply _ _)

/-- Spectral von Neumann entropy. The summand also gives zero at eigenvalue zero. -/
noncomputable def entropy
    (ρ : Matrix ((i : Fin 4) → α i) ((i : Fin 4) → α i) ℂ) (hρ : ρ.PosSemidef)
    (s : Sites) : ℝ := by
  classical
  let p := (marginal_hermitian α hρ.isHermitian s).eigenvalues
  exact -(∑ i, p i * Real.log (p i))

def mutualInfo (S : Sites → ℝ) (x y : Sites) : ℝ :=
  S x + S y - S (x ∪ y)

def condMutual (S : Sites → ℝ) (x y z : Sites) : ℝ :=
  S (x ∪ z) + S (y ∪ z) - S (x ∪ y ∪ z) - S z

/-- The unrestricted conjecture for every finite-dimensional density matrix. -/
theorem main (ρ : Matrix ((i : Fin 4) → α i) ((i : Fin 4) → α i) ℂ)
    (hρ : ρ.PosSemidef) (_htrace : ρ.trace = 1) :
    let S := entropy α ρ hρ
    let A : Sites := {0}
    let B : Sites := {1}
    let C : Sites := {2}
    let D : Sites := {3}
    2 * mutualInfo S C D ≤
      mutualInfo S A B + mutualInfo S A (C ∪ D) + 3 * condMutual S C D A + condMutual S C D B := by
  sorry

end OMA.Physics.quantum_zhang_yeung_inequality_von_neumann_entropy
