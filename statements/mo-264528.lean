import Mathlib

noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
/-! MO 264528: a complete congruence invariant for chambers of finite central
subarrangements. Orient normals towards the chamber and normalize their lengths.
After deleting redundant strict inequalities, retain the Gram matrix up to
simultaneous permutation of rows and columns. For sign vectors in dimension d,
one can equivalently use the integer dot products of the unnormalized vectors. -/
namespace OMA.S_mo_264528
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def chamber (s : Finset E) : Set E := {x | ∀ a ∈ s, 0 < ⟪a,x⟫}
/-- Each remaining wall admits a point in the relative interior of its facet. -/
def exposed (s : Finset E) : Prop :=
  ∀ a ∈ s, ∃ x : E, ⟪a,x⟫ = 0 ∧ ∀ b ∈ s, b ≠ a → 0 < ⟪b,x⟫
def gramMatch (s t : Finset E) : Prop :=
  ∃ e : (↥s) ≃ (↥t), ∀ i j : s, ⟪(i:E),(j:E)⟫ = ⟪(e i:E),(e j:E)⟫

def rowsA : Fin 3 → Fin 4 → ℤ := ![![1,-1,-1,-1], ![1,-1,1,1], ![1,1,-1,-1]]
def rowsB : Fin 3 → Fin 4 → ℤ := ![![1,-1,-1,1], ![1,-1,1,-1], ![1,1,-1,-1]]
def dotRow (a b : Fin 4 → ℤ) : ℤ := ∑ i, a i*b i

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    (∀ s : Finset E, (chamber s).Nonempty → ∃ r ⊆ s, chamber r = chamber s ∧ exposed r) ∧
    (∀ s t : Finset E, (∀ a ∈ s, ‖a‖=1) → (∀ b ∈ t, ‖b‖=1) →
      exposed s → exposed t → chamber s = chamber t → s=t) ∧
    (∀ s t : Finset E, (∀ a ∈ s, ‖a‖=1) → (∀ b ∈ t, ‖b‖=1) →
      exposed s → exposed t →
      ((∃ (L : E ≃ₗᵢ[ℝ] E) (d : E), (fun x => L x + d) '' chamber s = chamber t) ↔ gramMatch s t)) ∧
    (∀ (s : Finset E) (p : E), (∀ a ∈ s, ‖a‖=1) → (∀ a ∈ s, ⟪a,p⟫=1) → exposed s) ∧
    (∀ i, ∑ j, rowsA j i = ∑ j, rowsB j i) ∧ dotRow (rowsA 0) (rowsA 2) ≠ 0 ∧
    (∀ i j, i ≠ j → dotRow (rowsB i) (rowsB j) = 0) := by
  sorry
end OMA.S_mo_264528
