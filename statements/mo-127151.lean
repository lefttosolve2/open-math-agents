import Mathlib
/-! # Simplicial chain complex with ordered simplices
https://mathoverflow.net/questions/127151

Use the augmented list complex (grading by length). Choosing a vertex order,
the strictly increasing lists are the usual oriented basis. In positive lengths
the comparison for augmented cycles also gives the ordinary comparison (in
length one the two chain groups and their augmentations coincide).
-/
namespace OMA.S_mo_127151
abbrev Ch (V : Type*) := FreeAbelianGroup (List V)
def gen {V : Type*} (s : List V) : Ch V := FreeAbelianGroup.of s
noncomputable def cone {V : Type*} (v : V) : Ch V →+ Ch V := FreeAbelianGroup.lift (fun s => gen (v :: s))
noncomputable def faces {V : Type*} : List V → Ch V
  | [] => 0
  | v :: s => gen s - cone v (faces s)
noncomputable def bd {V : Type*} : Ch V →+ Ch V := FreeAbelianGroup.lift faces
inductive InChains {V : Type*} (P : List V → Prop) : Ch V → Prop
  | zero : InChains P 0
  | basic (s) : P s → InChains P (gen s)
  | sub {x y} : InChains P x → InChains P y → InChains P (x-y)
/-- The inclusion of the ordinary oriented complex into the ordered complex
induces a surjection and an injection on homology, expressed on representatives. -/
theorem main : ∀ (V : Type*) [LinearOrder V] (X : Set (Finset V)),
    (∀ s ∈ X, ∀ t : Finset V, t ⊆ s → t ∈ X) → ∀ k : ℕ,
    let D := fun n (s : List V) => s.length = n ∧ s.toFinset ∈ X
    let C := fun n (s : List V) => D n s ∧ s.Pairwise (· < ·)
    (∀ x, InChains (D (k+1)) x → bd x = 0 → ∃ y z,
       InChains (C (k+1)) y ∧ bd y = 0 ∧ InChains (D (k+2)) z ∧ x-y = bd z) ∧
    (∀ x z, InChains (C (k+1)) x → InChains (D (k+2)) z → bd z = x →
       ∃ w, InChains (C (k+2)) w ∧ bd w = x) := by sorry
end OMA.S_mo_127151
