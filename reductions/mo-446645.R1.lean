import OMAStatements.S_mo_446645

-- Reduction mo-446645.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_446645_R1

open OMA.S_mo_446645

def H1 : Prop := (∀ m n : ℕ, Fintype.card (Tiling m (n+1)) =
      (bottom m) ⬝ᵥ ((matrix m)^n *ᵥ top m))

def H2 : Prop := (∀ (m n t : ℕ) (d : Pattern m n),
      (∑ e ∈ Fintype.piFinset (fun v : Vertex m n => univ.filter (fun e => legal (boardMask d v) e)),
        t^(∑ v, joins (e v))) = ∏ v, factorAt t (boardMask d v))

def H3 : Prop := (∀ m n : ℕ, partitionSum m n 0 = 2^(m*n))

def H4 : Prop := (∀ n : ℕ, Fintype.card (Tiling 1 (n+1))=2*3^n) ∧ (Fintype.card (Tiling 2 1)=6 ∧ Fintype.card (Tiling 2 2)=69 ∧ Fintype.card (Tiling 2 3)=764) ∧ (∀ n : ℕ, Fintype.card (Tiling 2 (n+4))+40*Fintype.card (Tiling 2 (n+1)) =
      9*Fintype.card (Tiling 2 (n+3))+28*Fintype.card (Tiling 2 (n+2))) ∧ (∀ (I : Type) [Fintype I] (t : I → Tile) (m n : ℕ)
      (pieces : I → Fin 3 → Multiset Edge) (boundary : Fin 4 → Multiset Edge),
      (∀ i j, Subdivides ((t i).side j) (pieces i j)) →
      (∀ j, Subdivides (rectEdge m n j) (boundary j)) →
      (∃ inside : Multiset Edge, (∑ i, ∑ j, pieces i j) =
        (∑ j, boundary j) + inside + inside.map Edge.reverse) →
      ∀ i, (t i).kind.tilted=false)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_446645.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_446645_R1
