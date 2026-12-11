import LatticeTileCertificate

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable
namespace TriLower.TwoTile

def rootTile (t : ℕ) : Tile := ⟨0,0,t⟩
def apexTile (D u : ℕ) : Tile := ⟨0,(D:ℤ)-u,u⟩
def rows (D t u : ℕ) (rest : List Tile) := rootTile t :: apexTile D u :: rest

structure Board (D t u : ℕ) (rest : List Tile) : Prop where
  root_pos : 0 < t
  apex_pos : 0 < u
  gap : ∀ z ∈ rows D t u rest, z.d.natAbs + t < D
  nonzero : ∀ z ∈ rows D t u rest, z.d ≠ 0
  bounded : ∀ z ∈ rows D t u rest, Bounded D z
  apart : (rows D t u rest).Pairwise (fun x y => x.d ≠ y.d ∧ Separated x y)
  cover : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ D → ∃ z ∈ rows D t u rest, inside z x y

def Admissible (n : ℕ) : Prop :=
  ∃ D t u : ℕ, ∃ rest : List Tile, rest.length + 2 = n ∧ Board D t u rest

end TriLower.TwoTile
