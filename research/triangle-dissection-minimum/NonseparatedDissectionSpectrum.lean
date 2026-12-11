import NonseparatedPerfectDissections
import SmallDisconnectedTables
import SixfoldDissectionSpectrum

open Fig8 Set OMA.S_oeis_a290653 TriLower.DissectionEdges TriLower.LatticeTable

namespace TriLower

/-- A perfect dissection with either of the two obstructions to separation.
In the line case the witness gives the full tile table, the lattice line and
its disconnected set of collinear tile edges. -/
def HasNonseparatedPerfectDissection (n : ℕ) : Prop :=
  (∃ (D : ℕ) (T : Fin n → Tile) (x : ℤ), 0 < D ∧ CertifiedTable D T ∧
    ¬ IsPreconnected (verticalSides T x)) ∨ TwoTile.HasPerfectSixfoldDissection n

theorem HasNonseparatedPerfectDissection.perfect {n : ℕ} (h : HasNonseparatedPerfectDissection n) :
    HasPerfectDissection n := by
  rcases h with ⟨D,T,x,hd,c,_⟩ | ⟨D,S,s,T,outer,shape,cover,apart,perfect,_⟩
  · exact LatticeTable.hasPerfectDissection hd T c.nonzero c.unique c.bounded c.separated c.cover
  · exact ⟨D,S,s,T,outer,shape,cover,apart,perfect⟩

/-- At 30, 31 and 32 tiles a single line contains separated edge segments.
From 33 onward a perfect example can always have six tiles sharing a vertex. -/
theorem nonseparated_perfect_dissection_of_ge_thirty {n : ℕ} (hn : 30 ≤ n) :
    HasNonseparatedPerfectDissection n := by
  by_cases six : 33 ≤ n
  · exact Or.inr (TwoTile.perfect_sixfold_dissection_of_ge_thirty_three six)
  have small : n=30 ∨ n=31 ∨ n=32 := by omega
  rcases small with rfl | rfl | rfl
  · exact Or.inl ⟨624,NS.table30,320,by decide,NS.certificate30,NS.disconnected_line30⟩
  · exact Or.inl ⟨234,NS.table31,60,by decide,NS.certificate31,NS.disconnected_line⟩
  · exact Or.inl ⟨1056,NS.table32,320,by decide,NS.certificate32,NS.disconnected_line32⟩

end TriLower
#print axioms TriLower.HasNonseparatedPerfectDissection.perfect
#print axioms TriLower.nonseparated_perfect_dissection_of_ge_thirty
