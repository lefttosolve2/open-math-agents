import JunctionChargeCount
import LatticeBoundaryBudget
import MarkedDissection

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower

/-- In a nontrivial perfect lattice dissection, the k distinct sixfold vertices,
their charged T-junctions and the outer boundary force 7k+12 ≤ 2n. -/
theorem perfect_lattice_sixfold_bound {D n k : ℕ} {T : Fin n → Tile}
    (C : CertifiedTable D T) (hn : 2≤n) (p : Fin k ↪ ℤ × ℤ)
    (six : ∀ i, ∃ J : Fin 6 ↪ Fin n, ∀ j, atVertex (T (J j)) (p i).1 (p i).2) :
    7*k+12 ≤ 2*n := by
  obtain ⟨W,edge⟩ := LatticeBoundary.boundary_incidences C hn
  apply JunctionRay.charge_count_with_boundary (b:=6) C p six W
  intro i inside
  have on := edge i
  unfold JunctionRay.InteriorPoint at inside
  unfold LatticeBoundary.OnBoundary at on
  omega

theorem MarkedTable.perfect_incidence_bound {n k : ℕ} (hn : 2≤n) (B : MarkedTable n k) :
    7*k+12 ≤ 2*n := perfect_lattice_sixfold_bound B.valid hn B.points B.six

end TriLower
#print axioms TriLower.perfect_lattice_sixfold_bound
#print axioms TriLower.MarkedTable.perfect_incidence_bound
