import TriangleDissectionSpectrum
import SixfoldExtension
import LatticeVertexValence

open Fig8 Set OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges

namespace TriLower

/-- A certified table with k distinct marked lattice points and six incident tiles at each one. -/
structure MarkedTable (n k : ℕ) where
  scale : ℕ
  pos : 0 < scale
  tiles : Fin n → Tile
  valid : CertifiedTable scale tiles
  small : ∀ i, (tiles i).d.natAbs < scale
  points : Fin k ↪ ℤ × ℤ
  nonnegative : ∀ j, 0 ≤ (points j).1
  six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ i, atVertex (tiles (J i)) (points j).1 (points j).2

/-- All marked points belong to the same Euclidean dissection, and exactly six
distinct tile regions have each such point as an extreme point. -/
def HasManySixfoldVertices (n k : ℕ) : Prop :=
  ∃ (D : ℕ) (S : Set Plane) (s : Fin n → ℕ) (T : Fin n → Set Plane),
    IsEquilateralTriangle (D:ℝ) S ∧ (∀ i, IsEquilateralTriangle (s i:ℝ) (T i)) ∧
    (⋃ i, T i) = S ∧ (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
    (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i) ∧
    ∃ p : Fin k ↪ Plane, ∀ j, Nat.card {i : Fin n // p j ∈ (T i).extremePoints ℝ} = 6

theorem MarkedTable.geometric {n k : ℕ} (B : MarkedTable n k) : HasManySixfoldVertices n k := by
  classical
  let p (j : Fin k) := Pt (B.points j).1 (B.points j).2
  have inj : Function.Injective p := by
    intro i j eq
    apply B.points.injective
    apply Prod.ext
    · exact_mod_cast (show ((B.points i).1:ℝ) = (B.points j).1 by simpa [p] using congrArg U eq)
    · exact_mod_cast (show ((B.points i).2:ℝ) = (B.points j).2 by simpa [p] using congrArg V eq)
  obtain ⟨outer,shapes,cover,apart,perfect⟩ := CertifiedTable.physical B.valid B.pos
  refine ⟨B.scale,_,_,_,outer,shapes,cover,apart,perfect,⟨p,inj⟩,?_⟩
  intro j
  apply le_antisymm (at_most_six_extreme_points B.valid (p j))
  obtain ⟨J,v⟩ := B.six j
  let I := {i : Fin n // p j ∈ (tileRegion (B.tiles i)).extremePoints ℝ}
  let g (a : Fin 6) : I := ⟨J a,vertex_extreme _ (B.valid.nonzero _) _ _ (v a)⟩
  have gi : Function.Injective g := fun _ _ h => J.injective (congrArg Subtype.val h)
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective g gi

theorem empty_marked_table {n : ℕ} (hn : 15 ≤ n) : Nonempty (MarkedTable n 0) := by
  have extend (a k : ℕ) (ha : TwoTile.Admissible a) : TwoTile.Admissible (a + 2*k) := by
    induction k with
    | zero => simpa using ha
    | succ k ih => exact (show a + 2*k + 2 = a + 2*(k+1) by omega) ▸ ih.add_two
  have adm : TwoTile.Admissible n := by
    by_cases odd : n % 2 = 1
    · exact (show 15+2*((n-15)/2) = n by omega) ▸ extend 15 _ TwoTile.fifteen_admissible
    · exact (show 16+2*((n-16)/2) = n by omega) ▸ extend 16 _ TwoTile.sixteen_admissible
  obtain ⟨D,t,u,rest,len,b⟩ := adm
  let L := TwoTile.rows D t u rest
  have dim : L.length = n := by simpa [L,TwoTile.rows] using len
  rw [←dim]
  have positive : 0 < D := by have h := b.gap (TwoTile.rootTile t) (by simp [TwoTile.rows]); omega
  refine ⟨⟨D,positive,L.get,b.certified,?_,⟨Fin.elim0,fun i => Fin.elim0 i⟩,(fun j => Fin.elim0 j),(fun j => Fin.elim0 j)⟩⟩
  intro i
  have h := b.gap (L.get i) (List.get_mem L i)
  omega

end TriLower
#print axioms TriLower.MarkedTable.geometric
#print axioms TriLower.empty_marked_table
