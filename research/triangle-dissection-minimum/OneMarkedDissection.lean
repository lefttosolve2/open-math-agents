import MarkedDissection
import SixfoldDissectionSpectrum

/-! Every order from 33 admits a certified table with one marked sixfold lattice point. -/

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower

/-- Turn the six incident rows of a board into a marked lattice certificate. -/
theorem TwoTile.SixBoard.one_marked {n : ℕ} (h : TwoTile.SixBoard n) : Nonempty (MarkedTable n 1) := by
  classical
  obtain ⟨D,t,u,rest,len,b,x,y,f,member,inj,vertex⟩ := h
  let L := TwoTile.rows D t u rest
  have dim : L.length = n := by simpa [L,TwoTile.rows] using len
  rw [←dim]
  have pos : 0 < D := by have h := b.gap (TwoTile.rootTile t) (by simp [TwoTile.rows]); omega
  have mem (i : Fin 6) : f i ∈ L := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member i))
  choose J eq using fun i => (List.mem_iff_get (l:=L)).mp (mem i)
  have injective : Function.Injective J := by
    intro i j h
    exact inj (congrArg Tile.d ((eq i).symm.trans ((congrArg L.get h).trans (eq j))))
  have hx : 0 ≤ x := by
    have bounds := (b.bounded _ (mem 0)).1
    have lo := min_le_left (0:ℤ) (f 0).d
    have hi := min_le_right (0:ℤ) (f 0).d
    rcases vertex 0 with v|v|v <;> omega
  refine ⟨⟨D,pos,L.get,b.certified,?_,⟨fun _ => (x,y),fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ => hx,fun _ => ⟨⟨J,injective⟩,?_⟩⟩⟩
  · intro i
    have h := b.gap (L.get i) (List.get_mem L i)
    omega
  · intro i
    change atVertex (L.get (J i)) x y
    rw [eq i]
    exact vertex i

theorem one_marked_table {n : ℕ} (hn : 33 ≤ n) : Nonempty (MarkedTable n 1) :=
  (TwoTile.sixfold_board_of_ge_thirty_three hn).one_marked

end TriLower
#print axioms TriLower.one_marked_table
