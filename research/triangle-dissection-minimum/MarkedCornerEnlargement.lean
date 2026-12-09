import MarkedBoardEnlargement
import JunctionRayTargets

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower

/-- Two corner tiles along the left side let the enclosure grow by two tiles.
Every sixfold point is interior, so none of its six incident corners belongs
to either of these corner tiles. -/
theorem MarkedTable.corner_board {n k : ℕ} (B : MarkedTable n k) {i j : Fin n}
    {t u : ℕ} (rt : B.tiles i = TwoTile.rootTile t)
    (ap : B.tiles j = TwoTile.apexTile B.scale u) (tp : 0<t) (up : 0<u)
    (gap : ∀ a, (B.tiles a).d.natAbs+t < B.scale) : TwoTile.MarkedBoard n k := by
  classical
  have uD : u < B.scale := by
    have h := gap j
    simp only [ap,TwoTile.apexTile,Int.natAbs_natCast] at h
    omega
  have ij : i ≠ j := by
    intro same
    have h := congrArg Tile.b (rt.symm.trans ((congrArg B.tiles same).trans ap))
    change (0:ℤ)=(B.scale:ℤ)-u at h
    omega
  let K := (Finset.univ.erase i).erase j
  let L := i :: j :: K.toList
  have allmem (a : Fin n) : a ∈ L := by
    by_cases ai : a=i <;> by_cases aj : a=j <;> simp [L,K,ai,aj]
  have nodup : L.Nodup := by simp [L,K,ij,Finset.nodup_toList]
  have count : K.card+2=n := by
    have h : j ∈ (Finset.univ.erase i : Finset (Fin n)) := by simp [ij.symm]
    simp only [K,Finset.card_erase_of_mem h,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
    have pos := j.isLt
    have ne := Fin.val_ne_of_ne ij
    have hi := i.isLt
    omega
  let rest := K.toList.map B.tiles
  have order : L.map B.tiles = TwoTile.rows B.scale t u rest := by simp [L,rest,TwoTile.rows,rt,ap]
  have mem (a : Fin n) : B.tiles a ∈ TwoTile.rows B.scale t u rest := by
    rw [←order]
    exact List.mem_map.mpr ⟨a,allmem a,rfl⟩
  refine ⟨B.scale,t,u,rest,by simpa [rest] using count,?_,B.points,B.nonnegative,?_⟩
  · refine ⟨tp,up,?_,?_,?_,?_,?_⟩
    · intro z hz
      rw [←order] at hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact gap a
    · intro z hz
      rw [←order] at hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact B.valid.nonzero a
    · intro z hz
      rw [←order] at hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact B.valid.bounded a
    · rw [←order,List.pairwise_map]
      exact nodup.imp (fun {a b} h => ⟨B.valid.unique a b h,B.valid.separated a b h⟩)
    · intro x y hx hy hs
      obtain ⟨a,hit⟩ := B.valid.cover x y hx hy hs
      exact ⟨B.tiles a,mem a,hit⟩
  · intro z
    obtain ⟨J,six⟩ := B.six z
    obtain ⟨hx,hy,hs⟩ := JunctionRay.marked_interior B.valid J six
    refine ⟨fun a => B.tiles (J a),?_,?_,six⟩
    · intro a
      have h := six a
      have ni : J a ≠ i := by
        intro e
        simp [e,rt,TwoTile.rootTile,atVertex] at h
        omega
      have nj : J a ≠ j := by
        intro e
        simp [e,ap,TwoTile.apexTile,atVertex] at h
        omega
      exact List.mem_map.mpr ⟨J a,by simp [K,ni,nj],rfl⟩
    · intro a b eq
      by_contra diff
      exact B.valid.unique _ _ (fun e => diff (J.injective e)) eq

end TriLower
#print axioms TriLower.MarkedTable.corner_board
