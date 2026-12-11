import SixfoldDissectionSpectrum
import LatticeVertexValence

/-! Realization of the sharp upper bound of six incident tile vertices in every order from 33. -/

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.TwoTile

/-- In each order from thirty-three there is a perfect Euclidean dissection with a point
which is an extreme point of exactly six of its geometric tile regions. -/
theorem exactly_sixfold_dissection_of_ge_thirty_three {n : ℕ} (hn : 33 ≤ n) :
    ∃ (D : ℕ) (S : Set Plane) (side : Fin n → ℕ) (T : Fin n → Set Plane),
      IsEquilateralTriangle (D:ℝ) S ∧ (∀ i, IsEquilateralTriangle (side i:ℝ) (T i)) ∧
      (⋃ i,T i)=S ∧ (∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i≠j → ∀ v : Plane, T j≠(fun x => x+v) '' T i) ∧
      ∃ p : Plane, Nat.card {i : Fin n // p ∈ (T i).extremePoints ℝ} = 6 := by
  classical
  obtain ⟨D,t,u,rest,len,b,x,y,f,member,inj,vertex⟩ := sixfold_board_of_ge_thirty_three hn
  let L := rows D t u rest
  have dims : L.length = n := by simpa [L,rows] using len
  rw [← dims]
  have hd : 0 < D := by have g := b.gap (rootTile t) (by simp [rows]); omega
  obtain ⟨outer,shapes,cover,apart,perfect⟩ := b.certified.physical hd
  refine ⟨D,_,_,_,outer,shapes,cover,apart,perfect,Pt x y,le_antisymm
    (at_most_six_extreme_points b.certified _) ?_⟩
  have mem (i : Fin 6) : f i ∈ L := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member i))
  choose J eq using fun i => (List.mem_iff_get (l:=L)).mp (mem i)
  let Inc := {j : Fin L.length // Pt x y ∈ (tileRegion (L.get j)).extremePoints ℝ}
  let g (i : Fin 6) : Inc := ⟨J i, by rw [eq i]; exact vertex_extreme _ (b.nonzero _ (mem i)) _ _ (vertex i)⟩
  have injective : Function.Injective g := by
    intro i j same
    have eqJ : J i=J j := congrArg (fun k : Inc => k.val) same
    exact inj (congrArg Tile.d ((eq i).symm.trans ((congrArg L.get eqJ).trans (eq j))))
  change 6 ≤ Nat.card Inc
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective g injective

end TriLower.TwoTile
