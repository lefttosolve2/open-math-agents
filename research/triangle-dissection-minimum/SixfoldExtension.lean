import TwoTileExtension
import LatticeDissectionEdges
import TriangleRealDenominatorGrowth

/-! A common corner of six retained tiles survives the two-tile enlargement. -/

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.TwoTile

def SixfoldRest (rest : List Tile) : Prop :=
  ∃ x y : ℤ, ∃ f : Fin 6 → Tile, (∀ i, f i ∈ rest) ∧
    Function.Injective (fun i => (f i).d) ∧ ∀ i, atVertex (f i) x y

def SixBoard (n : ℕ) : Prop :=
  ∃ D t u : ℕ, ∃ rest : List Tile, rest.length + 2 = n ∧ Board D t u rest ∧ SixfoldRest rest

/-- Reflection sends the three corners to corners of the reflected triangle. -/
theorem atVertex_reflect {q : Tile} {x y : ℤ} (D : ℕ) (h : atVertex q x y) :
    atVertex (reflect D q) x ((D:ℤ)-x-y) := by
  unfold atVertex at *
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr (Or.inr ⟨rfl,by dsimp [reflect]; omega⟩)
  · exact Or.inr (Or.inl ⟨rfl,by dsimp [reflect]; omega⟩)
  · exact Or.inl ⟨rfl,by dsimp [reflect]; omega⟩

/-- All six witnesses are in the retained list; the two added rows leave them present. -/
theorem SixfoldRest.step {D t : ℕ} {rest : List Tile} (h : SixfoldRest rest) :
    SixfoldRest (rightTile D t :: downTile D t :: rest.map (reflect D)) := by
  obtain ⟨x,y,f,member,inj,vertex⟩ := h
  refine ⟨x,(D:ℤ)-x-y,fun i => reflect D (f i),?_,inj,fun i => atVertex_reflect D (vertex i)⟩
  intro i
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f i,member i,rfl⟩))

theorem SixBoard.add_two {n : ℕ} (h : SixBoard n) : SixBoard (n+2) := by
  obtain ⟨D,t,u,rest,len,board,six⟩ := h
  exact ⟨2*D-t,u,D,_,by simp [← len],board.step,six.step⟩

theorem SixBoard.add_even {n : ℕ} (h : SixBoard n) (k : ℕ) : SixBoard (n+2*k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [Nat.mul_succ,Nat.add_assoc] using ih.add_two

/-- A perfect Euclidean dissection with six distinct tiles sharing an extreme point.
The side lengths of both the outer triangle and its tiles are integral. -/
def HasPerfectSixfoldDissection (n : ℕ) : Prop :=
  ∃ (D : ℕ) (S : Set Plane) (side : Fin n → ℕ) (T : Fin n → Set Plane),
    IsEquilateralTriangle (D:ℝ) S ∧ (∀ i, IsEquilateralTriangle (side i:ℝ) (T i)) ∧
    (⋃ i,T i)=S ∧ (∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) ∧
    (∀ i j, i≠j → ∀ v : Plane, T j≠(fun x => x+v) '' T i) ∧
    ∃ (p : Plane) (J : Fin 6 ↪ Fin n), ∀ j, p ∈ (T (J j)).extremePoints ℝ

/-- The six lattice witnesses give six distinct Euclidean triangles with the same vertex. -/
theorem SixBoard.geometric {n : ℕ} (h : SixBoard n) : HasPerfectSixfoldDissection n := by
  classical
  obtain ⟨D,t,u,rest,len,b,x,y,f,member,inj,vertex⟩ := h
  let L := rows D t u rest
  have hn : L.length = n := by simpa [L,rows] using len
  rw [← hn]
  have hd : 0 < D := by have g := b.gap (rootTile t) (by simp [rows]); omega
  obtain ⟨outer,shapes,cover,apart,perfect⟩ := b.certified.physical hd
  have mem (i : Fin 6) : f i ∈ L := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member i))
  choose J eq using fun i => (List.mem_iff_get (l:=L)).mp (mem i)
  have distinct : Function.Injective J := by
    intro i j same
    apply inj
    exact congrArg Tile.d ((eq i).symm.trans ((congrArg L.get same).trans (eq j)))
  refine ⟨D,_,_,_,outer,shapes,cover,apart,perfect,Pt x y,⟨J,distinct⟩,?_⟩
  intro i
  change Pt x y ∈ (tileRegion (L.get (J i))).extremePoints ℝ
  rw [eq i]
  exact vertex_extreme (f i) (b.nonzero _ (mem i)) x y (vertex i)

end TriLower.TwoTile
