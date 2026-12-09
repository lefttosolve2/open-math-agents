import TwoTileBoard

/-! Arithmetic of the reflected old tiles and three new triangles in a two-tile enlargement. -/

open Fig8 TriLower.LatticeTable
namespace TriLower.TwoTile

def reflect (D : ℕ) (z : Tile) : Tile := ⟨z.a,(D:ℤ)-z.a-z.b-z.d,z.d⟩
def rightTile (D t : ℕ) : Tile := ⟨D,0,(D:ℤ)-t⟩
def downTile (D t : ℕ) : Tile := ⟨D,(D:ℤ)-t,(t:ℤ)-D⟩

theorem reflect_apexTile (D u : ℕ) : reflect D (apexTile D u) = rootTile u := by
  simp [reflect,apexTile,rootTile]

theorem separated_symm {x y : Tile} (h : Separated x y) : Separated y x := by
  unfold Separated at *
  tauto

theorem separated_reflect_iff (D : ℕ) (x y : Tile) :
    Separated (reflect D x) (reflect D y) ↔ Separated x y := by
  by_cases hx : 0 ≤ x.d <;> by_cases hy : 0 ≤ y.d <;>
    simp only [Separated,reflect,min_def,max_def] <;> split_ifs <;> omega

theorem pairwise_reflect {D : ℕ} {tiles : List Tile}
    (hs : tiles.Pairwise (fun x y => x.d ≠ y.d ∧ Separated x y)) :
    (tiles.map (reflect D)).Pairwise (fun x y => x.d ≠ y.d ∧ Separated x y) := by
  rw [List.pairwise_map]
  exact hs.imp (fun {x y} h => ⟨h.1,(separated_reflect_iff D x y).mpr h.2⟩)

theorem root_trapezoid {D t : ℕ} {z : Tile} (bound : Bounded D z) (nz : z.d ≠ 0)
    (sep : Separated (rootTile t) z) : (t:ℤ) ≤ z.a+z.b+min 0 z.d := by
  simp only [Bounded,Separated,rootTile] at *
  omega

theorem reflect_step_bounds {D t : ℕ} {z : Tile} (ht : t ≤ D) (bound : Bounded D z) :
    Bounded (2*D-t) (reflect D z) := by
  simp only [Bounded,reflect] at *
  rw [Nat.cast_sub (by omega : t ≤ 2*D)]
  push_cast
  omega

theorem reflect_step_apart {D t : ℕ} {z : Tile} (ht : t ≤ D) (bound : Bounded D z)
    (trap : (t:ℤ) ≤ z.a+z.b+min 0 z.d) :
    Separated (reflect D z) (apexTile (2*D-t) D) ∧
    Separated (reflect D z) (rightTile D t) ∧ Separated (reflect D z) (downTile D t) := by
  simp only [Separated,Bounded,reflect,apexTile,rightTile,downTile] at *
  rw [Nat.cast_sub (by omega : t ≤ 2*D)]
  push_cast
  refine ⟨Or.inr (Or.inr (Or.inl ?_)),Or.inl ?_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩ <;> omega

theorem step_new_bounds {D t : ℕ} (ht : t ≤ D) :
    Bounded (2*D-t) (apexTile (2*D-t) D) ∧
    Bounded (2*D-t) (rightTile D t) ∧ Bounded (2*D-t) (downTile D t) := by
  simp only [Bounded,apexTile,rightTile,downTile]
  rw [Nat.cast_sub (by omega : t ≤ 2*D)]
  push_cast
  omega

theorem step_new_apart {D t : ℕ} (ht : t ≤ D) :
    Separated (apexTile (2*D-t) D) (rightTile D t) ∧
    Separated (apexTile (2*D-t) D) (downTile D t) ∧
    Separated (rightTile D t) (downTile D t) := by
  simp only [Separated,apexTile,rightTile,downTile]
  rw [Nat.cast_sub (by omega : t ≤ 2*D)]
  push_cast
  refine ⟨Or.inl ?_,Or.inr (Or.inr (Or.inr (Or.inl ?_))),Or.inr (Or.inl ?_)⟩ <;> omega

end TriLower.TwoTile
#print axioms TriLower.TwoTile.reflect_step_apart
#print axioms TriLower.TwoTile.step_new_apart
