import RepeatedDoubleSeam

open Fig8 TriLower.LatticeTable
namespace TriLower.Shell32

private theorem row_corners {n V : ℕ} (pos : 0<V) (U : Fin n → Tile) :
    let T := unitPatch V tiles 25 U
    ∃ (i j : Fin (32+n)) (t u : ℕ), T i=TwoTile.rootTile t ∧
      T j=TwoTile.apexTile (1200*V) u ∧ 0<t ∧ 0<u ∧ 3*t=1200*V := by
  refine ⟨Fin.castAdd n (0:Fin 32),Fin.castAdd n (2:Fin 32),400*V,660*V,?_,?_,
    Nat.mul_pos (by decide) pos,Nat.mul_pos (by decide) pos,by omega⟩
  · rw [unitPatch_outer]
    change tileScale V ⟨0,0,400⟩=TwoTile.rootTile (400*V)
    simp [tileScale,TwoTile.rootTile,mul_comm]
  · rw [unitPatch_outer]
    change tileScale V ⟨0,540,660⟩=TwoTile.apexTile (1200*V) (660*V)
    simp [tileScale,TwoTile.apexTile]
    constructor <;> ring

theorem step32_corners {n k : ℕ} (B : Shell17.Primed n k) :
    ∃ (i j : Fin (32+n)) (t u : ℕ), (step32 B).tiles i=TwoTile.rootTile t ∧
      (step32 B).tiles j=TwoTile.apexTile (step32 B).scale u ∧
      0<t ∧ 0<u ∧ 3*t=(step32 B).scale :=
  row_corners B.pos (fun j => tileScale 3 (B.tiles j))

theorem prime32_corners {n : ℕ} (B : MarkedTable n 0) (narrow : ∀ i,3*(B.tiles i).d.natAbs<2*B.scale) :
    ∃ (i j : Fin (32+n)) (t u : ℕ), (prime32 B narrow).tiles i = TwoTile.rootTile t ∧
      (prime32 B narrow).tiles j = TwoTile.apexTile (prime32 B narrow).scale u ∧
      0<t ∧ 0<u ∧ 3*t=(prime32 B narrow).scale :=
  row_corners B.pos (fun j => tileScale 3 (B.tiles j))

end TriLower.Shell32
#print axioms TriLower.Shell32.step32_corners
#print axioms TriLower.Shell32.prime32_corners
