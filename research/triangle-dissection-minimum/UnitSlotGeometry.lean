import PhysicalLatticeTable
import LatticeDissectionEdges

/-! Integer coordinate transformations for inserting a triangular table into an upright unit tile. -/

open Fig8 TriLower.DissectionEdges
namespace TriLower.LatticeTable

def tileScale (V : ℕ) (q : Tile) : Tile := ⟨(V:ℤ)*q.a,(V:ℤ)*q.b,(V:ℤ)*q.d⟩
def tileShift (a b : ℤ) (q : Tile) : Tile := ⟨a+q.a,b+q.b,q.d⟩

private theorem min_scale (V : ℕ) (d : ℤ) : min 0 ((V:ℤ)*d) = V*min 0 d := by
  rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg V),mul_zero]
private theorem max_scale (V : ℕ) (d : ℤ) : max 0 ((V:ℤ)*d) = V*max 0 d := by
  rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg V),mul_zero]

theorem atVertex_scale {q : Tile} {x y : ℤ} (V : ℕ) (h : atVertex q x y) :
    atVertex (tileScale V q) ((V:ℤ)*x) ((V:ℤ)*y) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [atVertex,tileScale,mul_add]

theorem atVertex_shift {q : Tile} {x y : ℤ} (a b : ℤ) (h : atVertex q x y) :
    atVertex (tileShift a b q) (a+x) (b+y) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [atVertex,tileShift,add_assoc]

theorem scale_bounded {D V : ℕ} {q : Tile} (h : Bounded D q) (hv : 0<V) :
    Bounded (D*V) (tileScale V q) := by
  have hp : (0:ℤ)<V := by exact_mod_cast hv
  simp only [Bounded,tileScale,min_scale,max_scale,←mul_add,Nat.cast_mul] at *
  rw [mul_comm (D:ℤ) _]
  exact ⟨mul_nonneg hp.le h.1,mul_nonneg hp.le h.2.1,mul_le_mul_of_nonneg_left h.2.2 hp.le⟩

theorem scale_separated {V : ℕ} {q r : Tile} (h : Separated q r) (hv : 0<V) :
    Separated (tileScale V q) (tileScale V r) := by
  have hp : (0:ℤ)<V := by exact_mod_cast hv
  simpa only [Separated,tileScale,min_scale,max_scale,←mul_add,mul_le_mul_iff_right₀ hp] using h

theorem shift_separated {q r : Tile} (a b : ℤ) (h : Separated q r) :
    Separated (tileShift a b q) (tileShift a b r) := by
  unfold Separated at *; dsimp [tileShift]; omega

/-- The three coordinate intervals of an inner row lie inside those of the replaced row. -/
def TileEnclosed (q h : Tile) : Prop :=
  h.a+min 0 h.d ≤ q.a+min 0 q.d ∧ q.a+max 0 q.d ≤ h.a+max 0 h.d ∧
  h.b+min 0 h.d ≤ q.b+min 0 q.d ∧ q.b+max 0 q.d ≤ h.b+max 0 h.d ∧
  h.a+h.b+min 0 h.d ≤ q.a+q.b+min 0 q.d ∧ q.a+q.b+max 0 q.d ≤ h.a+h.b+max 0 h.d

theorem unit_shift_enclosed {q h : Tile} {V : ℕ} (hp : h.d=1) (insideQ : Bounded V q) :
    TileEnclosed (tileShift (V*h.a) (V*h.b) q) (tileScale V h) := by
  unfold Bounded at insideQ
  simp [TileEnclosed,tileShift,tileScale,hp]
  omega

theorem TileEnclosed.bounded {q h : Tile} {S : ℕ} (e : TileEnclosed q h) (hS : Bounded S h) : Bounded S q := by
  unfold TileEnclosed at e; unfold Bounded at *; omega

theorem TileEnclosed.separated_right {q h r : Tile} (e : TileEnclosed q h) (s : Separated r h) : Separated r q := by
  unfold TileEnclosed at e; unfold Separated at *; omega

theorem separated_reverse {q r : Tile} (s : Separated r q) : Separated q r := by
  unfold Separated at *; tauto

theorem scale_inside {q : Tile} {x y : ℝ} {V : ℕ} (hv : 0<V) (h : inside q x y) :
    inside (tileScale V q) ((V:ℝ)*x) ((V:ℝ)*y) := by
  have vi : (0:ℤ)<V := by exact_mod_cast hv
  have vr : (0:ℝ)<V := by exact_mod_cast hv
  simpa only [tileScale,inside,mul_nonneg_iff_of_pos_left vi,Int.cast_mul,Int.cast_natCast,
    ←mul_add,mul_le_mul_iff_right₀ vr] using h

theorem shift_inside {q : Tile} {x y : ℝ} (a b : ℤ) (h : inside q x y) :
    inside (tileShift a b q) ((a:ℝ)+x) ((b:ℝ)+y) := by
  by_cases sign : 0 ≤ q.d <;> simp only [inside,tileShift,sign,if_true,if_false,Int.cast_add] at *
  all_goals obtain ⟨_,_,_⟩ := h; exact ⟨by linarith,by linarith,by linarith⟩

end TriLower.LatticeTable
