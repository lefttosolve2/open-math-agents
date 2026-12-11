import TwoUnmatchedRegions
import ChamberLozenges
import JunctionRayFibres

namespace TriLower.TwoUnmatched
open Fig8 TriLower.LatticeTable TriLower.JunctionRay

/-- The other half of a rhombus formed across a full edge of an upright tile. -/
def partner (g : Axes) (q : Tile) : Tile :=
  match g with
  | .xy => ⟨q.a+q.d,q.b+q.d,-q.d⟩
  | .xw => ⟨q.a+q.d,q.b,-q.d⟩
  | .yw => ⟨q.a,q.b+q.d,-q.d⟩

def shape (g : Axes) (q : Tile) : Lozenge :=
  match g with
  | .xy => ⟨g,q.a,q.b,q.d.toNat⟩
  | .xw => ⟨g,q.a,q.a+q.b,q.d.toNat⟩
  | .yw => ⟨g,q.b,q.a+q.b,q.d.toNat⟩

/-- An opposite-width endpoint coincidence with distinct corner labels determines
the entire common edge and one of the three possible rhombi. -/
theorem partner_of_hit {q v : Tile} {r s : Fin 3} (rs : r≠s)
    (opp : q.d = -v.d) (hit : corner q r=corner v s) :
    ∃ g : Axes, v=partner g q := by
  have coords : (corner q r).1=(corner v s).1 ∧ (corner q r).2=(corner v s).2 :=
    ⟨congrArg Prod.fst hit,congrArg Prod.snd hit⟩
  rcases q with ⟨a,b,t⟩
  rcases v with ⟨c,e,z⟩
  fin_cases r <;> fin_cases s <;> simp [corner] at coords rs opp <;>
    first
    | exact ⟨.xy,by simp [partner]; omega⟩
    | exact ⟨.xw,by simp [partner]; omega⟩
    | exact ⟨.yw,by simp [partner]; omega⟩

/-- Every remaining tile is on or above the contact line and entirely in one chamber. -/
theorem tile_chamber {D : ℕ} {A B q : Tile} (nf : Normalized D A B)
    (pa : 0<A.d) (pb : 0<B.d) (nz : q.d≠0) (bound : Bounded D q)
    (sa : Separated A q) (sb : Separated B q) :
    A.d ≤ q.a+q.b+min 0 q.d ∧
      (q.a+max 0 q.d ≤ B.a ∨ q.b+max 0 q.d ≤ B.b) := by
  rcases nf with ⟨a,b,ba,bb,ab,total⟩
  simp only [Separated,min_eq_left pa.le,max_eq_right pa.le,min_eq_left pb.le,max_eq_right pb.le,
    a,b,zero_add,add_zero] at sa sb
  by_cases s : 0≤q.d
  · simp only [Bounded,min_eq_left s,max_eq_right s,add_zero] at bound sa sb ⊢
    omega
  · have s' := le_of_not_ge s
    simp only [Bounded,min_eq_right s',max_eq_left s',add_zero] at bound sa sb ⊢
    omega

/-- A paired inverted tile belongs to the chamber selected by its upright partner. -/
theorem full_pair_chamber {D : ℕ} {A B q : Tile} (g : Axes) (nf : Normalized D A B)
    (pa : 0<A.d) (pb : 0<B.d) (pq : 0<q.d)
    (bq : Bounded D q) (bv : Bounded D (partner g q))
    (aq : Separated A q) (bq' : Separated B q)
    (av : Separated A (partner g q)) (bv' : Separated B (partner g q)) :
    (q.a+q.d ≤ B.a ∧ (partner g q).a ≤ B.a) ∨
    (q.b+q.d ≤ B.b ∧ (partner g q).b ≤ B.b) := by
  have sol := tile_chamber nf pa pb pq.ne' bq aq bq'
  have pd : (partner g q).d=-q.d := by cases g <;> rfl
  have inv := tile_chamber nf pa pb (show (partner g q).d≠0 by omega) bv av bv'
  simp only [min_eq_left pq.le,max_eq_right pq.le,add_zero] at sol
  have split := nf.2.2.2.2.1
  cases g <;> simp [partner,max_eq_left (show -q.d≤0 by omega)] at inv ⊢ <;> omega

def Lozenge.contains (r : Lozenge) (x y : ℝ) : Prop :=
  let I := fun (a : ℤ) (z : ℝ) => (a:ℝ)≤z ∧ z≤(a:ℝ)+r.side
  match r.axes with
  | .xy => I r.a x ∧ I r.b y
  | .xw => I r.a x ∧ I r.b (x+y)
  | .yw => I r.a y ∧ I r.b (x+y)

theorem shape_occupancy (g : Axes) {q : Tile} (pos : 0<q.d) (x y : ℝ) :
    (shape g q).contains x y ↔ inside q x y ∨ inside (partner g q) x y := by
  have neg : ¬ 0≤ -q.d := by omega
  have cast : (q.d.toNat : ℝ) = (q.d:ℝ) := by exact_mod_cast Int.toNat_of_nonneg pos.le
  have spos : (0:ℝ) < q.d := by exact_mod_cast pos
  cases g <;> simp only [shape,Lozenge.contains,inside,partner,if_pos pos.le,if_neg neg,
    cast,Int.cast_add,Int.cast_neg] <;> grind

/-- The algebraic quarter-grid predicate agrees with occupancy of the closed geometric lozenge. -/
theorem covers_iff_contains (r : Lozenge) (X Y : ℤ) :
    r.covers X Y ↔ r.contains ((X:ℝ)/4) ((Y:ℝ)/4) := by
  have cv (a : ℤ) (s : ℕ) (v : ℤ) : band a s v ↔
      (a:ℝ)≤(v:ℝ)/4 ∧ (v:ℝ)/4≤(a:ℝ)+s := by
    rw [le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
    change (4*a≤v ∧ v≤4*(a+s)) ↔ _
    rw [mul_comm (a:ℝ),mul_comm ((a:ℝ)+s)]
    norm_cast
  cases r with
  | mk g a b d =>
    cases g <;> simp only [Lozenge.contains,Lozenge.covers,←add_div,←Int.cast_add,cv]

end TriLower.TwoUnmatched
