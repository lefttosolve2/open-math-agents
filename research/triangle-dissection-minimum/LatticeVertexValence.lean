import LatticeDissectionEdges
import PhysicalLatticeTable

/-! The six oriented corner sectors bound the number of lattice tiles incident at a vertex. -/

open Fig8 TriLower.LatticeTable
namespace TriLower.DissectionEdges

/-- Sign of the width and position among the three corners specify one of six angular sectors. -/
private def sector (q : Tile) (x y : ℤ) : Fin 6 :=
  if 0 ≤ q.d then (if x ≠ q.a then 1 else if y ≠ q.b then 2 else 0)
  else (if x ≠ q.a then 4 else if y ≠ q.b then 5 else 3)

set_option maxHeartbeats 1000000 in
private theorem sector_ne {q r : Tile} {x y : ℤ} (dq : q.d ≠ 0) (dr : r.d ≠ 0)
    (apart : Separated q r) (hq : atVertex q x y) (hr : atVertex r x y) : sector q x y ≠ sector r x y := by
  intro same
  rcases q with ⟨a,b,d⟩
  rcases r with ⟨A,B,e⟩
  dsimp only [atVertex,sector,Separated] at *
  rcases hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals rcases hr with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  all_goals by_cases hd : 0 ≤ d <;> by_cases he : 0 ≤ e
  all_goals simp only [hd,he,if_true,if_false] at same
  all_goals split_ifs at same <;> (first | contradiction | norm_num at same) <;> omega

/-- At most six tiles of a certified lattice dissection have the chosen coordinate vertex. -/
theorem at_most_six_vertices {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (x y : ℤ) :
    Fintype.card {i : Fin n // atVertex (T i) x y} ≤ 6 := by
  let f (i : {i : Fin n // atVertex (T i) x y}) := sector (T i.val) x y
  have injective : Function.Injective f := by
    intro i j same
    by_contra different
    have ne : i.val ≠ j.val := fun h => different (Subtype.ext h)
    exact sector_ne (C.nonzero _) (C.nonzero _) (C.separated _ _ ne) i.property j.property same
  simpa using Fintype.card_le_of_injective f injective


private theorem coordinates {a b c d : ℤ} (h : Pt a b = Pt c d) : a=c ∧ b=d := by
  constructor
  · exact_mod_cast (show (a:ℝ) = (c:ℝ) by simpa using congrArg U h)
  · exact_mod_cast (show (b:ℝ) = (d:ℝ) by simpa using congrArg V h)

/-- The three explicit coordinate corners exhaust the extreme points of the physical triangle. -/
theorem extreme_points_eq_vertices (q : Tile) (nz : q.d ≠ 0) :
    (tileRegion q).extremePoints ℝ = {Pt q.a q.b,Pt (q.a+q.d:ℤ) q.b,Pt q.a (q.b+q.d:ℤ)} := by
  let P := Pt q.a q.b
  let Q := Pt (q.a+q.d:ℤ) q.b
  let R := Pt q.a (q.b+q.d:ℤ)
  let Z : Set OMA.S_oeis_a290653.Plane := {P,Q,R}
  have sub : Z ⊆ (tileRegion q).extremePoints ℝ := by
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact vertex_extreme q nz _ _ (Or.inl ⟨rfl,rfl⟩)
    · exact vertex_extreme q nz _ _ (Or.inr (Or.inl ⟨rfl,rfl⟩))
    · exact vertex_extreme q nz _ _ (Or.inr (Or.inr ⟨rfl,rfl⟩))
  have three : Z.encard=3 := by
    refine Set.encard_eq_three.mpr ⟨P,Q,R,?_,?_,?_,rfl⟩
    · intro e; have h := (coordinates e).1; omega
    · intro e; have h := (coordinates e).2; omega
    · intro e; have h := (coordinates e).1; omega
  have rn : (q.d:ℝ) ≠ 0 := by exact_mod_cast nz
  obtain ⟨_,A,B,C,_,_,_,hull⟩ := equilateral q.a q.b q.d rn
  have upper : (tileRegion q).extremePoints ℝ ⊆ {A,B,C} := by
    unfold tileRegion
    rw [hull]
    exact extremePoints_convexHull_subset
  have small := Set.encard_le_encard upper
  have triple := Set.encard_insert_le ({B,C} : Set OMA.S_oeis_a290653.Plane) A
  have pair := Set.encard_insert_le ({C} : Set OMA.S_oeis_a290653.Plane) B
  have le : ((tileRegion q).extremePoints ℝ).encard ≤ Z.encard := by
    rw [three]
    exact small.trans (triple.trans ((add_le_add_left pair 1).trans (by norm_num)))
  have fin : Z.Finite := ((Set.finite_singleton R).insert Q).insert P
  exact (fin.eq_of_subset_of_encard_le sub le).symm

/-- Lattice vertex incidence is equivalent to geometric extreme-point incidence. -/
theorem extreme_iff_atVertex (q : Tile) (nz : q.d ≠ 0) (x y : ℤ) :
    Pt x y ∈ (tileRegion q).extremePoints ℝ ↔ atVertex q x y := by
  constructor
  · rw [extreme_points_eq_vertices q nz]
    rintro (h | h | h)
    · exact Or.inl (coordinates h)
    · exact Or.inr (Or.inl (coordinates h))
    · exact Or.inr (Or.inr (coordinates h))
  · exact vertex_extreme q nz x y

/-- At most six distinct geometric tile regions of a certified table have any chosen point as a vertex. -/
theorem at_most_six_extreme_points {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    (p : OMA.S_oeis_a290653.Plane) : Nat.card {i : Fin n // p ∈ (tileRegion (T i)).extremePoints ℝ} ≤ 6 := by
  classical
  by_cases existsCorner : ∃ i, p ∈ (tileRegion (T i)).extremePoints ℝ
  · obtain ⟨i,hi⟩ := existsCorner
    rw [extreme_points_eq_vertices (T i) (C.nonzero i)] at hi
    have lattice : ∃ x y : ℤ, p=Pt x y := by
      rcases hi with h | h | h <;> exact ⟨_,_,h⟩
    obtain ⟨x,y,rfl⟩ := lattice
    let f (j : {i : Fin n // Pt x y ∈ (tileRegion (T i)).extremePoints ℝ}) :
        {i : Fin n // atVertex (T i) x y} := ⟨j.val,(extreme_iff_atVertex _ (C.nonzero _) x y).mp j.property⟩
    have injective : Function.Injective f := fun i j h => Subtype.ext (congrArg (fun v : {i : Fin n // atVertex (T i) x y} => v.val) h)
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective f injective).trans (at_most_six_vertices C x y)
  · have : IsEmpty {i : Fin n // p ∈ (tileRegion (T i)).extremePoints ℝ} :=
      ⟨fun i => existsCorner ⟨i.val,i.property⟩⟩
    simp

end TriLower.DissectionEdges
