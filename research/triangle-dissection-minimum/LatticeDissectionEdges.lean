import LatticeTileCertificate
import Corner

open Fig8 Set Metric OMA.S_oeis_a290653

namespace TriLower.DissectionEdges

/-- The coordinates along those tile sides lying on the lattice line U = x.
The endpoints of that side of tile (a,b,d) are Pt a b and Pt a (b+d). -/
def verticalSides {n : ℕ} (T : Fin n → Tile) (x : ℤ) : Set ℝ :=
  {y | ∃ i, (T i).a = x ∧ (min (T i).b ((T i).b+(T i).d) : ℤ) ≤ y ∧
    y ≤ (max (T i).b ((T i).b+(T i).d) : ℤ)}

def atVertex (z : Tile) (x y : ℤ) : Prop :=
  (x=z.a ∧ y=z.b) ∨ (x=z.a+z.d ∧ y=z.b) ∨ (x=z.a ∧ y=z.b+z.d)

instance (z : Tile) (x y : ℤ) : Decidable (atVertex z x y) := by unfold atVertex; infer_instance

private theorem distance_squared (a b c d : ℝ) :
    dist (Pt a b) (Pt c d) ^ 2 = (a-c)^2+(a-c)*(b-d)+(b-d)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  change (a+b/2-(c+d/2))^2 + (Real.sqrt 3*b/2-Real.sqrt 3*d/2)^2 = _
  linear_combination ((b-d)^2/4) * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

private theorem extreme_of_diameter {s : ℝ} {T : Set Plane} {p q : Plane}
    (shape : IsEquilateralTriangle s T) (hp : p∈T) (hq : q∈T) (h : dist p q = s) :
    p ∈ T.extremePoints ℝ := by
  obtain ⟨hs,A,B,C,ab,bc,ca,rfl⟩ := shape
  have sub : convexHull ℝ {A,B,C} ⊆ closedBall q s := fun _ hz =>
    TriLower.dist_le_side hs.le ab bc ca hz hq
  exact inter_extremePoints_subset_extremePoints_of_subset sub
    ⟨hp, StrictConvexSpace.sphere_subset_extremePoints_closedBall q hs.ne' h⟩

/-- Each of the three coordinate vertices is an actual extreme point in the Euclidean plane. -/
theorem vertex_extreme (z : Tile) (nz : z.d ≠ 0) (x y : ℤ) (v : atVertex z x y) :
    Pt x y ∈ (reg z.a z.b z.d).extremePoints ℝ := by
  let a : ℝ := z.a
  let b : ℝ := z.b
  let d : ℝ := z.d
  have nd : d ≠ 0 := by change (z.d:ℝ) ≠ 0; exact_mod_cast nz
  have vv : Pt a b ∈ reg a b d ∧ Pt (a+d) b ∈ reg a b d ∧ Pt a (b+d) ∈ reg a b d := by
    by_cases h : 0 ≤ d <;> simp only [reg, Set.mem_ofPred_eq, h, ↓reduceIte, U_Pt, V_Pt]
    all_goals repeat' apply And.intro
    all_goals linarith
  have ex {p q : Plane} (hp : p∈reg a b d) (hq : q∈reg a b d) (hh : dist p q ^2=d^2) :
      p ∈ (reg a b d).extremePoints ℝ := by
    apply extreme_of_diameter (equilateral a b d nd) hp hq
    nlinarith [dist_nonneg (x:=p) (y:=q), abs_nonneg d, sq_abs d]
  rcases v with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ex vv.1 vv.2.1 (by rw [distance_squared]; ring)
  · push_cast
    exact ex vv.2.1 vv.1 (by rw [distance_squared]; ring)
  · push_cast
    exact ex vv.2.2 vv.1 (by rw [distance_squared]; ring)

end TriLower.DissectionEdges
