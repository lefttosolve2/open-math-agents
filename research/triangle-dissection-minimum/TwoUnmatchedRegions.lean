import PhysicalLatticeTable

open Fig8 TriLower.LatticeTable
namespace TriLower.TwoUnmatched

/-- Rotate the outer triangle cyclically in triangular-lattice coordinates. -/
def rotate (D : ℕ) (q : Tile) : Tile := ⟨q.b, D-q.a-q.b-q.d, q.d⟩

theorem inside_rotate (D : ℕ) (q : Tile) (x y : ℝ) :
    inside (rotate D q) y (D-x-y) ↔ inside q x y := by
  unfold inside rotate
  push_cast
  split_ifs <;> constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

def Normalized (D : ℕ) (A B : Tile) : Prop :=
  A.a=0 ∧ A.b=0 ∧ 0≤B.a ∧ 0≤B.b ∧ B.a+B.b=A.d ∧ A.d+B.d=D

/-- Two upright tiles whose sides sum to the outer side admit corner normal form.
After rotating and ordering the two tiles they are (0,0,t) and (h,t-h,D-t). -/
theorem normalize {D : ℕ} {A B : Tile} (ha : Bounded D A) (hb : Bounded D B)
    (sa : 0<A.d) (sb : 0<B.d) (h : Separated A B) (total : A.d+B.d=D) :
    ∃ j : ℕ, j<3 ∧
      (Normalized D ((rotate D)^[j] A) ((rotate D)^[j] B) ∨
       Normalized D ((rotate D)^[j] B) ((rotate D)^[j] A)) := by
  simp only [Bounded, min_eq_left sa.le, max_eq_right sa.le, min_eq_left sb.le,
    max_eq_right sb.le, add_zero] at ha hb
  simp only [Separated, min_eq_left sa.le, max_eq_right sa.le, min_eq_left sb.le,
    max_eq_right sb.le, add_zero] at h
  rcases ha with ⟨aa,ab,ac⟩
  rcases hb with ⟨ba,bb,bc⟩
  rcases h with h|h|h|h|h|h
  · refine ⟨1,by decide,Or.inr ?_⟩
    simp [Normalized,rotate]
    omega
  · refine ⟨1,by decide,Or.inl ?_⟩
    simp [Normalized,rotate]
    omega
  · refine ⟨2,by decide,Or.inr ?_⟩
    simp [Normalized,rotate,Function.iterate_succ_apply']
    omega
  · refine ⟨2,by decide,Or.inl ?_⟩
    simp [Normalized,rotate,Function.iterate_succ_apply']
    omega
  · refine ⟨0,by decide,Or.inl ?_⟩
    simp [Normalized]
    omega
  · refine ⟨0,by decide,Or.inr ?_⟩
    simp [Normalized]
    omega

/-- The coordinates (x,x+y-t) turn this closed parallelogram into a rectangle. -/
def chamber (h u t x y : ℝ) : Prop := 0≤x ∧ x≤h ∧ 0≤x+y-t ∧ x+y-t≤u

theorem chamber_is_rectangle (h u t x y : ℝ) :
    chamber h u t x y ↔ (x,x+y-t) ∈ Set.Icc (0:ℝ) h ×ˢ Set.Icc (0:ℝ) u := by
  simp [chamber, and_assoc, and_left_comm, and_comm]

/-- The outer triangle is the union of the two normalized upright triangles and two
parallelograms, with dimensions h by D-t and (t-h) by D-t. -/
theorem board_decomposition {D : ℕ} {A B : Tile} (hn : Normalized D A B)
    (sa : 0<A.d) (sb : 0<B.d) (x y : ℝ) :
    (0≤x ∧ 0≤y ∧ x+y≤D) ↔
    inside A x y ∨ inside B x y ∨
    chamber B.a B.d A.d x y ∨ chamber B.b B.d A.d y x := by
  rcases hn with ⟨aa,ab,ba,bb,split,tot⟩
  have hba : 0≤(B.a:ℝ) := by exact_mod_cast ba
  have hbb : 0≤(B.b:ℝ) := by exact_mod_cast bb
  have ht : (B.a:ℝ)+B.b=A.d := by exact_mod_cast split
  have hD : (A.d:ℝ)+B.d=D := by exact_mod_cast tot
  simp only [inside,if_pos sa.le,if_pos sb.le,aa,ab,Int.cast_zero,zero_add,chamber]
  constructor
  · rintro ⟨xx,yy,xy⟩
    by_cases low : x+y≤A.d
    · exact Or.inl ⟨xx,yy,low⟩
    by_cases left : x≤B.a
    · exact Or.inr (Or.inr (Or.inl ⟨xx,left,by linarith,by linarith⟩))
    by_cases right : y≤B.b
    · exact Or.inr (Or.inr (Or.inr ⟨yy,right,by linarith,by linarith⟩))
    exact Or.inr (Or.inl ⟨by linarith,by linarith,by linarith⟩)
  · have hbpos : 0<(B.d:ℝ) := by exact_mod_cast sb
    rintro (⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r,s⟩|⟨p,q,r,s⟩) <;>
      exact ⟨by linarith,by linarith,by linarith⟩

/-- The two closed parallelograms meet only at the single contact point. -/
theorem chambers_touch {a b u x y : ℝ} (ha : 0≤a) (hb : 0≤b) (hu : 0≤u) :
    chamber a u (a+b) x y ∧ chamber b u (a+b) y x ↔ x=a ∧ y=b := by
  constructor
  · rintro ⟨⟨_,p,q,_⟩,⟨_,r,_,_⟩⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    unfold chamber
    exact ⟨⟨ha,le_rfl,by linarith,by linarith⟩,⟨hb,le_rfl,by linarith,by linarith⟩⟩

end TriLower.TwoUnmatched
