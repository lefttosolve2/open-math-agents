import LatticeTileCertificate

open Fig8
namespace TriLower.LatticeTable

/-- Strict inequalities for the interior in the two unnormalized lattice coordinates. -/
def StrictInside (t : Tile) (x y : ℝ) : Prop :=
  if 0 ≤ t.d then t.a < x ∧ t.b < y ∧ x+y < (t.a:ℝ)+t.b+t.d
  else x < t.a ∧ y < t.b ∧ (t.a:ℝ)+t.b+t.d < x+y

private theorem twoLower {a b z A B Z : ℝ}
    (h : max a A + max b B < min z Z) :
    ∃ x y : ℝ, (a<x ∧ b<y ∧ x+y<z) ∧ (A<x ∧ B<y ∧ x+y<Z) := by
  let t := (min z Z - max a A - max b B)/3
  refine ⟨max a A+t,max b B+t,?_⟩
  dsimp [t]
  have h1 := le_max_left a A
  have h2 := le_max_right a A
  have h3 := le_max_left b B
  have h4 := le_max_right b B
  have h5 := min_le_left z Z
  have h6 := min_le_right z Z
  exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩

private theorem mixed {a b z A B Z : ℝ}
    (hx : a<A) (hy : b<B) (hz : Z<z) (h1 : a+b<z) (h2 : Z<A+B) :
    ∃ x y : ℝ, (a<x ∧ b<y ∧ x+y<z) ∧ (x<A ∧ y<B ∧ Z<x+y) := by
  have bounds : max (a+b) Z < min z (A+B) :=
    max_lt (lt_min h1 (add_lt_add hx hy)) (lt_min hz h2)
  obtain ⟨t,l,r⟩ := exists_between bounds
  obtain ⟨lt1,lt2⟩ := max_lt_iff.mp l
  obtain ⟨gt1,gt2⟩ := lt_min_iff.mp r
  obtain ⟨x,lo,hi⟩ := exists_between (show max a (t-B) < min A (t-b) by
    exact max_lt (lt_min hx (by linarith)) (lt_min (by linarith) (by linarith)))
  obtain ⟨l1,l2⟩ := max_lt_iff.mp lo
  obtain ⟨r1,r2⟩ := lt_min_iff.mp hi
  exact ⟨x,t-x,⟨l1,by linarith,by linarith⟩,r1,by linarith,by linarith⟩

/-- If no row-axis separates two nondegenerate tiles, their interiors overlap. -/
theorem strict_overlap_of_not_separated (p q : Tile) (hp : p.d ≠ 0) (hq : q.d ≠ 0)
    (h : ¬ Separated p q) : ∃ x y : ℝ, StrictInside p x y ∧ StrictInside q x y := by
  rcases p with ⟨a,b,d⟩; rcases q with ⟨A,B,e⟩
  change d ≠ 0 at hp; change e ≠ 0 at hq
  unfold Separated at h
  simp only at h
  push Not at h
  obtain ⟨s1,s2,s3,s4,s5,s6⟩ := h
  rcases lt_or_gt_of_ne hp with hd|hd <;> rcases lt_or_gt_of_ne hq with he|he
  · simp only [StrictInside, min_eq_right hd.le, max_eq_left hd.le, if_neg (not_le.mpr hd), min_eq_right he.le, max_eq_left he.le, if_neg (not_le.mpr he), add_zero] at *
    have g1 : ((A:ℝ)+(e:ℝ)) < (a:ℝ) := by exact_mod_cast s1
    have g2 : ((a:ℝ)+(d:ℝ)) < (A:ℝ) := by exact_mod_cast s2
    have g3 : ((B:ℝ)+(e:ℝ)) < (b:ℝ) := by exact_mod_cast s3
    have g4 : ((b:ℝ)+(d:ℝ)) < (B:ℝ) := by exact_mod_cast s4
    have g5 : (((A:ℝ)+(B:ℝ))+(e:ℝ)) < ((a:ℝ)+(b:ℝ)) := by exact_mod_cast s5
    have g6 : (((a:ℝ)+(b:ℝ))+(d:ℝ)) < ((A:ℝ)+(B:ℝ)) := by exact_mod_cast s6
    have dd : (d:ℝ)<0 := by exact_mod_cast hd
    have ee : (e:ℝ)<0 := by exact_mod_cast he
    obtain ⟨x,y,⟨l,m,h⟩,⟨L,M,H⟩⟩ := twoLower (a:=-(a:ℝ)) (A:=-(A:ℝ)) (b:=-(b:ℝ)) (B:=-(B:ℝ)) (z:=-((a:ℝ)+b+d)) (Z:=-((A:ℝ)+B+e)) (by
      rcases max_cases (-(a:ℝ)) (-A) with ⟨ma,_⟩|⟨ma,_⟩ <;> rcases max_cases (-(b:ℝ)) (-B) with ⟨mb,_⟩|⟨mb,_⟩ <;> rw [ma,mb] <;> apply lt_min <;> linarith)
    exact ⟨-x,-y,⟨by linarith,by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩
  · simp only [StrictInside, min_eq_right hd.le, max_eq_left hd.le, if_neg (not_le.mpr hd), min_eq_left he.le, max_eq_right he.le, if_pos he.le, add_zero] at *
    have g1 : (A:ℝ) < (a:ℝ) := by exact_mod_cast s1
    have g2 : ((a:ℝ)+(d:ℝ)) < ((A:ℝ)+(e:ℝ)) := by exact_mod_cast s2
    have g3 : (B:ℝ) < (b:ℝ) := by exact_mod_cast s3
    have g4 : ((b:ℝ)+(d:ℝ)) < ((B:ℝ)+(e:ℝ)) := by exact_mod_cast s4
    have g5 : ((A:ℝ)+(B:ℝ)) < ((a:ℝ)+(b:ℝ)) := by exact_mod_cast s5
    have g6 : (((a:ℝ)+(b:ℝ))+(d:ℝ)) < (((A:ℝ)+(B:ℝ))+(e:ℝ)) := by exact_mod_cast s6
    have dd : (d:ℝ)<0 := by exact_mod_cast hd
    have ee : (0:ℝ)<e := by exact_mod_cast he
    obtain ⟨x,y,u,v⟩ := mixed g1 g3 g6 (by linarith) (by linarith)
    exact ⟨x,y,v,u⟩
  · simp only [StrictInside, min_eq_left hd.le, max_eq_right hd.le, if_pos hd.le, min_eq_right he.le, max_eq_left he.le, if_neg (not_le.mpr he), add_zero] at *
    have g1 : ((A:ℝ)+(e:ℝ)) < ((a:ℝ)+(d:ℝ)) := by exact_mod_cast s1
    have g2 : (a:ℝ) < (A:ℝ) := by exact_mod_cast s2
    have g3 : ((B:ℝ)+(e:ℝ)) < ((b:ℝ)+(d:ℝ)) := by exact_mod_cast s3
    have g4 : (b:ℝ) < (B:ℝ) := by exact_mod_cast s4
    have g5 : (((A:ℝ)+(B:ℝ))+(e:ℝ)) < (((a:ℝ)+(b:ℝ))+(d:ℝ)) := by exact_mod_cast s5
    have g6 : ((a:ℝ)+(b:ℝ)) < ((A:ℝ)+(B:ℝ)) := by exact_mod_cast s6
    have dd : (0:ℝ)<d := by exact_mod_cast hd
    have ee : (e:ℝ)<0 := by exact_mod_cast he
    exact mixed g2 g4 g5 (by linarith) (by linarith)
  · simp only [StrictInside, min_eq_left hd.le, max_eq_right hd.le, if_pos hd.le, min_eq_left he.le, max_eq_right he.le, if_pos he.le, add_zero] at *
    have g1 : (A:ℝ) < ((a:ℝ)+(d:ℝ)) := by exact_mod_cast s1
    have g2 : (a:ℝ) < ((A:ℝ)+(e:ℝ)) := by exact_mod_cast s2
    have g3 : (B:ℝ) < ((b:ℝ)+(d:ℝ)) := by exact_mod_cast s3
    have g4 : (b:ℝ) < ((B:ℝ)+(e:ℝ)) := by exact_mod_cast s4
    have g5 : ((A:ℝ)+(B:ℝ)) < (((a:ℝ)+(b:ℝ))+(d:ℝ)) := by exact_mod_cast s5
    have g6 : ((a:ℝ)+(b:ℝ)) < (((A:ℝ)+(B:ℝ))+(e:ℝ)) := by exact_mod_cast s6
    have dd : (0:ℝ)<d := by exact_mod_cast hd
    have ee : (0:ℝ)<e := by exact_mod_cast he
    apply twoLower
    rcases max_cases (a:ℝ) A with ⟨ma,_⟩|⟨ma,_⟩ <;> rcases max_cases (b:ℝ) B with ⟨mb,_⟩|⟨mb,_⟩ <;> rw [ma,mb] <;> apply lt_min <;> linarith

end TriLower.LatticeTable
