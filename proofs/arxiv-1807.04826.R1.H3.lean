import OMAReductions.R_arxiv_1807_04826_R1
import Mathlib

/-!
# Intersecting families of lattice segments

Formalization of Oliveros, O’Neill and Zerbib, Theorem 3.3 (arXiv:1807.04826).
Start with their minimum-area triangle. In its affine coordinates the corners
are adjacent marks on each side. If every mark is shared, crossings at the
first two outside marks on each side give a finite set of possible lines.
Integer intercepts, pairwise intersection, and the minimum area rule out all
possibilities. Erasing an unshared mark from its edge gives the transversal.

The registered statement is by @max-otc and the H3 reduction by @artnoage.
-/

/-! Normalized lattice triangles in intersecting segment families. -/
namespace SegmentCover
abbrev Pt := ℚ × ℚ
abbrev IP := ℤ × ℤ

def area (p q r : Pt) : ℚ :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

def lerp (p q : Pt) (t : ℚ) : Pt :=
  (p.1 + t*(q.1-p.1), p.2 + t*(q.2-p.2))

def chart (a b c s : Pt) : Pt :=
  (area a s c / area a b c, area a b s / area a b c)

theorem chart_area {a b c : Pt} (h : area a b c≠0) (p q r : Pt) :
    area (chart a b c p) (chart a b c q) (chart a b c r) = area p q r / area a b c := by
  change (area a q c / area a b c - area a p c / area a b c) *
    (area a b r / area a b c - area a b p / area a b c) -
    (area a b q / area a b c - area a b p / area a b c) *
    (area a r c / area a b c - area a p c / area a b c) = _
  field_simp [h]
  unfold area
  ring

theorem chart_base {a b c : Pt} (h : area a b c≠0) :
    chart a b c a=(0,0) ∧ chart a b c b=(1,0) ∧ chart a b c c=(0,1) := by
  have left (p q : Pt) : area p p q=0 := by simp [area]
  have right (p q : Pt) : area p q p=0 := by simp [area]
  have both (p q : Pt) : area p q q=0 := by simp [area,mul_comm]
  simp [chart,left,right,both,h]

theorem chart_lerp {a b c : Pt} (h : area a b c≠0) (p q : Pt) (t : ℚ) :
    chart a b c (lerp p q t)=lerp (chart a b c p) (chart a b c q) t := by
  apply Prod.ext <;> simp [chart,lerp,area] <;> ring

def corners : Fin 3 → Pt | 0 => (0,0) | 1 => (1,0) | _ => (0,1)
def side : Fin 3 → ℚ → Pt | 0,t => (t,0) | 1,t => (1-t,t) | _,t => (0,1-t)
def across : Fin 3 → ℚ → Pt | 0,t => (0,t) | 1,t => (1-t,0) | _,t => (t,1-t)

theorem intercept_identity (i : Fin 3) (h b c : ℤ)
    (meet : area (side i h) (across i b) (side (i+1) c) = 0) :
    (h-b)*(c+h-1)=h*(h-1) := by
  have reduce : ((h:ℚ)-b)*(c+h-1)=(h:ℚ)*(h-1) := by
    fin_cases i
    · change area (h,0) (0,b) (1-c,c)=0 at meet
      unfold area at meet; dsimp at meet; linarith only [meet]
    · change area (1-h,h) (1-b,0) (0,1-c)=0 at meet
      unfold area at meet; dsimp at meet; linarith only [meet]
    · change area (0,1-h) (b,1-b) (c,0)=0 at meet
      unfold area at meet; dsimp at meet; linarith only [meet]
  exact_mod_cast reduce

theorem intercept_bound {h b c : ℤ} (hr : h ∈ ([-2,-1,2,3] : List ℤ))
    (eq : (h-b)*(c+h-1)=h*(h-1)) : -9≤b ∧ b≤9 := by
  have nz : h*(h-1) ≠ 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> decide
  have dvd : (h-b) ∣ h*(h-1) := ⟨c+h-1,eq.symm⟩
  have le := Nat.le_of_dvd (show 0 < (h*(h-1)).natAbs by omega) (Int.natAbs_dvd_natAbs.mpr dvd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> norm_num at le <;> omega

/-- A transverse line through an interior point of one side creates a smaller triangle. -/
theorem slice {t b c : ℚ} (t0 : 0<t) (t1 : t<1) (nb : b≠0) (nc : c≠0)
    (eq : (b-t)*c=b*(1-t)) :
    (0 < abs (t*b) ∧ abs (t*b) < 1) ∨ (0 < abs ((1-t)*c) ∧ abs ((1-t)*c) < 1) := by
  by_cases bpos : 0<b
  · by_cases bsmall : b≤1
    · left
      rw [abs_of_pos (mul_pos t0 bpos)]
      exact ⟨mul_pos t0 bpos, (mul_le_mul_of_nonneg_left bsmall t0.le).trans_lt (by simpa using t1)⟩
    · have bc : 0<b-t := by linarith
      have cp : 0<c := pos_of_mul_pos_right (eq ▸ mul_pos bpos (sub_pos.mpr t1)) bc.le
      have cl : c<1 := by
        by_contra! hn
        have := mul_le_mul_of_nonneg_left hn bc.le
        nlinarith [mul_pos t0 (show 0<b-1 by linarith)]
      right
      rw [abs_of_pos (mul_pos (sub_pos.mpr t1) cp)]
      exact ⟨mul_pos (sub_pos.mpr t1) cp,by nlinarith [mul_pos t0 cp]⟩
  · have bp : b<0 := lt_of_le_of_ne (le_of_not_gt bpos) nb
    have cp : 0<c := by
      by_contra! hn
      have := mul_nonneg_of_nonpos_of_nonpos (show b-t≤0 by linarith) hn
      nlinarith [mul_neg_of_neg_of_pos bp (sub_pos.mpr t1)]
    have cl : c<1 := by
      by_contra! hn
      have := mul_le_mul_of_nonpos_left hn (show b-t≤0 by linarith)
      nlinarith [mul_neg_of_neg_of_pos bp t0]
    right
    rw [abs_of_pos (mul_pos (sub_pos.mpr t1) cp)]
    exact ⟨mul_pos (sub_pos.mpr t1) cp,by nlinarith [mul_pos t0 cp]⟩

end SegmentCover

/-! Exact line incidence and area tests in normalized coordinates. -/
namespace SegmentCover
structure Line where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq, Repr

def Line.on (l : Line) (p : Pt) : Prop := (l.a:ℚ)*p.1 + l.b*p.2 + l.c = 0
instance (l : Line) (p : Pt) : Decidable (l.on p) := inferInstanceAs (Decidable (_ = _))

def den (l m : Line) : ℚ := (l.a:ℚ)*m.b - l.b*m.a
def cross (l m : Line) : Pt :=
  (((l.b:ℚ)*m.c - l.c*m.b)/den l m, ((l.c:ℚ)*m.a - l.a*m.c)/den l m)
def axis : Fin 3 → Line | 0 => ⟨0,1,0⟩ | 1 => ⟨1,1,-1⟩ | _ => ⟨1,0,0⟩

theorem nonparallel_meet (l m : Line) (p : Pt) (a : l.on p) (b : m.on p) (d : den l m≠0) :
    cross l m = p := by
  unfold Line.on at a b
  apply Prod.ext
  · change _ / den l m = _
    apply (div_eq_iff d).mpr
    unfold den
    linear_combination (l.b:ℚ)*b - (m.b:ℚ)*a
  · change _ / den l m = _
    apply (div_eq_iff d).mpr
    unfold den
    linear_combination (m.a:ℚ)*a - (l.a:ℚ)*b

def distinctParallel (l m : Line) : Bool := decide (den l m=0 ∧
  ((l.b:ℚ)*m.c-l.c*m.b≠0 ∨ (l.c:ℚ)*m.a-l.a*m.c≠0))

theorem parallel_no_meet (l m : Line) (h : distinctParallel l m=true)
    (p : Pt) (a : l.on p) (b : m.on p) : False := by
  unfold distinctParallel at h
  obtain ⟨d,g|g⟩ := of_decide_eq_true h
  · apply g
    unfold den at d; unfold Line.on at a b
    linear_combination (l.b:ℚ)*b - (m.b:ℚ)*a + p.1*d
  · apply g
    unfold den at d; unfold Line.on at a b
    linear_combination (m.a:ℚ)*a - (l.a:ℚ)*b + p.2*d

def thin (i : Fin 3) (l m : Line) : Bool := decide
  (den l m≠0 ∧ den m (axis i)≠0 ∧ den (axis i) l≠0 ∧
    area (cross l m) (cross m (axis i)) (cross (axis i) l)≠0 ∧
    abs (area (cross l m) (cross m (axis i)) (cross (axis i) l))<1)

theorem on_collinear {l : Line} {p q z : Pt} (pq : p≠q) (a : l.on p) (b : l.on q)
    (h : area p q z=0) : l.on z := by
  unfold Line.on at *; unfold area at h
  by_cases x : q.1=p.1
  · have y : q.2≠p.2 := fun e => pq (Prod.ext x e).symm
    rw [x,sub_self,zero_mul,zero_sub,neg_eq_zero] at h
    have z1 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr y)
    have h0 : (l.b:ℚ)*(q.2-p.2)=0 := by rw [x] at b; linarith
    have lb := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr y)
    rw [sub_eq_zero.mp z1,lb]; simpa [lb] using a
  · apply mul_left_cancel₀ (sub_ne_zero.mpr x)
    linear_combination (q.1-z.1)*a + (z.1-p.1)*b + (l.b:ℚ)*h

theorem side_injective (i : Fin 3) : Function.Injective (side i) := by
  intro a b h
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · have := congrArg Prod.snd h; change 1-a=1-b at this; linarith

theorem on_axis (i : Fin 3) (t : ℚ) : (axis i).on (side i t) := by
  fin_cases i <;> norm_num [axis,Line.on,side] <;> ring

def port : Fin 4 → ℤ | 0 => -2 | 1 => -1 | 2 => 2 | _ => 3
theorem port_cases (j : Fin 4) : port j ∈ ([-2,-1,2,3] : List ℤ) := by fin_cases j <;> decide

end SegmentCover

/-! Finite families of affine segments and their least nondegenerate triangle. -/
namespace SegmentCover
variable {I : Type} {r : ℕ}

theorem lerp_area (p q : Pt) (t : ℚ) : area p q (lerp p q t)=0 := by
  simp only [area,lerp]; ring

theorem collinear_lerp {p q z : Pt} (ne : p≠q) (h : area p q z=0) :
    ∃ t, lerp p q t=z := by
  unfold area at h
  by_cases dx : q.1=p.1
  · have dy : q.2≠p.2 := fun e => ne (Prod.ext dx e).symm
    refine ⟨(z.2-p.2)/(q.2-p.2),Prod.ext ?_ ?_⟩
    · change p.1 + _ * (q.1-p.1)=z.1
      rw [dx,sub_self,mul_zero,add_zero]
      rw [dx,sub_self,zero_mul,zero_sub,neg_eq_zero] at h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr dy))).symm
    · change p.2+(z.2-p.2)/(q.2-p.2)*(q.2-p.2)=z.2
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr dy)]; ring
  · refine ⟨(z.1-p.1)/(q.1-p.1),Prod.ext ?_ ?_⟩
    · change p.1+(z.1-p.1)/(q.1-p.1)*(q.1-p.1)=z.1
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr dx)]; ring
    · change p.2+(z.1-p.1)/(q.1-p.1)*(q.2-p.2)=z.2
      field_simp [sub_ne_zero.mpr dx]
      linarith only [h]

theorem chart_injective {a b c : Pt} (h : area a b c≠0) : Function.Injective (chart a b c) := by
  intro x y he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change area a x c / area a b c=area a y c / area a b c at hx
  change area a b x / area a b c=area a b y / area a b c at hy
  obtain hx := (div_left_inj' h).mp hx
  obtain hy := (div_left_inj' h).mp hy
  unfold area at *
  apply Prod.ext
  · apply mul_left_cancel₀ h
    linear_combination (b.1-a.1)*hx + (c.1-a.1)*hy
  · apply mul_left_cancel₀ h
    linear_combination (b.2-a.2)*hx + (c.2-a.2)*hy

structure Grid (I : Type) (r : ℕ) where
  pt : I → ℚ → Pt
  affine : ∀ i s t z, lerp (pt i s) (pt i t) z=pt i (s+z*(t-s))
  injective : ∀ i, Function.Injective (pt i)
  apart : ∀ {i j}, i≠j → ∀ {s t u v}, pt i s=pt j t → pt i u=pt j v → s=u
  pair : ∀ i j, ∃ s t : Fin r, pt i s.val=pt j t.val
  occupied : ∀ i (s : Fin r), ∃ j, i≠j ∧ ∃ t : Fin r, pt i s.val=pt j t.val

namespace Grid
variable (A : Grid I r)
def mem (i : I) (x : Pt) := ∃ s : Fin r, A.pt i s.val=x
def share (x y : Pt) := ∃ i, A.mem i x ∧ A.mem i y
def tri (x y z : Pt) := A.share x y ∧ A.share y z ∧ A.share z x

theorem mem_collinear {i : I} {s t u : ℚ} : area (A.pt i s) (A.pt i t) (A.pt i u)=0 := by
  by_cases st : s=t
  · subst t; simp [area]
  have eq : s + ((u-s)/(t-s))*(t-s)=u := by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm st))]; ring
  simpa only [A.affine,eq] using lerp_area (A.pt i s) (A.pt i t) ((u-s)/(t-s))

theorem support_of_collinear {i : I} {s t : ℚ} {x : Pt} (st : s≠t)
    (h : area (A.pt i s) (A.pt i t) x=0) : ∃ q, A.pt i q=x := by
  obtain ⟨q,hq⟩ := collinear_lerp (fun e => st (A.injective i e)) h
  exact ⟨_,(A.affine i s t q).symm.trans hq⟩

theorem triangle_exists [Nonempty I] (hr : 2≤r) :
    ∃ x y z, A.tri x y z ∧ area x y z≠0 := by
  let i := Classical.choice (inferInstance : Nonempty I)
  let u : Fin r := ⟨0,by omega⟩
  let v : Fin r := ⟨1,by omega⟩
  obtain ⟨j,ij,s,asj⟩ := A.occupied i u
  obtain ⟨k,ik,t,btk⟩ := A.occupied i v
  obtain ⟨l,m,join⟩ := A.pair j k
  refine ⟨A.pt i u.val,A.pt i v.val,A.pt j l.val,?_,?_⟩
  · exact ⟨⟨i,⟨u,rfl⟩,⟨v,rfl⟩⟩,⟨k,⟨t,btk.symm⟩,⟨m,join.symm⟩⟩,⟨j,⟨l,rfl⟩,⟨s,asj.symm⟩⟩⟩
  · intro zero
    have uv : (u.val:ℚ)≠v.val := by change (0:ℚ)≠1; decide
    obtain ⟨q,hq⟩ := A.support_of_collinear uv zero
    exact uv ((A.apart ij asj hq).trans (A.apart ik btk (hq.trans join)).symm)

set_option maxHeartbeats 1800000 in
theorem min_triangle [Fintype I] [Nonempty I] (hr : 2≤r) :
    ∃ a b c, A.tri a b c ∧ area a b c≠0 ∧
      ∀ x y z, A.tri x y z → area x y z≠0 → abs (area a b c)≤abs (area x y z) := by
  classical
  let V := I × Fin r
  let f : V → Pt := fun t => A.pt t.1 t.2.val
  let good : V × V × V → Prop := fun t =>
    A.tri (f t.1) (f t.2.1) (f t.2.2) ∧ area (f t.1) (f t.2.1) (f t.2.2) ≠ 0
  let weight : V × V × V → ℚ := fun t => abs (area (f t.1) (f t.2.1) (f t.2.2))
  let T : Finset (V × V × V) := Finset.univ.filter good
  have image {x y z : Pt} (h : A.tri x y z) :
      ∃ (i j k : V), f i=x ∧ f j=y ∧ f k=z := by
    obtain ⟨⟨i,⟨s,hs⟩,⟨t,ht⟩⟩,⟨j,_,⟨u,hu⟩⟩,_⟩ := h
    exact ⟨(i,s),(i,t),(j,u),hs,ht,hu⟩
  have in_triangles {i j k : V} (h : A.tri (f i) (f j) (f k)) (n : area (f i) (f j) (f k)≠0) :
      (i,j,k)∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,n⟩
  obtain ⟨x,y,z,h,n⟩ := A.triangle_exists hr
  obtain ⟨i,j,k,rfl,rfl,rfl⟩ := image h
  obtain ⟨p,hp,least⟩ := Finset.exists_min_image T weight ⟨(i,j,k),in_triangles h n⟩
  have gp : good p := (Finset.mem_filter.mp hp).2
  refine ⟨f p.1,f p.2.1,f p.2.2,gp.1,gp.2,?_⟩
  intro x y z hx hn
  obtain ⟨u,v,w,rfl,rfl,rfl⟩ := image hx
  exact least (u,v,w) (in_triangles hx hn)

def transform (a b c : Pt) (nz : area a b c≠0) : Grid I r where
  pt i t := chart a b c (A.pt i t)
  affine i s t z := (chart_lerp nz _ _ _).symm.trans (congrArg _ (A.affine i s t z))
  injective i := (chart_injective nz).comp (A.injective i)
  apart ij := fun {_ _ _ _} e f => A.apart ij ((chart_injective nz) e) ((chart_injective nz) f)
  pair i j := by obtain ⟨s,t,e⟩ := A.pair i j; exact ⟨s,t,congrArg _ e⟩
  occupied i s := by obtain ⟨j,ne,t,e⟩ := A.occupied i s; exact ⟨j,ne,t,congrArg _ e⟩

end Grid
end SegmentCover

/-! Finite incidence obstruction for the minimum-area triangle. -/
namespace SegmentCover
namespace Boundary
private def L1 : Line := ⟨1,-3,-9⟩
private def L2 : Line := ⟨1,-2,-4⟩
private def L3 : Line := ⟨1,-2,2⟩
private def L4 : Line := ⟨1,-2,8⟩
private def L5 : Line := ⟨1,-1,-5⟩
private def L6 : Line := ⟨1,-1,-3⟩
private def L7 : Line := ⟨1,-1,-1⟩
private def L8 : Line := ⟨1,-1,1⟩
private def L9 : Line := ⟨1,-1,3⟩
private def L10 : Line := ⟨1,-1,5⟩
private def L11 : Line := ⟨1,2,-6⟩
private def L12 : Line := ⟨1,2,-4⟩
private def L13 : Line := ⟨1,2,-2⟩
private def L14 : Line := ⟨1,2,0⟩
private def L15 : Line := ⟨1,2,2⟩
private def L16 : Line := ⟨1,2,4⟩
private def L17 : Line := ⟨1,3,-9⟩
private def L18 : Line := ⟨1,3,-3⟩
private def L19 : Line := ⟨1,3,3⟩
private def L20 : Line := ⟨1,4,8⟩
private def L21 : Line := ⟨2,-3,-12⟩
private def L22 : Line := ⟨2,-1,-8⟩
private def L23 : Line := ⟨2,-1,-2⟩
private def L24 : Line := ⟨2,-1,4⟩
private def L25 : Line := ⟨2,1,-6⟩
private def L26 : Line := ⟨2,1,-4⟩
private def L27 : Line := ⟨2,1,-2⟩
private def L28 : Line := ⟨2,1,0⟩
private def L29 : Line := ⟨2,1,2⟩
private def L30 : Line := ⟨2,1,4⟩
private def L31 : Line := ⟨2,3,-6⟩
private def L32 : Line := ⟨2,3,0⟩
private def L33 : Line := ⟨2,3,6⟩
private def L34 : Line := ⟨2,5,10⟩
private def L35 : Line := ⟨3,-2,12⟩
private def L36 : Line := ⟨3,-1,9⟩
private def L37 : Line := ⟨3,1,-9⟩
private def L38 : Line := ⟨3,1,-3⟩
private def L39 : Line := ⟨3,1,3⟩
private def L40 : Line := ⟨3,2,-6⟩
private def L41 : Line := ⟨3,2,0⟩
private def L42 : Line := ⟨3,2,6⟩
private def L43 : Line := ⟨3,4,-12⟩
private def L44 : Line := ⟨3,5,-15⟩
private def L45 : Line := ⟨4,1,8⟩
private def L46 : Line := ⟨4,3,-12⟩
private def L47 : Line := ⟨5,2,10⟩
private def L48 : Line := ⟨5,3,-15⟩

private def choices : Fin 3 → Fin 4 → List Line
  | 0, 0 => [L3, L15, L24, L30, L42, L45, L47]
  | 0, 1 => [L8, L29, L39]
  | 0, 2 => [L13, L26, L40]
  | 0, _ => [L6, L18, L25, L31, L37, L46, L48]
  | 1, 0 => [L1, L5, L19, L21, L22, L26, L32]
  | 1, 1 => [L2, L6, L14]
  | 1, 2 => [L9, L24, L28]
  | 1, _ => [L4, L10, L12, L35, L36, L39, L41]
  | _, 0 => [L9, L11, L17, L38, L40, L43, L44]
  | _, 1 => [L12, L27, L31]
  | _, 2 => [L7, L15, L19]
  | _, _ => [L2, L16, L20, L23, L29, L33, L34]

/-- The last coordinate is bounded by divisibility of h(h−1). -/
private theorem choice_exists (i : Fin 3) (j : Fin 4) {b c : ℤ} (nb : b≠0)
    (eq : (port j-b)*(c+port j-1)=port j*(port j-1)) :
    ∃ l ∈ choices i j, l.on (side i (port j)) ∧ l.on (across i b) := by
  obtain ⟨lo,hi⟩ := intercept_bound (port_cases j) eq
  let k : Fin 19 := ⟨(b+9).toNat, by omega⟩
  have cast : (k.val:ℤ)-9=b := by dsimp [k]; omega
  have check : ∀ (i : Fin 3) (j : Fin 4) (k : Fin 19),
      let b : ℤ := k.val-9
      b≠0 → (port j-b ≠ 0 ∧ (port j*(port j-1)) % (port j-b) = 0) →
      ∃ l ∈ choices i j, l.on (side i (port j)) ∧ l.on (across i b) := by decide +kernel
  specialize check i j k
  dsimp only at check
  rw [cast] at check
  apply check nb
  have nz : port j*(port j-1)≠0 := by fin_cases j <;> decide
  exact ⟨fun z => nz (by simpa [z] using eq.symm),
    Int.emod_eq_zero_of_dvd ⟨c+port j-1,eq.symm⟩⟩

structure Model where
  actual : Line → Prop
  hit : Fin 3 → ℤ → Prop
  initial : ∀ i, hit i (-1) ∨ hit i 2
  witness : ∀ i j, hit i (port j) → ∃ b c : ℤ, b≠0 ∧
    area (side i (port j)) (across i b) (side (i+1) c)=0 ∧
    ∀ l : Line, l.on (side i (port j)) → l.on (across i b) → actual l
  between : ∀ (i : Fin 3) (h k : ℤ) (l : Line), actual l →
    den (axis i) l≠0 → l.on (side i k) → (k≤h ∧ h≤0 ∨ 1≤h ∧ h≤k) → hit i h
  parallel : ∀ l m, distinctParallel l m=true → actual l → actual m → False
  minimal : ∀ i l m, thin i l m=true → actual l → actual m → False

private theorem hit_choice (M : Model) (i : Fin 3) (j : Fin 4) (hit : M.hit i (port j)) :
    ∃ l ∈ choices i j, M.actual l := by
  obtain ⟨b,c,nb,meet,recover⟩ := M.witness i j hit
  obtain ⟨l,hl,a,d⟩ := choice_exists i j nb (intercept_identity i _ _ _ meet)
  exact ⟨l,hl,recover l a d⟩

set_option maxHeartbeats 3000000 in
/-- No finite segment family can realize all these normalized incidences. -/
theorem impossible (M : Model) : False := by
  classical
  have c0 := M.parallel L31 L32 (by decide +kernel)
  have c1 := M.parallel L23 L24 (by decide +kernel)
  have c2 := M.minimal 0 L14 L39 (by decide +kernel)
  have c3 := M.minimal 0 L14 L29 (by decide +kernel)
  have c4 := M.minimal 0 L14 L27 (by decide +kernel)
  have c5 := M.minimal 1 L14 L26 (by decide +kernel)
  have c6 := M.minimal 1 L13 L28 (by decide +kernel)
  have c7 := M.parallel L12 L14 (by decide +kernel)
  have c8 := M.minimal 2 L8 L31 (by decide +kernel)
  have c9 := M.minimal 1 L8 L27 (by decide +kernel)
  have c10 := M.minimal 0 L8 L14 (by decide +kernel)
  have c11 := M.minimal 2 L8 L12 (by decide +kernel)
  have c12 := M.minimal 2 L7 L29 (by decide +kernel)
  have c13 := M.minimal 0 L7 L28 (by decide +kernel)
  have c14 := M.minimal 0 L7 L13 (by decide +kernel)
  have c15 := M.parallel L7 L9 (by decide +kernel)
  have c16 := M.minimal 0 L6 L40 (by decide +kernel)
  have c17 := M.minimal 0 L6 L26 (by decide +kernel)
  have c18 := M.minimal 0 L6 L13 (by decide +kernel)
  have c19 := M.minimal 0 L2 L48 (by decide +kernel)
  have c20 := M.minimal 0 L2 L46 (by decide +kernel)
  have c21 := M.minimal 0 L2 L37 (by decide +kernel)
  have c22 := M.minimal 0 L2 L31 (by decide +kernel)
  have c23 := M.minimal 0 L2 L25 (by decide +kernel)
  have c24 := M.minimal 0 L2 L18 (by decide +kernel)
  have c25 (a : M.actual L40) : (M.actual L12) ∨ (M.actual L27) ∨ (M.actual L31) := by
    have hit := M.between 2 (-1) (-2) L40 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 2 1 hit
  have c26 (a : M.actual L39) : (M.actual L2) ∨ (M.actual L16) ∨ (M.actual L20) ∨ (M.actual L23) ∨ (M.actual L29) ∨ (M.actual L33) ∨ (M.actual L34) := by
    have hit := M.between 2 (3) (4) L39 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 2 3 hit
  have c27 (a : M.actual L29) : (M.actual L7) ∨ (M.actual L15) ∨ (M.actual L19) := by
    have hit := M.between 2 (2) (3) L29 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 2 2 hit
  have c28 (a : M.actual L24) : (M.actual L12) ∨ (M.actual L27) ∨ (M.actual L31) := by
    have hit := M.between 2 (-1) (-3) L24 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 2 1 hit
  have c29 (a : M.actual L23) : (M.actual L7) ∨ (M.actual L15) ∨ (M.actual L19) := by
    have hit := M.between 2 (2) (3) L23 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 2 2 hit
  have c30 (a : M.actual L22) : (M.actual L7) ∨ (M.actual L15) ∨ (M.actual L19) := by
    have hit := M.between 2 (2) (9) L22 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 2 2 hit
  have c31 (a : M.actual L21) : (M.actual L7) ∨ (M.actual L15) ∨ (M.actual L19) := by
    have hit := M.between 2 (2) (5) L21 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 2 2 hit
  have c32 (a : M.actual L5) : (M.actual L7) ∨ (M.actual L15) ∨ (M.actual L19) := by
    have hit := M.between 2 (2) (6) L5 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 2 2 hit
  have c33 (a : M.actual L1) : (M.actual L7) ∨ (M.actual L15) ∨ (M.actual L19) := by
    have hit := M.between 2 (2) (4) L1 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 2 2 hit
  have c34 (a : M.actual L40) : (M.actual L1) ∨ (M.actual L5) ∨ (M.actual L19) ∨ (M.actual L21) ∨ (M.actual L22) ∨ (M.actual L26) ∨ (M.actual L32) := by
    have hit := M.between 1 (-2) (-3) L40 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 0 hit
  have c35 (a : M.actual L34) : (M.actual L1) ∨ (M.actual L5) ∨ (M.actual L19) ∨ (M.actual L21) ∨ (M.actual L22) ∨ (M.actual L26) ∨ (M.actual L32) := by
    have hit := M.between 1 (-2) (-4) L34 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 0 hit
  have c36 (a : M.actual L33) : (M.actual L1) ∨ (M.actual L5) ∨ (M.actual L19) ∨ (M.actual L21) ∨ (M.actual L22) ∨ (M.actual L26) ∨ (M.actual L32) := by
    have hit := M.between 1 (-2) (-8) L33 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 0 hit
  have c37 (a : M.actual L32) : (M.actual L2) ∨ (M.actual L6) ∨ (M.actual L14) := by
    have hit := M.between 1 (-1) (-2) L32 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 1 hit
  have c38 (a : M.actual L31) : (M.actual L9) ∨ (M.actual L24) ∨ (M.actual L28) := by
    have hit := M.between 1 (2) (4) L31 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 2 hit
  have c39 (a : M.actual L26) : (M.actual L2) ∨ (M.actual L6) ∨ (M.actual L14) := by
    have hit := M.between 1 (-1) (-2) L26 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 1 hit
  have c40 (a : M.actual L22) : (M.actual L2) ∨ (M.actual L6) ∨ (M.actual L14) := by
    have hit := M.between 1 (-1) (-2) L22 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 1 hit
  have c41 (a : M.actual L21) : (M.actual L2) ∨ (M.actual L6) ∨ (M.actual L14) := by
    have hit := M.between 1 (-1) (-2) L21 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 1 hit
  have c42 (a : M.actual L20) : (M.actual L1) ∨ (M.actual L5) ∨ (M.actual L19) ∨ (M.actual L21) ∨ (M.actual L22) ∨ (M.actual L26) ∨ (M.actual L32) := by
    have hit := M.between 1 (-2) (-3) L20 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 0 hit
  have c43 (a : M.actual L19) : (M.actual L2) ∨ (M.actual L6) ∨ (M.actual L14) := by
    have hit := M.between 1 (-1) (-2) L19 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 1 hit
  have c44 (a : M.actual L16) : (M.actual L1) ∨ (M.actual L5) ∨ (M.actual L19) ∨ (M.actual L21) ∨ (M.actual L22) ∨ (M.actual L26) ∨ (M.actual L32) := by
    have hit := M.between 1 (-2) (-5) L16 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 0 hit
  have c45 (a : M.actual L15) : (M.actual L1) ∨ (M.actual L5) ∨ (M.actual L19) ∨ (M.actual L21) ∨ (M.actual L22) ∨ (M.actual L26) ∨ (M.actual L32) := by
    have hit := M.between 1 (-2) (-3) L15 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 0 hit
  have c46 (a : M.actual L5) : (M.actual L2) ∨ (M.actual L6) ∨ (M.actual L14) := by
    have hit := M.between 1 (-1) (-2) L5 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 1 hit
  have c47 (a : M.actual L1) : (M.actual L2) ∨ (M.actual L6) ∨ (M.actual L14) := by
    have hit := M.between 1 (-1) (-2) L1 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 1 1 hit
  have c48 (a : M.actual L24) : (M.actual L8) ∨ (M.actual L29) ∨ (M.actual L39) := by
    have hit := M.between 0 (-1) (-2) L24 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 0 1 hit
  have c49 (a : M.actual L19) : (M.actual L8) ∨ (M.actual L29) ∨ (M.actual L39) := by
    have hit := M.between 0 (-1) (-3) L19 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 0 1 hit
  have c50 (a : M.actual L15) : (M.actual L8) ∨ (M.actual L29) ∨ (M.actual L39) := by
    have hit := M.between 0 (-1) (-2) L15 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 0 1 hit
  have c51 (a : M.actual L9) : (M.actual L8) ∨ (M.actual L29) ∨ (M.actual L39) := by
    have hit := M.between 0 (-1) (-3) L9 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 0 1 hit
  have c52 (a : M.actual L6) : (M.actual L13) ∨ (M.actual L26) ∨ (M.actual L40) := by
    have hit := M.between 0 (2) (3) L6 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 0 2 hit
  have c53 (a : M.actual L2) : (M.actual L6) ∨ (M.actual L18) ∨ (M.actual L25) ∨ (M.actual L31) ∨ (M.actual L37) ∨ (M.actual L46) ∨ (M.actual L48) := by
    have hit := M.between 0 (3) (4) L2 a (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa [choices] using hit_choice M 0 3 hit
  have c54 : ((M.actual L12) ∨ (M.actual L27) ∨ (M.actual L31)) ∨ ((M.actual L7) ∨ (M.actual L15) ∨ (M.actual L19)) := by
    rcases M.initial 2 with h|h
    · left; simpa [choices] using hit_choice M 2 1 h
    · right; simpa [choices] using hit_choice M 2 2 h
  have c55 : ((M.actual L2) ∨ (M.actual L6) ∨ (M.actual L14)) ∨ ((M.actual L9) ∨ (M.actual L24) ∨ (M.actual L28)) := by
    rcases M.initial 1 with h|h
    · left; simpa [choices] using hit_choice M 1 1 h
    · right; simpa [choices] using hit_choice M 1 2 h
  have c56 : ((M.actual L8) ∨ (M.actual L29) ∨ (M.actual L39)) ∨ ((M.actual L13) ∨ (M.actual L26) ∨ (M.actual L40)) := by
    rcases M.initial 0 with h|h
    · left; simpa [choices] using hit_choice M 0 1 h
    · right; simpa [choices] using hit_choice M 0 2 h
  grind (splits := 55) only

end Boundary
end SegmentCover

/-! Locate all intersections on the three sides of a least-area triangle. -/
namespace SegmentCover
variable {I : Type} {r : ℕ} {A : Grid I r}

private theorem side_start (i : Fin 3) : side i 0=corners i := by
  fin_cases i <;> decide +kernel
private theorem side_stop (i : Fin 3) : side i 1=corners (i+1) := by
  fin_cases i <;> decide +kernel

theorem across_reverse (i : Fin 3) (u : ℚ) : side (i+2) u=across i (1-u) := by
  fin_cases i
  · rfl
  · change (u,(0:ℚ))=(1-(1-u),0); simp
  · change (1-u,u)=(1-u,1-(1-u)); simp

theorem corner_interp (i : Fin 3) (u : ℚ) : lerp (corners i) (corners (i+1)) u = side i u := by
  fin_cases i
  · change lerp (0,0) (1,0) u=(u,0); simp [lerp]
  · change lerp (1,0) (0,1) u=(1-u,u); apply Prod.ext <;> simp [lerp] <;> ring
  · change lerp (0,1) (0,0) u=(0,1-u); apply Prod.ext <;> simp [lerp] <;> ring

structure Frame (A : Grid I r) where
  base : Fin 3 → I
  z : Fin 3 → Fin r
  o : Fin 3 → Fin r
  zero : ∀ i, A.pt (base i) (z i).val = corners i
  one : ∀ i, A.pt (base i) (o i).val = corners (i+1)
  lower : ∀ {p q s}, A.tri p q s → area p q s≠0 → 1≤abs (area p q s)

namespace Frame
variable (F : Frame A)

theorem zp_ne (i : Fin 3) : (F.z i).val ≠ (F.o i).val := by
  intro e
  have same : side i 0=side i 1 := by rw [side_start,side_stop,←F.zero,←F.one,e]
  exact (by decide : (0:ℚ)≠1) (side_injective i same)

theorem traverse (i : Fin 3) (t : ℚ) :
    A.pt (F.base i) ((F.z i).val + t*((F.o i).val-(F.z i).val))=side i t := by
  rw [←A.affine,F.zero,F.one,corner_interp]

theorem coord (i : Fin 3) (s : ℚ) :
    A.pt (F.base i) s=side i ((s-(F.z i).val)/((F.o i).val-(F.z i).val)) := by
  have nz : ((F.o i).val:ℚ)-(F.z i).val≠0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm (F.zp_ne i))
  rw [←F.traverse,div_mul_cancel₀ _ nz]
  congr 1; ring

theorem on_side {i : Fin 3} {p : Pt} (hp : A.mem (F.base i) p) : ∃ t, side i t=p := by
  obtain ⟨s,rfl⟩ := hp
  exact ⟨_,(F.coord _ _).symm⟩

theorem mem_start (i : Fin 3) : A.mem (F.base i) (side i 0) := ⟨_, (F.zero i).trans (side_start _).symm⟩
theorem mem_stop (i : Fin 3) : A.mem (F.base i) (side i 1) := ⟨_, (F.one i).trans (side_stop _).symm⟩

theorem no_interior (i : Fin 3) {t : ℚ} (t0 : 0<t) (t1 : t<1) (inside : A.mem (F.base i) (side i t)) :
    False := by
  obtain ⟨s,sp⟩ := inside
  obtain ⟨j,ij,k,sk⟩ := A.occupied (F.base i) s
  have jm : A.mem j (side i t) := ⟨k,sk.symm.trans sp⟩
  obtain ⟨v₁,v₂,cross1⟩ := A.pair (F.base (i+2)) j
  obtain ⟨w₁,w₂,cross2⟩ := A.pair (F.base (i+1)) j
  let b := 1-((v₁.val:ℚ)-(F.z (i+2)).val)/((F.o (i+2)).val-(F.z (i+2)).val)
  let c := ((w₁.val:ℚ)-(F.z (i+1)).val)/((F.o (i+1)).val-(F.z (i+1)).val)
  have v : A.pt (F.base (i+2)) v₁.val=across i b := (F.coord _ _).trans (across_reverse _ _)
  have w : A.pt (F.base (i+1)) w₁.val=side (i+1) c := F.coord _ _
  have ej := cross1.symm.trans v
  have fj := cross2.symm.trans w
  have on := @Grid.mem_collinear _ _ A j (k.val:ℚ) (v₂.val:ℚ) (w₂.val:ℚ)
  rw [sk.symm.trans sp,ej,fj] at on
  have b0 : b≠0 := by
    intro hb
    have origin : across i b=corners i := by rw [hb]; fin_cases i <;> decide +kernel
    have eq := F.zero i |>.trans (ej.trans origin).symm
    have x := A.apart ij sk eq
    have xx : side i t=side i 0 := sp.symm.trans ((congrArg (A.pt _) x).trans ((F.zero i).trans (side_start _).symm))
    exact (ne_of_gt t0) (side_injective i xx)
  have c0 : c≠0 := by
    intro hc
    have endp := fj.trans ((congrArg (side (i+1)) hc).trans (side_start _))
    have eq := (F.one i).trans endp.symm
    have x := A.apart ij sk eq
    have xx : side i t=side i 1 := sp.symm.trans ((congrArg (A.pt _) x).trans ((F.one i).trans (side_stop _).symm))
    exact (ne_of_lt t1) (side_injective i xx)
  have eq : (b-t)*c=b*(1-t) := by
    fin_cases i
    · change area (t,0) (0,b) (1-c,c)=0 at on
      unfold area at on; dsimp at on; linarith only [on]
    · change area (1-t,t) (1-b,0) (0,1-c)=0 at on
      unfold area at on; dsimp at on; linarith only [on]
    · change area (0,1-t) (b,1-b) (c,0)=0 at on
      unfold area at on; dsimp at on; linarith only [on]
  have ac0 : A.mem (F.base (i+2)) (side i 0) := by
    refine ⟨F.o (i+2), (F.one _).trans ?_⟩
    rw [side_start]; congr 1; omega
  have ac1 : A.mem (F.base (i+1)) (side i 1) := by
    exact ⟨_,(F.zero _).trans (side_stop _).symm⟩
  rcases slice t0 t1 b0 c0 eq with ⟨pos,lt⟩|⟨pos,lt⟩
  · have tr : A.tri (side i 0) (side i t) (across i b) :=
      ⟨⟨_,F.mem_start _,⟨s,sp⟩⟩,⟨j,jm,⟨_,ej⟩⟩,⟨_,⟨_,v⟩,ac0⟩⟩
    have area_eq : area (side i 0) (side i t) (across i b)=t*b := by
      rw [side_start]
      fin_cases i
      · change area (0,0) (t,0) (0,b)=_; simp [area]
      · change area (1,0) (1-t,t) (1-b,0)=_; simp [area] <;> ring
      · change area (0,1) (0,1-t) (b,1-b)=_; simp [area] <;> ring
    apply lt.not_ge
    have nz : area (side i 0) (side i t) (across i b)≠0 := by rw [area_eq]; exact abs_pos.mp pos
    simpa only [area_eq] using F.lower tr nz
  · have tr : A.tri (side i t) (side i 1) (side (i+1) c) :=
      ⟨⟨_,⟨s,sp⟩,F.mem_stop _⟩,⟨_,ac1,⟨_,w⟩⟩,⟨j,⟨_,fj⟩,jm⟩⟩
    have area_eq : area (side i t) (side i 1) (side (i+1) c)=(1-t)*c := by
      rw [side_stop]
      fin_cases i
      · change area (t,0) (1,0) (1-c,c)=_; simp [area]
      · change area (1-t,t) (0,1) (0,1-c)=_; simp [area] <;> ring
      · change area (0,1-t) (0,0) (c,0)=_; simp [area] <;> ring
    have nz : area (side i t) (side i 1) (side (i+1) c)≠0 := by rw [area_eq]; exact abs_pos.mp pos
    exact lt.not_ge (by simpa only [area_eq] using F.lower tr nz)

end Frame
end SegmentCover

/-! Integer coordinates and the complete interval of marks on each side. -/
namespace SegmentCover.Frame
variable {I : Type} {r : ℕ} {A : Grid I r} (F : Frame A)

theorem adjacent (i : Fin 3) : (F.z i).val+1=(F.o i).val ∨ (F.o i).val+1=(F.z i).val := by
  let a := (F.z i).val
  let b := (F.o i).val
  have ne : a≠b := F.zp_ne i
  have no {k : ℕ} (kr : k<r) (h0 : 0<((k:ℚ)-a)/((b:ℚ)-a)) (h1 : ((k:ℚ)-a)/((b:ℚ)-a)<1) : False :=
    F.no_interior i h0 h1 ⟨⟨k,kr⟩,F.coord i k⟩
  change a+1=b ∨ b+1=a
  by_contra! hn
  have ar : a<r := (F.z i).isLt
  have br : b<r := (F.o i).isLt
  by_cases ab : a<b
  · have g : a+1<b := by omega
    have q : (a:ℚ)+1<b := by exact_mod_cast g
    have d : 0<(b:ℚ)-a := by linarith
    apply no (k:=a+1) (by omega)
    · apply div_pos _ d; push_cast; linarith
    · apply (div_lt_iff₀ d).mpr; push_cast; linarith
  · have g : b+1<a := by omega
    have q : (b:ℚ)+1<a := by exact_mod_cast g
    have d : (b:ℚ)-a<0 := by linarith
    apply no (k:=b+1) (by omega)
    · apply div_pos_of_neg_of_neg _ d; push_cast; linarith
    · apply (div_lt_iff_of_neg d).mpr; push_cast; linarith

def offset (i : Fin 3) : ℤ := ((F.o i).val:ℤ)-(F.z i).val
def index (i : Fin 3) (h : ℤ) := ((F.z i).val:ℤ)+h*F.offset i
theorem signed_step (i : Fin 3) : F.offset i=1 ∨ F.offset i= -1 := by
  have s := F.adjacent i
  unfold offset; omega

theorem mark (i : Fin 3) (h : ℤ) :
    A.mem (F.base i) (side i h) ↔ 0≤F.index i h ∧ F.index i h<r := by
  have pos : A.pt (F.base i) (F.index i h)=side i h := by
    simp only [index,offset,Int.cast_add,Int.cast_natCast,Int.cast_mul,Int.cast_sub]
    exact F.traverse i h
  constructor
  · rintro ⟨s,eq⟩
    have k := A.injective _ (eq.trans pos.symm)
    have t : (s.val:ℤ)=F.index i h := by exact_mod_cast k
    have := s.isLt
    omega
  · rintro ⟨lo,hi⟩
    let s : Fin r := ⟨(F.index i h).toNat,by omega⟩
    have k : (s.val:ℤ)=F.index i h := by dsimp [s]; omega
    have q : (s.val:ℚ)=F.index i h := by exact_mod_cast k
    exact ⟨s,(congrArg (A.pt _) q).trans pos⟩

theorem integer_point {i : Fin 3} {p : Pt} (m : A.mem (F.base i) p) : ∃ h : ℤ, side i h=p := by
  obtain ⟨s,rfl⟩ := m
  let n : ℤ := ((s.val:ℤ)-(F.z i).val)*F.offset i
  refine ⟨n,?_⟩
  have back : F.index i n=s.val := by
    unfold index; dsimp only [n]; rcases F.signed_step i with h|h <;> rw [h] <;> ring
  have val := F.traverse i (n:ℚ)
  have eq : ((F.z i).val:ℚ)+n*((F.o i).val-(F.z i).val)=s.val := by
    exact_mod_cast (show ((F.z i).val:ℤ)+n*((F.o i).val-(F.z i).val)=s.val from back)
  rw [eq] at val; exact val.symm

theorem extension (hr : 3≤r) (i : Fin 3) :
    A.mem (F.base i) (side i (-1)) ∨ A.mem (F.base i) (side i 2) := by
  have e1 := F.mark i (-1); have e2 := F.mark i 2
  have z := (F.z i).isLt; have o := (F.o i).isLt
  have a := F.adjacent i
  have hstep := F.signed_step i
  change _ ∨ _
  apply or_iff_not_imp_left.mpr
  intro no
  apply e2.mpr
  have nn : ¬(0≤F.index i (-1) ∧ F.index i (-1)<r) := fun h => no (by simpa using e1.mpr h)
  unfold index offset at *
  omega

theorem interval (i : Fin 3) (h k : ℤ) (mk : A.mem (F.base i) (side i k))
    (between : k≤h ∧ h≤0 ∨ 1≤h ∧ h≤k) : A.mem (F.base i) (side i h) := by
  obtain ⟨lo,hi⟩ := (F.mark i k).mp mk
  apply (F.mark i h).mpr
  have z := (F.z i).isLt
  unfold index at *
  rcases F.signed_step i with e|e <;> simp only [e,mul_one,mul_neg_one] at lo hi ⊢ <;> omega

end SegmentCover.Frame

/-! An actual least-area triangle supplies the finite incidence model. -/
namespace SegmentCover
variable {I : Type} {r : ℕ} {A : Grid I r}

namespace Grid
theorem joint (A : Grid I r) (i j : I) : ∃ p, A.mem i p ∧ A.mem j p := by
  obtain ⟨s,t,e⟩ := A.pair i j
  exact ⟨_,⟨s,rfl⟩,⟨t,e.symm⟩⟩

theorem exclusive {i j : I} {x y : Pt} (ne : i≠j) (a : A.mem i x) (b : A.mem j x)
    (c : A.mem i y) (d : A.mem j y) : x=y := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,ht⟩ := b
  obtain ⟨u,rfl⟩ := c
  obtain ⟨v,hv⟩ := d
  exact congrArg (A.pt i) (A.apart ne ht.symm hv.symm)

def carries (A : Grid I r) (l : Line) := ∃ i, ∀ x, A.mem i x → l.on x
end Grid

namespace Frame
variable (F : Frame A)
include F
theorem axis_carries (i : Fin 3) : A.carries (axis i) := by
  refine ⟨F.base i,?_⟩
  intro x hx; obtain ⟨t,rfl⟩ := F.on_side hx
  exact on_axis _ _

private theorem thin_forbid (i : Fin 3) (l m : Line) (thin' : thin i l m=true)
    (hasl : A.carries l) (hasm : A.carries m) : False := by
  obtain ⟨a,ha⟩ := hasl
  obtain ⟨b,hb⟩ := hasm
  obtain ⟨c,hc⟩ := F.axis_carries i
  obtain ⟨p,pa,pb⟩ := A.joint a b
  obtain ⟨q,qb,qc⟩ := A.joint b c
  obtain ⟨s,sc,sa⟩ := A.joint c a
  obtain ⟨d,e,f,nz,small⟩ := of_decide_eq_true thin'
  have eq1 := nonparallel_meet l m p (ha p pa) (hb p pb) d
  have eq2 := nonparallel_meet m (axis i) q (hb q qb) (hc q qc) e
  have eq3 := nonparallel_meet (axis i) l s (hc s sc) (ha s sa) f
  rw [eq1,eq2,eq3] at nz small
  have tr : A.tri p q s := ⟨⟨b,pb,qb⟩,⟨c,qc,sc⟩,⟨a,sa,pa⟩⟩
  exact small.not_ge (F.lower tr nz)

def realize (hr : 3≤r) : Boundary.Model where
  actual := A.carries
  hit i h := A.mem (F.base i) (side i h)
  initial i := F.extension hr i
  between i h k l hl den' hits bet := by
    obtain ⟨u,hu⟩ := hl
    obtain ⟨p,a,b⟩ := A.joint (F.base i) u
    obtain ⟨t,ht⟩ := F.on_side a
    have ax : (axis i).on p := ht ▸ on_axis i t
    have e := nonparallel_meet (axis i) l p ax (hu p b) den'
    have f := nonparallel_meet (axis i) l (side i k) (on_axis i _) hits den'
    exact F.interval i h k ((e.symm.trans f) ▸ a) bet
  parallel l m bad hl hm := by
    obtain ⟨u,hu⟩ := hl
    obtain ⟨v,hv⟩ := hm
    obtain ⟨p,a,b⟩ := A.joint u v
    exact parallel_no_meet l m bad p (hu p a) (hv p b)
  minimal i l m := F.thin_forbid i l m
  witness i j hit := by
    obtain ⟨k,hk⟩ := hit
    obtain ⟨u,ne,s,hs⟩ := A.occupied (F.base i) k
    have atP := hs.symm.trans hk
    obtain ⟨q,q1,q2⟩ := A.joint (F.base (i+2)) u
    obtain ⟨z,z1,z2⟩ := A.joint (F.base (i+1)) u
    obtain ⟨t,ht⟩ := F.integer_point q1
    obtain ⟨c,hc⟩ := F.integer_point z1
    let b : ℤ := 1-t
    have hb : across i b=q := by
      rw [←ht,across_reverse]
      congr 1; dsimp [b]; push_cast; ring
    have h0 : port j≠0 := by fin_cases j <;> decide
    have nb : b≠0 := by
      intro bh
      have base : across i b=side i 0 := by rw [bh]; fin_cases i <;> decide +kernel
      have qa : q=side i 0 := hb.symm.trans base
      have e := Grid.exclusive ne (⟨k,hk⟩ : A.mem (F.base i) _) ⟨s,atP⟩ (F.mem_start i) (qa ▸ q2)
      exact h0 (by exact_mod_cast side_injective i e)
    obtain ⟨kq,eq⟩ := q2
    obtain ⟨kz,ez⟩ := z2
    have e2 := eq.trans hb.symm
    have e3 := ez.trans hc.symm
    have col := @Grid.mem_collinear _ _ A u (s.val:ℚ) (kq.val:ℚ) (kz.val:ℚ)
    rw [atP,e2,e3] at col
    refine ⟨b,c,nb,col,?_⟩
    intro l first second
    refine ⟨u,?_⟩
    rintro x ⟨v,rfl⟩
    have distinct : side i (port j) ≠ across i b := by
      have hq : (b:ℚ)≠0 := by exact_mod_cast nb
      fin_cases i
      · exact fun h => hq (congrArg Prod.snd h).symm
      · intro h; have g := congrArg Prod.snd h; change (port j:ℚ)=0 at g; exact h0 (by exact_mod_cast g)
      · intro h; have g := congrArg Prod.fst h; change 0=(b:ℚ) at g; exact hq g.symm
    apply on_collinear distinct first second
    rw [←atP,←e2]
    exact A.mem_collinear

end Frame
end SegmentCover

/-! Compare the affine segment assumptions directly with the registered OMA predicates. -/
open OMA.S_arxiv_1807_04826
open OMA.R_arxiv_1807_04826_R1
namespace SegmentCover

def points (r : ℕ) (p d : IP) := (Finset.range r).image (fun i : ℕ => p+(i:ℤ) • d)
def lineZ (p d : IP) : Set IP := Set.range fun t : ℤ => p+t • d
def embed (p : IP) : Pt := (p.1,p.2)
def travel (p d : IP) (t : ℚ) : Pt := (p.1+t*d.1,p.2+t*d.2)

theorem travel_int (p d : IP) (k : ℕ) : travel p d k=embed (p+(k:ℤ) • d) := by
  apply Prod.ext <;> simp [travel,embed,zsmul_eq_mul]
theorem embed_inj : Function.Injective embed := by
  intro p q h; apply Prod.ext
  · have e := congrArg Prod.fst h; exact_mod_cast (show (p.1:ℚ)=q.1 from e)
  · have e := congrArg Prod.snd h; exact_mod_cast (show (p.2:ℚ)=q.2 from e)

theorem prim_parallel {d e : IP} (a : Int.gcd d.1 d.2=1) (b : Int.gcd e.1 e.2=1)
    (h : d.1*e.2=d.2*e.1) : e=d ∨ e = -d := by
  have dn := primitive_ne_zero a
  have en := primitive_ne_zero b
  by_cases dx : d.1=0
  · have dy : d.2≠0 := fun y => dn (Prod.ext dx y)
    have ex : e.1=0 := (mul_eq_zero.mp (by simpa [dx] using h.symm)).resolve_left dy
    have ey : e.2≠0 := fun y => en (Prod.ext ex y)
    apply primitive_collinear _ _ a b e.2 d.2 ey dy
    apply Prod.ext <;> simp [zsmul_eq_mul,dx,ex,mul_comm]
  · have ex : e.1≠0 := by
      intro ex
      have ey := (mul_eq_zero.mp (by simpa [ex] using h)).resolve_left dx
      exact en (Prod.ext ex ey)
    apply primitive_collinear _ _ a b e.1 d.1 ex dx
    apply Prod.ext
    · simp [zsmul_eq_mul,mul_comm]
    · simpa [zsmul_eq_mul,mul_comm] using h.symm

theorem grid_of_failure {r : ℕ} {E : Finset (Finset IP)} (hr : 3≤r) (seg : ∀ e∈E, IsSeg r e)
    (meet : ∀ e∈E, ∀ f∈E, ¬Disjoint e f)
    (uniq : ∀ e∈E, ∀ f∈E, e≠f → ∀ p q d u, Int.gcd d.1 d.2=1 → Int.gcd u.1 u.2=1 →
      e=points r p d → f=points r q u → lineZ p d≠lineZ q u)
    (bad : ¬ tau E ≤ r-1) : Nonempty (Grid (↥E) r) := by
  classical
  have model (e : ↥E) : ∃ p d : IP, Int.gcd d.1 d.2=1 ∧ e.val=points r p d := seg e.val e.property
  choose p d prim eq using model
  let pos (i : ↥E) (k : Fin r) := p i+(k.val:ℤ) • d i
  have mem {i : ↥E} {x : IP} : x∈i.val ↔ ∃ k : Fin r, pos i k=x := by
    rw [eq i]
    constructor
    · intro h; obtain ⟨k,hk,h⟩ := Finset.mem_image.mp h
      exact ⟨⟨k,Finset.mem_range.mp hk⟩,h⟩
    · rintro ⟨k,rfl⟩
      exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr k.isLt,rfl⟩
  have common (i j : ↥E) : ∃ s t : Fin r, pos i s=pos j t := by
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp (meet _ i.property _ j.property)
    obtain ⟨s,hs⟩ := mem.mp hx
    obtain ⟨t,ht⟩ := mem.mp hy
    exact ⟨s,t,hs.trans ht.symm⟩
  have nd (i : ↥E) := primitive_ne_zero (prim i)
  have det {i j : ↥E} (neq : i≠j) :
      (d i).1*(d j).2≠(d i).2*(d j).1 := by
    intro h
    obtain ⟨s,t,hit⟩ := common i j
    let x := pos i s
    have l : x∈lineZ (p i) (d i) := ⟨s.val,rfl⟩
    have m : x∈lineZ (p j) (d j) := ⟨t.val,hit.symm⟩
    have no := uniq _ i.property _ j.property (fun a => neq (Subtype.ext a))
      (p i) (p j) (d i) (d j) (prim i) (prim j) (eq i) (eq j)
    rcases prim_parallel (prim i) (prim j) h with h|h
    · rw [h] at m no
      exact no (zline_eq_of_common _ _ _ x l m)
    · rw [h] at m no
      change _ ∈ Set.range _ at m
      have sw : lineZ (p j) (-(d i))=lineZ (p j) (d i) := zline_neg _ _
      rw [sw] at no
      have mj : x∈lineZ (p j) (d i) := by rw [←sw]; exact m
      exact no (zline_eq_of_common _ _ _ x l mj)
  refine ⟨⟨(fun i t => travel (p i) (d i) t),?_,?_,?_,?_,?_⟩⟩
  · intro i s t z; apply Prod.ext <;> simp [lerp,travel] <;> ring
  · intro i s t h
    have h1 := congrArg Prod.fst h;have h2 := congrArg Prod.snd h
    change _+s*((d i).1:ℚ)=_+t*((d i).1:ℚ) at h1
    change _+s*((d i).2:ℚ)=_+t*((d i).2:ℚ) at h2
    have e1 := add_left_cancel h1
    have e2 := add_left_cancel h2
    by_cases x : (d i).1=0
    · have y : ((d i).2:ℚ)≠0 := by exact_mod_cast fun y => nd i (Prod.ext x y)
      exact mul_right_cancel₀ y e2
    · exact mul_right_cancel₀ (by exact_mod_cast x : ((d i).1:ℚ)≠0) e1
  · intro i j neq s t u v e f
    have nz : ((d i).1:ℚ)*(d j).2 - (d i).2*(d j).1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast det neq)
    apply mul_right_cancel₀ nz
    have a := congrArg Prod.fst e; have b := congrArg Prod.snd e
    have c := congrArg Prod.fst f; have g := congrArg Prod.snd f
    simp only [travel] at a b c g
    linear_combination ((d j).2:ℚ)*(a-c) - ((d j).1:ℚ)*(b-g)
  · intro i j; obtain ⟨s,t,h⟩ := common i j
    exact ⟨s,t,(travel_int _ _ _).trans ((congrArg embed h).trans (travel_int _ _ _).symm)⟩
  · intro i k
    by_contra! lone
    let x := pos i k
    have xi : x∈i.val := mem.mpr ⟨k,rfl⟩
    have outside {j : ↥E} (ne : i≠j) : x∉j.val := by
      intro h; obtain ⟨t,ht⟩ := mem.mp h
      exact lone j ne t ((travel_int _ _ _).trans ((congrArg embed ht.symm).trans (travel_int _ _ _).symm))
    have sz : i.val.card=r := eq i ▸ segment_card _ _ _ (nd i)
    have cover : ∀ f∈E, ∃ y∈i.val.erase x, y∈f := by
      intro f hf
      let j : ↥E := ⟨f,hf⟩
      by_cases same : i=j
      · have non : (i.val.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem xi,sz]; omega)
        obtain ⟨y,hy⟩ := non
        exact ⟨y,hy,(show i.val=f from congrArg Subtype.val same) ▸ Finset.mem_of_mem_erase hy⟩
      · obtain ⟨y,yi,yj⟩ := Finset.not_disjoint_iff.mp (meet _ i.property f hf)
        exact ⟨y,Finset.mem_erase.mpr ⟨fun e => outside same (e ▸ yj),yi⟩,yj⟩
    apply bad
    have bound := tau_le_cover (E:=E) (T:=i.val.erase x) cover
    simpa only [Finset.card_erase_of_mem xi,sz] using bound

end SegmentCover

/-! The published intersecting case and its literal OMA declaration. -/
namespace SegmentCover
namespace Grid
variable {I : Type} {r : ℕ} (A : Grid I r)

private theorem map_mem {a b c : Pt} (nz : area a b c≠0) {i : I} {p : Pt} :
    (A.transform a b c nz).mem i (chart a b c p) ↔ A.mem i p := by
  constructor
  · rintro ⟨s,hs⟩; exact ⟨s,(chart_injective nz) hs⟩
  · rintro ⟨s,hs⟩; exact ⟨s,congrArg (chart a b c) hs⟩

private theorem map_share {a b c : Pt} (nz : area a b c≠0) {p q : Pt} :
    (A.transform a b c nz).share (chart a b c p) (chart a b c q) ↔ A.share p q := by
  constructor
  · rintro ⟨i,x,y⟩; exact ⟨i,(A.map_mem nz).mp x,(A.map_mem nz).mp y⟩
  · rintro ⟨i,x,y⟩; exact ⟨i,(A.map_mem nz).mpr x,(A.map_mem nz).mpr y⟩

private theorem normalized_lower {a b c : Pt} (nz : area a b c≠0)
    (least : ∀ p q z, A.tri p q z → area p q z≠0 → abs (area a b c)≤abs (area p q z))
    {p q z : Pt} (tr : (A.transform a b c nz).tri p q z) (hn : area p q z≠0) :
    1≤abs (area p q z) := by
  let T := A.transform a b c nz
  have pre {i : I} {x : Pt} (h : T.mem i x) : ∃ y, chart a b c y=x := by
    obtain ⟨s,hs⟩ := h; exact ⟨A.pt i s.val,hs⟩
  obtain ⟨i,hp,hq⟩ := tr.1
  obtain ⟨j,_,hz⟩ := tr.2.1
  obtain ⟨p,rfl⟩ := pre hp
  obtain ⟨q,rfl⟩ := pre hq
  obtain ⟨z,rfl⟩ := pre hz
  have t : A.tri p q z := ⟨(A.map_share nz).mp tr.1,(A.map_share nz).mp tr.2.1,(A.map_share nz).mp tr.2.2⟩
  rw [chart_area nz] at hn ⊢
  rw [abs_div]
  exact (le_div_iff₀ (abs_pos.mpr nz)).mpr (by simpa using least p q z t (fun h => hn (by rw [h,zero_div])))

/-- In a pairwise-intersecting family on distinct supports, at least one mark
belongs to only one segment if each segment has at least three marks. -/
theorem impossible (A : Grid I r) [Fintype I] [Nonempty I] (hr : 3≤r) : False := by
  obtain ⟨a,b,c,tr,nz,least⟩ := A.min_triangle (by omega : 2≤r)
  obtain ⟨⟨e,⟨ea,a0⟩,⟨eb,a1⟩⟩,⟨f,⟨fb,b0⟩,⟨fc,b1⟩⟩,⟨g,⟨gc,c0⟩,⟨ga,c1⟩⟩⟩ := tr
  obtain ⟨ca,cb,cc⟩ := chart_base nz
  let T := A.transform a b c nz
  let frame : Frame T := {
    base := ![e,f,g]
    z := ![ea,fb,gc]
    o := ![eb,fc,ga]
    zero := by
      intro i; fin_cases i
      · exact (congrArg (chart a b c) a0).trans ca
      · exact (congrArg (chart a b c) b0).trans cb
      · exact (congrArg (chart a b c) c0).trans cc
    one := by
      intro i; fin_cases i
      · exact (congrArg (chart a b c) a1).trans cb
      · exact (congrArg (chart a b c) b1).trans cc
      · exact (congrArg (chart a b c) c1).trans ca
    lower := A.normalized_lower nz least }
  exact Boundary.impossible (frame.realize hr)

end Grid
open OMA.S_arxiv_1807_04826

theorem host : OMA.R_arxiv_1807_04826_R1.H3 := by
  intro r E hr seg ne intersect unique
  classical
  let _ : Nonempty (↥E) := ne.to_subtype
  by_contra bad
  obtain ⟨A⟩ := grid_of_failure hr seg intersect unique bad
  exact A.impossible hr

end SegmentCover

theorem OMA.solution : OMA.R_arxiv_1807_04826_R1.H3 := SegmentCover.host
