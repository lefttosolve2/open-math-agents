import OMAStatements.S_mo_452742
import Mathlib

/-!
# Certified approximation of the spherical octant sweep

Take every subset of a finite orientation atlas that crosses the lift
from +1 to −1. Its cost is the volume of spatial boxes hit by its cells.
Closedness gives a graph crossing for every motion and convexity gives
a continuous motion for every graph crossing.

A path may stay close to the same region for arbitrarily many cells.
To avoid paying the approximation error once per cell, group their
spatial unions by a fixed net of interior centers. A contraction of
each such union by 1−1024h lies in the actual sweep. The loss of volume
is O(h) for the whole union, uniformly in the motion.
-/

namespace Octant
open OMA.S_mo_452742 Set Metric MeasureTheory
open scoped Classical
noncomputable section

lemma bound {n : ℕ} {q : Fin n → ℝ} (h : ‖q‖ ≤ 1) (i : Fin n) : |q i| ≤ 1 := by
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm q i).trans h

lemma side {q : Q} (h : q ∈ shell) : ∃ i, |q i| = 1 := by
  rw [shell,mem_sphere,dist_zero_right] at h
  by_contra! bad
  have l : ‖q‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun i => by
    rw [Real.norm_eq_abs];exact (bound h.le i).lt_of_ne (bad i)
  linarith

lemma mass {x : X} (h : x ∈ solid) : ‖x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs,abs_le]
  change dot x x ≤ 1 at h
  unfold dot at h
  fin_cases i <;> norm_num <;> constructor <;>
    nlinarith! [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

lemma coarse_net : ∃ D, coarse D := by
  obtain ⟨s,_,sf,h⟩ := (isCompact_closedBall (0:X) 1).finite_cover_balls
    (by norm_num : (0:ℝ)<1/1024)
  refine ⟨sf.toFinset,fun x hx => ?_⟩
  obtain ⟨z,h⟩ := mem_iUnion.mp (h hx)
  obtain ⟨hz,b⟩ := mem_iUnion.mp h
  exact ⟨z,sf.mem_toFinset.mpr hz,(mem_ball.mp b).le⟩

lemma diam {Y : Type} [PseudoMetricSpace Y] (h : ℝ) (x : Y) (s : Set Y) :
    small h (closedBall x (h/2) ∩ s) := by
  intro y hy z hz
  exact (dist_triangle_right y z x).trans (by linarith [mem_closedBall.mp hy.1,mem_closedBall.mp hz.1])

lemma voxels {h : ℝ} (p : 0<h) : ∃ V, pixels h V := by
  obtain ⟨s,_,sf,u⟩ := (isCompact_closedBall (0:X) 1).finite_cover_balls (half_pos p)
  let box (x : X) := closedBall x (h/2) ∩ closedBall 0 2
  refine ⟨sf.toFinset.image box,?_,?_⟩
  · intro x hx
    have g : x ∈ closedBall (0:X) 1 := by rw [mem_closedBall,dist_zero_right];exact mass hx
    obtain ⟨z,a⟩ := mem_iUnion.mp (u g)
    obtain ⟨b,c⟩ := mem_iUnion.mp a
    exact ⟨box z,Finset.mem_image.mpr ⟨z,sf.mem_toFinset.mpr b,rfl⟩,
      ball_subset_closedBall c,closedBall_subset_closedBall (by norm_num : (1:ℝ)≤2) g⟩
  · intro B hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨(isCompact_closedBall ..).inter_right isClosed_closedBall,inter_subset_right,diam h x _⟩

def tile (q : Q) (h : ℝ) (i : Fin 4) (s : ℝ) : Set Q :=
  closedBall q (h/2) ∩ (closedBall 0 1 ∩ {x | x i = s})

lemma face (q : Q) (h : ℝ) (i : Fin 4) (s : ℝ) (hs : |s|=1) :
    IsCompact (tile q h i s) ∧ Convex ℝ (tile q h i s) ∧
    tile q h i s ⊆ shell ∧ small h (tile q h i s) := by
  have c : Convex ℝ {x : Q | x i = s} := by
    intro x hx y hy a b _ _ e
    change x i=s at hx
    change y i=s at hy
    change a*x i+b*y i=s
    rw [hx,hy,←add_mul,e,one_mul]
  refine ⟨(isCompact_closedBall ..).inter_right
    (isClosed_closedBall.inter (isClosed_eq (continuous_apply i) continuous_const)),
    (convex_closedBall ..).inter ((convex_closedBall ..).inter c),?_,diam h q _⟩
  intro x hx
  have a := mem_closedBall.mp hx.2.1
  have b : x i = s := hx.2.2
  have w := norm_le_pi_norm x i
  rw [Real.norm_eq_abs,b,hs] at w
  rw [shell,mem_sphere,dist_zero_right]
  rw [dist_zero_right] at a
  exact le_antisymm a w

lemma mesh {h : ℝ} (p : 0<h) : ∃ K, atlas h K := by
  obtain ⟨s,_,sf,u⟩ := (isCompact_sphere (0:Q) 1).finite_cover_balls (half_pos p)
  let H := (sf.toFinset ×ˢ (Finset.univ : Finset (Fin 4))) ×ˢ ({1,-1}:Finset ℝ)
  let proj := fun z : (Q × Fin 4) × ℝ => tile z.1.1 h z.1.2 z.2
  refine ⟨H.image proj,?_,?_⟩
  · intro x hx
    obtain ⟨i,e⟩ := side hx
    obtain ⟨q,a⟩ := mem_iUnion.mp (u hx)
    obtain ⟨b,d⟩ := mem_iUnion.mp a
    have w : ((q,i),x i) ∈ H := by
      simp only [H,Finset.mem_product,Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨⟨sf.mem_toFinset.mpr b,trivial⟩,(abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e⟩
    exact ⟨_,Finset.mem_image.mpr ⟨_,w,rfl⟩,ball_subset_closedBall d,
      sphere_subset_closedBall hx,rfl⟩
  · intro C hc
    obtain ⟨⟨⟨q,i⟩,v⟩,g,rfl⟩ := Finset.mem_image.mp hc
    apply face
    have c : v ∈ ({1,-1}:Finset ℝ) := (Finset.mem_product.mp g).2
    simp at c
    rcases c with rfl|rfl <;> norm_num

end
end Octant

namespace Octant
open OMA.S_mo_452742 Set Metric MeasureTheory
open scoped Classical
noncomputable section
variable {h : ℝ} {K S : Finset (Set Q)} {V : Finset (Set X)}

def track (K : Finset (Set Q)) (p : Path start (-start)) :=
  K.filter fun C => ∃ t, p t ∈ C

lemma motion : ∃ p, turn p := by
  have hi : 1 < Module.rank ℝ Q := by
    rw [← Module.finrank_eq_rank]
    norm_num [Q]
  have c := isPathConnected_sphere hi (0:Q) (by norm_num : (0:ℝ) ≤ 1)
  have e : ‖start‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i;fin_cases i <;> norm_num [start]
    · simpa [start] using norm_le_pi_norm start 0
  exact c.joinedIn start (by rw [shell,mem_sphere,dist_zero_right,e] : start ∈ shell)
    (-start) (by rw [shell,mem_sphere,dist_zero_right,norm_neg,e] : -start ∈ shell)

def combined (S : Finset (Set Q)) : Set Q := ⋃ C ∈ S, C

lemma inside {x : Q} : x ∈ combined S ↔ ∃ C ∈ S, x ∈ C := by
  simp [combined]

lemma track_sub (K : Finset (Set Q)) (p : Path start (-start)) : track K p ⊆ K :=
  Finset.filter_subset _ _

lemma covered (a : atlas h K) (p : Path start (-start)) (t : turn p) :
    connects (track K p) := by
  let T := track K p
  have u : T ⊆ K := track_sub K p
  have e (x) : ∃ C ∈ T, p x ∈ C := by
    obtain ⟨C,i,j⟩ := a.1 _ (t x)
    exact ⟨C,Finset.mem_filter.mpr ⟨i,x,j⟩,j⟩
  have cl (A : Finset (Set Q)) (v : A ⊆ T) : IsClosed (combined A) :=
    (A.finite_toSet.isCompact_biUnion fun i hi => (a.2 i (u (v hi))).1).isClosed
  intro A v init prop
  let B := T \ A
  have s : B ⊆ T := Finset.sdiff_subset
  obtain ⟨C,i,j⟩ := e 0
  rw [p.source] at j
  have j0 : start ∈ combined A := inside.mpr ⟨C,init _ i j,j⟩
  obtain ⟨E,k,l⟩ := e 1
  rw [p.target] at l
  by_cases m : E ∈ A
  · exact ⟨E,m,l⟩
  have j1 : -start ∈ combined B := inside.mpr ⟨E,Finset.mem_sdiff.mpr ⟨k,m⟩,l⟩
  have sub : Set.range p ⊆ combined A ∪ combined B := by
    rintro _ ⟨r,rfl⟩
    obtain ⟨D,z,d⟩ := e r
    by_cases o : D ∈ A
    · exact Or.inl (inside.mpr ⟨D,o,d⟩)
    exact Or.inr (inside.mpr ⟨D,Finset.mem_sdiff.mpr ⟨z,o⟩,d⟩)
  have pc := isPreconnected_range p.continuous
  obtain ⟨x,_,ax,bx⟩ := (isPreconnected_closed_iff.mp pc) _ _ (cl _ v) (cl _ s)
    sub ⟨start,⟨0,p.source⟩,j0⟩ ⟨-start,⟨1,p.target⟩,j1⟩
  obtain ⟨F,f,r⟩ := inside.mp ax
  obtain ⟨G,g,y⟩ := inside.mp bx
  exact ((Finset.mem_sdiff.mp g).2 (prop F f G (s g) ⟨x,r,y⟩)).elim

lemma path (a : atlas h K) (u : S ⊆ K) (c : connects S) :
    ∃ p, turn p ∧ ∀ t, p t ∈ combined S := by
  let good := fun C : Set Q => ∀ x ∈ C, JoinedIn (combined S) start x
  let H := S.filter good
  have sub (G : Set Q) (k : G ∈ S) : G ⊆ combined S :=
    fun _ x => inside.mpr ⟨G,k,x⟩
  have chain (G : Set Q) (k : G ∈ S) {x y : Q} (p : x ∈ G) (q : y ∈ G) :
      JoinedIn (combined S) x y :=
    (((a.2 G (u k)).2.1.isPathConnected ⟨x,p⟩).joinedIn x p y q).mono (sub G k)
  have init (G) (k : G ∈ S) (s : start ∈ G) : G ∈ H :=
    Finset.mem_filter.mpr ⟨k,fun _ d => chain G k s d⟩
  have prop (C) (z : C ∈ H) (G) (k : G ∈ S) (l : (C ∩ G).Nonempty) : G ∈ H := by
    obtain ⟨v,d,e⟩ := l
    exact Finset.mem_filter.mpr ⟨k,fun _ x =>
      ((Finset.mem_filter.mp z).2 v d).trans (chain G k e x)⟩
  obtain ⟨A,j,r⟩ := c H (Finset.filter_subset _ _) init prop
  obtain ⟨p,t⟩ := (Finset.mem_filter.mp j).2 _ r
  refine ⟨p,fun x => ?_,t⟩
  obtain ⟨C,g,hx⟩ := inside.mp (t x)
  exact (a.2 C (u g)).2.2.1 hx

lemma covers (p : pixels h V) {C : Set Q} {q : Q} (hc : q ∈ C) :
    oct q ⊆ paint V C := by
  intro x hx
  obtain ⟨B,b,m⟩ := p.1 x hx.1
  exact mem_iUnion.mpr ⟨B,mem_iUnion.mpr
    ⟨Finset.mem_filter.mpr ⟨b,q,hc,x,m,hx⟩,m⟩⟩

lemma paint_small (p : pixels h V) (C : Set Q) :
    IsCompact (paint V C) ∧ paint V C ⊆ closedBall 0 2 := by
  unfold paint
  constructor
  · exact Finset.finite_toSet _ |>.isCompact_biUnion fun B hb =>
      (p.2 B (Finset.mem_filter.mp hb).1).1
  · exact iUnion_subset fun B => iUnion_subset fun hb =>
      (p.2 B (Finset.mem_filter.mp hb).1).2.1

lemma upper_bound (a : atlas h K) (p : pixels h V) (u : S ⊆ K) (c : connects S) :
    ∃ γ, turn γ ∧ swept γ ⊆ ink V S ∧ area γ ≤ cost V S := by
  obtain ⟨γ,t,v⟩ := path a u c
  have f : swept γ ⊆ ink V S := by
    rintro x ⟨s,hs⟩
    obtain ⟨C,k,l⟩ := inside.mp (v s)
    exact mem_iUnion.mpr ⟨C,mem_iUnion.mpr ⟨k,covers p l hs⟩⟩
  have y : IsCompact (ink V S) :=
    S.finite_toSet.isCompact_biUnion fun C _ => (paint_small p C).1
  exact ⟨γ,t,f,measureReal_mono f y.measure_lt_top.ne⟩

end
end Octant

namespace Octant
open OMA.S_mo_452742 Set Metric
noncomputable section

lemma delta {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} (h : dist x y ≤ r) (i : Fin n) :
    |x i-y i| ≤ r := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist x y i).trans h

lemma prod_delta {x y z w r t a b : ℝ} (hx : |x| ≤ a) (hw : |w| ≤ b)
    (p : |x-y| ≤ r) (q : |z-w| ≤ t) :
    |x*z - y*w| ≤ a*t + b*r := by
  rw [show x*z-y*w=x*(z-w)+w*(x-y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx q (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hw p (abs_nonneg _) ((abs_nonneg _).trans hw))

lemma qb {q : Q} (h : q ∈ shell) (i : Fin 4) : |q i| ≤ 1 := by
  rw [shell,mem_sphere,dist_zero_right] at h
  exact bound h.le i

lemma entry {q : Q} (h : q ∈ shell) (i j : Fin 3) : |form q i j| ≤ 4 := by
  have b (k l : Fin 4) : -(1:ℝ) ≤ q k*q l ∧ q k*q l ≤ 1 := by
    rw [←abs_le,abs_mul]
    exact (mul_le_mul (qb h k) (qb h l) (abs_nonneg _) zero_le_one).trans_eq (by ring)
  fin_cases i <;> fin_cases j <;> rw [abs_le] <;> norm_num [form] <;> constructor <;>
    linarith! only [b 0 0,b 1 1,b 2 2,b 3 3,b 0 1,b 0 2,b 0 3,b 1 2,b 1 3,b 2 3]

set_option maxHeartbeats 600000 in
lemma entry_near {p q : Q} {h : ℝ} (hp : p ∈ shell) (hq : q ∈ shell) (d : dist p q ≤ h)
    (i j : Fin 3) : |form p i j - form q i j| ≤ 8*h := by
  have b (k l : Fin 4) := abs_le.mp
    (prod_delta (qb hp k) (qb hq l) (delta d k) (delta d l))
  fin_cases i <;> fin_cases j <;> norm_num [form,abs_le] <;> constructor <;>
    linarith! only [b 0 0,b 1 1,b 2 2,b 3 3,b 0 1,b 0 2,b 0 3,b 1 2,b 1 3,b 2 3]

def m (q : Q) := (q 0)^2+(q 1)^2+(q 2)^2+(q 3)^2
def pole (q : Q) : X := fun j => (form q 0 j + form q 1 j + form q 2 j)/16

lemma mb {q : Q} (h : q ∈ shell) : 1 ≤ m q ∧ m q ≤ 4 := by
  have u (i : Fin 4) : 0 ≤ q i ^ 2 ∧ q i ^ 2 ≤ 1 := by
    obtain ⟨p,r⟩ := abs_le.mp (qb h i)
    exact ⟨sq_nonneg _,by nlinarith⟩
  unfold m
  constructor
  · obtain ⟨i,s⟩ := side h
    have e : q i ^ 2 = 1 := by rw [←sq_abs,s,one_pow]
    fin_cases i <;> linarith! only [e,u 0,u 1,u 2,u 3]
  · linarith [u 0,u 1,u 2,u 3]

lemma third {α : Type} (x y z : α) : ![x,y,z] 2 = z := rfl

lemma pole_eq (q : Q) :
    dot (pole q) (pole q) = 3 * (m q)^2 / 256 ∧
      ∀ i, dot (form q i) (pole q) = (m q)^2/16 := by
  constructor
  · simp only [dot,pole,form,m,third]; norm_num [third]
    ring
  · intro i
    fin_cases i <;> simp only [dot,pole,form,m,third] <;> norm_num [third] <;> ring

end
end Octant

namespace Octant
open OMA.S_mo_452742 Set Metric MeasureTheory
open scoped Classical Pointwise
noncomputable section

lemma slack {x y : X} {r : ℝ} (a : x ∈ closedBall (0:X) 2) (b : ‖y‖ ≤ 1)
    (d : dist x y ≤ r) : dot x x ≤ dot y y + 9*r := by
  rw [mem_closedBall,dist_zero_right] at a
  have m (i : Fin 3) : |x i| ≤ 2 := by
    rw [← Real.norm_eq_abs];exact (norm_le_pi_norm _ i).trans a
  have e (i : Fin 3) := (abs_le.mp (prod_delta (m i) (bound b i) (delta d i) (delta d i))).2
  unfold dot
  linarith only [e 0,e 1,e 2]

lemma delta_dot {x y : X} {p q : Q} {h r : ℝ} (a : p ∈ shell) (b : q ∈ shell)
    (d : dist p q ≤ h) (e : dist x y ≤ r) (w : ‖y‖ ≤ 1) (i : Fin 3) :
    dot (form q i) y ≤ dot (form p i) x + 3*(4*r+8*h) := by
  have u (j : Fin 3) := (abs_le.mp (prod_delta (entry a i j) (bound w j)
    (entry_near a b d i j) (delta e j))).1
  unfold dot
  linarith only [u 0,u 1,u 2]

def deep (p : Q) (z : X) :=
  dot z z ≤ 1/2 ∧ ∀ i, 1/24 ≤ dot (form p i) z

lemma find_center {D : Finset X} (c : coarse D) {p : Q} (a : p ∈ shell) :
    ∃ z ∈ D, deep p z := by
  have v := (pole_eq p).1
  obtain ⟨lo,hi⟩ := mb a
  have s : dot (pole p) (pole p) ≤ 3/16 := by nlinarith
  have b : ‖pole p‖ ≤ 1 := mass (show pole p ∈ solid from s.trans (by norm_num))
  obtain ⟨z,hz,d⟩ := c (pole p) (by rwa [mem_closedBall,dist_zero_right])
  rw [dist_comm] at d
  have t : z ∈ closedBall 0 2 := by
    rw [mem_closedBall,dist_zero_right]
    have o := norm_le_norm_sub_add z (pole p)
    rw [dist_eq_norm] at d
    linarith
  refine ⟨z,hz,(slack t b d).trans (by linarith),?_⟩
  intro i
  have w := delta_dot a a (dist_self p).le d b i
  rw [(pole_eq p).2] at w
  nlinarith

def toward (h : ℝ) (z x : X) := (1024*h) • z + (1-1024*h) • x

lemma convex_gap (x z : X) {u : ℝ} (a : 0 ≤ u) (b : u ≤ 1) :
    dot (u • z + (1-u) • x) (u • z + (1-u) • x) ≤ u*dot z z + (1-u)*dot x x := by
  have e : 0 ≤ dot (z-x) (z-x) := by
    unfold dot
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  apply sub_nonneg.mp
  apply le_trans (mul_nonneg (mul_nonneg a (sub_nonneg.mpr b)) e)
  apply le_of_eq
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

lemma contract {x y z : X} {p q : Q} {h : ℝ} (l : 0 < h) (r : h ≤ 1/2048)
    (a : p ∈ shell) (b : q ∈ shell) (d : dist p q ≤ h) (e : dist x y ≤ h)
    (m : x ∈ closedBall 0 2) (v : y ∈ oct q) (j : deep p z) :
    toward h z x ∈ oct p := by
  have g : 0 ≤ 1-1024*h := by linarith
  have u : 0 ≤ 1024*h := by positivity
  have w := mass v.1
  constructor
  · change dot (toward h z x) (toward h z x) ≤ 1
    apply (convex_gap x z u (by linarith)).trans
    have v1 : dot y y ≤ 1 := v.1
    have v2 : dot x x ≤ 1+9*h := (slack m w e).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left j.1 u,mul_le_mul_of_nonneg_left v2 g]
  · intro i
    have t := delta_dot a b d e w i
    have y0 := v.2 i
    have z0 := j.2 i
    have f : dot (form p i) (toward h z x) =
        1024*h*dot (form p i) z + (1-1024*h)*dot (form p i) x := by
      simp only [dot,toward,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [f]
    have low : -36*h ≤ dot (form p i) x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left low g,mul_le_mul_of_nonneg_left z0 u]

lemma paint_contract {h : ℝ} {K : Finset (Set Q)} {V : Finset (Set X)} {C : Set Q}
    (l : 0 < h) (r : h ≤ 1/2048) (a : atlas h K) (b : pixels h V) (w : C ∈ K)
    {p : Q} (pC : p ∈ C) {z : X} (j : deep p z) :
    MapsTo (toward h z) (paint V C) (oct p) := by
  intro x hx
  obtain ⟨B,g⟩ := mem_iUnion.mp hx
  obtain ⟨i,m⟩ := mem_iUnion.mp g
  obtain ⟨Bv,q,qC,y,yB,yq⟩ := Finset.mem_filter.mp i
  obtain ⟨_,_,cs,sm⟩ := a.2 C w
  obtain ⟨_,bs,s⟩ := b.2 B Bv
  exact contract l r (cs pC) (cs qC) (sm p pC q qC) (s x m y yB) (bs m) yq j

end
end Octant

namespace Octant
open OMA.S_mo_452742 Set Metric MeasureTheory
open scoped Pointwise Classical
noncomputable section

lemma scale (A : Set X) (z : X) {h : ℝ} (r : h ≤ 1/2048) :
    volume.real (toward h z '' A) = (1-1024*h)^3 * volume.real A := by
  have n : 0 ≤ 1-1024*h := by linarith
  have e : toward h z '' A = ((1024*h) • z) +ᵥ ((1-1024*h) • A) := by
    change (fun x => (1024*h) • z + (1-1024*h) • x) '' A =
      (fun x => (1024*h) • z + x) '' ((fun x => (1-1024*h) • x) '' A)
    rw [Set.image_image]
  rw [e,Measure.real_def,measure_vadd,Measure.addHaar_smul_of_nonneg _ n,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),Measure.real_def]
  simp [X]

lemma removal {A : Set X} (a : IsCompact A) (b : A ⊆ closedBall 0 2)
    (z : X) {h : ℝ} (p : 0 < h) (r : h ≤ 1/2048) (m : toward h z '' A ⊆ A) :
    volume.real (A \ (toward h z '' A)) ≤ 3*(1024*h)*volume.real (closedBall (0:X) 2) := by
  have c : Continuous (toward h z) := by unfold toward; fun_prop
  rw [measureReal_sdiff m (a.image c).measurableSet a.measure_lt_top.ne, scale A z r]
  have n : 0 ≤ volume.real A := measureReal_nonneg
  have e : 1-(1-1024*h)^3 ≤ 3*(1024*h) := by
    nlinarith [mul_nonneg (sq_nonneg (1024*h)) (by linarith : 0 ≤ 3-1024*h)]
  calc
    _ = (1-(1-1024*h)^3)*volume.real A := by ring
    _ ≤ 3*(1024*h)*volume.real A := mul_le_mul_of_nonneg_right e n
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono b
      (isCompact_closedBall _ _).measure_lt_top.ne) (by positivity)

variable {h : ℝ} {K : Finset (Set Q)} {V : Finset (Set X)} {D : Finset X}
def share (K : Finset (Set Q)) (p : Path start (-start)) (z : X) :=
  K.filter (fun C => ∃ t, p t ∈ C ∧ deep (p t) z)

lemma inner {p : Path start (-start)} (l : 0<h) (r : h ≤ 1/2048)
    (a : atlas h K) (b : pixels h V) (z : X) :
    let J := ink V (share K p z)
    toward h z '' J ⊆ J ∩ swept p := by
  intro J
  rintro _ ⟨x,u,rfl⟩
  obtain ⟨C,d⟩ := mem_iUnion.mp u
  obtain ⟨j,g⟩ := mem_iUnion.mp d
  obtain ⟨w,t,v,o⟩ := Finset.mem_filter.mp j
  have q := paint_contract l r a b w v o g
  exact ⟨mem_iUnion.mpr ⟨C,mem_iUnion.mpr ⟨j,covers b v q⟩⟩,t,q⟩

lemma excess (l : 0<h) (r : h ≤ 1/2048) (c : coarse D) (a : atlas h K)
    (b : pixels h V) (p : Path start (-start)) (t : turn p) :
    cost V (track K p) ≤ area p + error D h := by
  let J := fun z => ink V (share K p z)
  let waste := fun z => J z \ (toward h z '' J z)
  have jj (z : X) : IsCompact (J z) :=
    (share K p z).finite_toSet.isCompact_biUnion fun C _ => (paint_small b C).1
  have jb (z : X) : J z ⊆ closedBall 0 2 :=
    iUnion_subset fun C => iUnion_subset fun _ => (paint_small b C).2
  have e (z : X) : toward h z '' J z ⊆ J z ∩ swept p := inner l r a b z
  have cover : ink V (track K p) ⊆ swept p ∪ ⋃ z ∈ D, waste z := by
    intro x hx
    by_cases f : x ∈ swept p
    · exact Or.inl f
    obtain ⟨C,y⟩ := mem_iUnion.mp hx
    obtain ⟨g,u⟩ := mem_iUnion.mp y
    obtain ⟨k,v,w⟩ := Finset.mem_filter.mp g
    obtain ⟨z,o,pz⟩ := find_center c (t v)
    have j : C ∈ share K p z := Finset.mem_filter.mpr ⟨k,v,w,pz⟩
    exact Or.inr (mem_iUnion.mpr ⟨z,mem_iUnion.mpr
      ⟨o,⟨mem_iUnion.mpr ⟨C,mem_iUnion.mpr ⟨j,u⟩⟩,fun q => f ((e z) q).2⟩⟩⟩)
  have sub : swept p ∪ (⋃ z ∈ D, waste z) ⊆ closedBall (0:X) 2 := by
    apply union_subset
    · rintro x ⟨t,hx⟩
      rw [mem_closedBall,dist_zero_right]
      exact (mass hx.1).trans (by norm_num)
    · exact iUnion_subset fun z => iUnion_subset fun _ => sdiff_subset.trans (jb z)
  have fin := lt_of_le_of_lt (measure_mono (μ := volume) sub) (isCompact_closedBall _ _).measure_lt_top
  apply (measureReal_mono cover fin.ne).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  apply (measureReal_biUnion_finset_le D waste).trans
  apply (Finset.sum_le_sum (fun z _ => removal (jj z) (jb z) z l r
    ((e z).trans inter_subset_left))).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul]
  rfl

end
end Octant

open Octant OMA.S_mo_452742 Set Metric MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_452742.main := by
  classical
  refine ⟨coarse_net,fun _ p => ⟨mesh p,voxels p⟩,?_,?_⟩
  · intro D
    have c : Continuous (error D) := by unfold error; fun_prop
    simpa [error] using c.tendsto 0
  intro D d h p r K V a b
  let F := K.powerset.filter connects
  obtain ⟨γ,t⟩ := motion
  have hF : F.Nonempty := ⟨track K γ,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (track_sub _ _),covered a γ t⟩⟩
  obtain ⟨S,m,l⟩ := F.exists_min_image (cost V) hF
  obtain ⟨u,c⟩ := Finset.mem_filter.mp m
  have k := Finset.mem_powerset.mp u
  have best (U) (e : U ⊆ K) (v : connects U) : cost V S ≤ cost V U :=
    l _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr e,v⟩)
  refine ⟨S,k,c,best,upper_bound a b k c,?_⟩
  intro g ok
  exact sub_le_iff_le_add.mpr ((best _ (track_sub K g) (covered a g ok)).trans
    (excess p r d a b g ok))
