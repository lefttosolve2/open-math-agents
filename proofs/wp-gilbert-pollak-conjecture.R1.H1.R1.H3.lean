import OMAReductions.R_wp_gilbert_pollak_conjecture_R1_H1_R1

-- Credit: @thehalvo

/-
# The five terminal case of the Gilbert Pollak conjecture

Du, Hwang and Yao proved this case in 1985. See also R. S. Booth,
The Steiner ratio for five points (1991). The proof here uses a
finite family of convex estimates on lengths.

* First intersections of paths give a network with three junctions.
  The paths share no edges, so their total length is at most the
  length of the input graph. Minimize over all junction positions
  and all orderings of the five terminals.
* If a terminal lies at its adjacent junction, use a comparison on
  four points or two comparisons on three points. The four point
  argument is included in the namespace Quadrilateral. At a collision
  of free junctions, variations of the network would give four unit
  vectors each pair of which makes an angle of at least 120 degrees.
* In the remaining case the three directions at each junction sum
  to zero. The planar Gram determinant fixes the directions up to
  relabeling. Every displacement is linear in seven nonnegative lengths.
* The lemma Fan.estimate splits the parameter space after a reflection
  into 204 cones with 59 distinct generating rays. Each cone carries
  a fixed distribution on four edge trees. Subadditivity and positive
  homogeneity of the mean cost reduce the estimate to the generators.
  Integer comparisons of squared distances certify upper bounds with
  denominator 384. Some tree in the distribution then meets the bound.

The imported estimates for walks and darts are due to @dzako.
Pentagon.five allows a connected graph with cycles as input.
-/

noncomputable section
open OMA.S_wp_gilbert_pollak_conjecture
open OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1
open SimpleGraph (Walk Dart)
namespace Quadrilateral

abbrev E := EuclideanSpace ℝ (Fin 2)

def length (a b c d x y : E) :=
  dist a x + dist b x + dist x y + dist c y + dist d y

def Network (a b c d : E) (L : ℝ) : Prop := ∃ x y, length a b c d x y ≤ L

section
variable {V : Type} {T : SimpleGraph V}

/-- Join a new point to a nonempty set without using any edge internal to the set. -/
lemma first_meeting (hT : T.Connected) (u : V) (S : Finset V) (hne : S.Nonempty) :
    ∃ w ∈ S, ∃ p : T.Walk u w, p.edges.Nodup ∧
      ∀ a b : V, ∀ q : T.Walk a b, (∀ z ∈ q.support, z ∈ S) →
        p.edges.Disjoint q.edges := by
  classical
  obtain ⟨v,hv⟩ := hne
  obtain ⟨p,hp⟩ := hT.exists_isPath u v
  have hon : (S.filter (· ∈ p.support)).Nonempty :=
    ⟨v,Finset.mem_filter.mpr ⟨hv,p.end_mem_support⟩⟩
  obtain ⟨w,hw,hm,hu⟩ := p.exists_mem_support_forall_mem_support_imp_eq S hon
  refine ⟨w,hw,p.takeUntil w hm,(hp.takeUntil hm).isTrail.edges_nodup,?_⟩
  intro a b q hq e he h
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hx := hu x (hq x (q.fst_mem_support_of_mem_edges h))
      ((p.takeUntil w hm).fst_mem_support_of_mem_edges he)
    have hy := hu y (hq y (q.snd_mem_support_of_mem_edges h))
      ((p.takeUntil w hm).snd_mem_support_of_mem_edges he)
    exact (q.adj_of_mem_edges h).ne (hx.trans hy.symm)

end

section
variable {Q : Finset E} {T : SimpleGraph Q} {a b c d x y : Q}

def walkCost (p : T.Walk a b) : ℝ :=
  (p.darts.map fun e : T.Dart => dist e.fst.1 e.snd.1).sum

lemma endpoint (p : T.Walk a b) : dist a.val b.val ≤ walkCost p :=
  walk_dist_le_sum_darts Q T p

lemma split_walk [DecidableEq Q] (p : T.Walk a b) (h : x ∈ p.support) :
    walkCost (p.takeUntil x h) + walkCost (p.dropUntil x h) = walkCost p := by
  have : walkCost ((p.takeUntil x h).append (p.dropUntil x h)) = walkCost p :=
    congrArg walkCost (p.take_spec h)
  simpa only [walkCost,Walk.darts_append,List.map_append,List.sum_append] using this

lemma via_one (p : T.Walk a b) (h : x ∈ p.support) :
    dist a.val x.val + dist x.val b.val ≤ walkCost p := by
  classical
  rw [← split_walk p h]
  exact add_le_add (endpoint _) (endpoint _)

end
end Quadrilateral
end

noncomputable section
open OMA.S_wp_gilbert_pollak_conjecture
open SimpleGraph (edge edge_adj sup_adj connected_iff_exists_forall_reachable)
open scoped Classical

namespace Quadrilateral

variable {P : Finset E} {L : ℝ} {a b c d : E}

lemma length_mono (G H : SimpleGraph P) (h : G ≤ H) : treeLength P G ≤ treeLength P H := by
  unfold treeLength
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => ?_) (by norm_num)
  by_cases hg : G.Adj x y
  · rw [if_pos hg,if_pos (h hg)]
  rw [if_neg hg]
  split
  · exact dist_nonneg
  · exact le_rfl

lemma length_union (G H : SimpleGraph P) :
    treeLength P (G ⊔ H) ≤ treeLength P G + treeLength P H := by
  unfold treeLength
  rw [← add_div,← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hg : G.Adj x y <;> by_cases hh : H.Adj x y <;>
    simp [sup_adj,hg,hh,dist_nonneg]

lemma length_edge (a b : P) : treeLength P (edge a b) ≤ dist a.val b.val := by
  let D := dist a.val b.val
  have h0 : 0 ≤ D := dist_nonneg
  have ht : (∑ x : P, ∑ y : P,
      ((if x = a then if y = b then D else 0 else 0) +
       (if x = b then if y = a then D else 0 else 0))) = D + D := by
    simp [Finset.sum_add_distrib,Finset.sum_ite_irrel]
  unfold treeLength
  change _ / 2 ≤ D
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_two,← ht]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split
  next h =>
    obtain ⟨h,hne⟩ := (edge_adj ..).mp h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [D,hne]
    · simp [D,hne,dist_comm]
  next =>
    split_ifs <;> simp [h0]

lemma reach_edge {G : SimpleGraph P} {x y : P} (h : edge x y ≤ G) : G.Reachable x y := by
  by_cases hh : x = y
  · subst y; exact .rfl
  exact (h ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hh⟩)).reachable

/-- Connect a specified subset within any ambient vertex set, leaving other
vertices available for further attachments. -/
def Built (S : Finset E) (D : ℝ) : Prop :=
  ∀ (P : Finset E), S ⊆ P → ∃ G : SimpleGraph P, treeLength P G ≤ D ∧
    ∀ x y : P, x.val ∈ S → y.val ∈ S → G.Reachable x y

def Forbidden (P : Finset E) (L : ℝ) : Prop :=
  ∀ D, Built P D → 2*L < Real.sqrt 3*D

lemma Built.edge (a b : E) : Built {a,b} (dist a b) := by
  intro P h
  let A : P := ⟨a,h (by simp)⟩
  let B : P := ⟨b,h (by simp)⟩
  refine ⟨SimpleGraph.edge A B,length_edge _ _,?_⟩
  have hab : (SimpleGraph.edge A B).Reachable A B := reach_edge le_rfl
  have link (x : P) (hx : x.val ∈ ({a,b} : Finset E)) :
      (SimpleGraph.edge A B).Reachable A x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with he|he
    · rw [show x = A from Subtype.ext he]
    rw [show x = B from Subtype.ext he]
    exact hab
  intro x y hx hy
  exact (link x hx).symm.trans (link y hy)

lemma Built.glue {S T : Finset E} {D F : ℝ} (s : Built S D) (t : Built T F)
    (hs : a ∈ S) (ht : a ∈ T) : Built (S ∪ T) (D+F) := by
  intro P h
  have h1 : S ⊆ P := fun _ hq => h (Finset.mem_union_left _ hq)
  have h2 : T ⊆ P := fun _ hq => h (Finset.mem_union_right _ hq)
  obtain ⟨G,hg,hu⟩ := s P h1
  obtain ⟨H,hh,hv⟩ := t P h2
  refine ⟨G ⊔ H,(length_union _ _).trans (add_le_add hg hh),?_⟩
  let A : P := ⟨a,h1 hs⟩
  have link (x : P) (hx : x.val ∈ S ∪ T) : (G ⊔ H).Reachable A x := by
    rcases Finset.mem_union.mp hx with he|he
    · exact (hu A x hs he).mono le_sup_left
    exact (hv A x ht he).mono le_sup_right
  intro x y hx hy
  exact (link x hx).symm.trans (link y hy)

lemma Built.attach {S : Finset E} {D : ℝ} (s : Built S D) (ha : a ∈ S) (b : E) :
    Built (insert b S) (D+dist a b) := by
  have eq : S ∪ {a,b} = insert b S := by
    ext w
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (h|rfl|rfl)
      · exact .inr h
      · exact .inr ha
      · exact .inl rfl
    rintro (h|h)
    · exact .inr (.inr h)
    exact .inl h
  rw [← eq]
  exact s.glue (Built.edge a b) ha (by simp)

lemma Built.finish {D : ℝ} (s : Built P D) (hn : P.Nonempty) :
    ∃ M : SimpleGraph P, M.IsTree ∧ treeLength P M ≤ D := by
  obtain ⟨G,hg,h⟩ := s P (Finset.Subset.refl _)
  obtain ⟨x,hx⟩ := hn
  have hc : G.Connected :=
    (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨x,hx⟩,fun y => h _ y hx y.property⟩
  obtain ⟨M,hM,ht⟩ := hc.exists_isTree_le
  exact ⟨M,ht,(length_mono _ _ hM).trans hg⟩

lemma Built.path (a b c d : E) : Built {a,b,c,d} (dist a b+dist b c+dist c d) := by
  have h := ((Built.edge a b).attach (a:=b) (by simp) c).attach (a:=c) (by simp) d
  rw [show ({a,b,c,d} : Finset E) = {d,c,a,b} by
    ext e; simp only [Finset.mem_insert,Finset.mem_singleton];tauto]
  exact h

lemma Built.star (a b c d : E) : Built {a,b,c,d} (dist a b+dist a c+dist a d) := by
  have h := ((Built.edge a b).attach (a:=a) (by simp) c).attach (a:=a) (by simp) d
  rw [show ({a,b,c,d} : Finset E) = {d,c,a,b} by
    ext e; simp only [Finset.mem_insert,Finset.mem_singleton];tauto]
  exact h

lemma Forbidden.path (bad : Forbidden P L) (h : P = {a,b,c,d}) :
    2*L < Real.sqrt 3 * (dist a b + dist b c + dist c d) :=
  bad _ (h.symm ▸ Built.path a b c d)

lemma Forbidden.star (bad : Forbidden P L) (h : P = {a,b,c,d}) :
    2*L < Real.sqrt 3 * (dist a b + dist a c + dist a d) :=
  bad _ (h.symm ▸ Built.star a b c d)

end Quadrilateral
end

noncomputable section
namespace Quadrilateral
open Metric
open scoped Classical

def Best (P : Finset E) (L : ℝ) : Prop :=
  ∀ a b c d : E, P = {a,b,c,d} → ∀ x y, L ≤ length a b c d x y

lemma attain (a b c d : E) :
    ∃ z : E × E, ∀ x y, length a b c d z.1 z.2 ≤ length a b c d x y := by
  let F : E × E → ℝ := fun z => length a b c d z.1 z.2
  let R := F (a,d)
  have hr : 0 ≤ R := by
    dsimp [R,F,length]; positivity
  let S := closedBall a R ×ˢ closedBall d R
  have hc : IsCompact S := (isCompact_closedBall a R).prod (isCompact_closedBall d R)
  have h0 : (a,d) ∈ S := ⟨mem_closedBall_self hr,mem_closedBall_self hr⟩
  have hf : Continuous F := by
    dsimp [F,length]; fun_prop
  obtain ⟨z,_,hz⟩ := hc.exists_isMinOn ⟨(a,d),h0⟩ hf.continuousOn
  refine ⟨z,fun x y => ?_⟩
  change F z ≤ F (x,y)
  rcases le_total (F (x,y)) R with hl|hl
  · apply hz
    dsimp [F,length] at hl
    refine ⟨mem_closedBall.mpr ?_,mem_closedBall.mpr ?_⟩
    · change dist x a ≤ R
      rw [dist_comm]
      linarith only [hl,dist_nonneg (x:=b) (y:=x),dist_nonneg (x:=x) (y:=y),
        dist_nonneg (x:=c) (y:=y),dist_nonneg (x:=d) (y:=y)]
    · change dist y d ≤ R
      rw [dist_comm]
      linarith only [hl,dist_nonneg (x:=a) (y:=x),dist_nonneg (x:=b) (y:=x),
        dist_nonneg (x:=x) (y:=y),dist_nonneg (x:=c) (y:=y)]
  exact (hz h0).trans hl

lemma optimize {P : Finset E} {L : ℝ} {a b c d : E}
    (hp : P = {a,b,c,d}) (h : Network a b c d L) :
    ∃ i j k l x y, P = {i,j,k,l} ∧ Best P (length i j k l x y) ∧ length i j k l x y ≤ L := by
  let A := E × E × E × E
  let S : Finset A := (P ×ˢ P ×ˢ P ×ˢ P).filter
    (fun p => P = {p.1,p.2.1,p.2.2.1,p.2.2.2})
  have mem (i j k l : E) (he : P = {i,j,k,l}) : (i,j,k,l) ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_product]
    refine ⟨?_,he⟩
    rw [he];simp
  choose Z hZ using attain
  let f : A → ℝ := fun p =>
    let z := Z p.1 p.2.1 p.2.2.1 p.2.2.2
    length p.1 p.2.1 p.2.2.1 p.2.2.2 z.1 z.2
  obtain ⟨⟨i,j,k,l⟩,hs,hm⟩ := Finset.exists_min_image S f ⟨_,mem a b c d hp⟩
  have H : Best P (f (i,j,k,l)) := by
    intro a' b' c' d' he x y
    exact (hm _ (mem _ _ _ _ he)).trans (hZ _ _ _ _ x y)
  obtain ⟨x,y,he⟩ := h
  exact ⟨i,j,k,l,(Z i j k l).1,(Z i j k l).2,(Finset.mem_filter.mp hs).2,H,
    (H a b c d hp x y).trans he⟩

end Quadrilateral
end

noncomputable section
namespace Quadrilateral
open scoped RealInnerProductSpace Classical

def ray (x a : E) := (dist a x)⁻¹ • (a-x)

def penalty (x a : E) : ℝ := if a = x then 1 else 0

def Median (a b c x : E) : Prop :=
  ∀ z : E, dist a x + dist b x + dist c x ≤ dist a z + dist b z + dist c z

lemma ray_norm {a x : E} (ha : a ≠ x) : ‖ray x a‖ = 1 := by
  have ht : 0 < dist a x := dist_pos.mpr ha
  rw [ray,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (dist a x)⁻¹),
    ← dist_eq_norm,inv_mul_cancel₀ ht.ne']

lemma along (x a : E) : dist a x • ray x a = a-x := by
  by_cases ha : a = x
  · simp [ha]
  rw [ray,smul_smul,mul_inv_cancel₀ (dist_pos.mpr ha).ne',one_smul]

/-- An upper tangent estimate with a quadratic error also at a terminal. -/
lemma shift (a x u : E) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    dist a (x+t • u) ≤ dist a x + t * (penalty x a * ‖u‖ - ⟪ray x a,u⟫) + t^2*C := by
  by_cases ha : a = x
  · refine ⟨0,fun t ht => ?_⟩
    subst a
    simp [ray,penalty,dist_eq_norm,norm_smul,Real.norm_of_nonneg ht]
  have ht : 0 < dist a x := dist_pos.mpr ha
  refine ⟨‖u‖^2/(2*dist a x),fun t h => ?_⟩
  have hd : dist a (x+t • u)^2 =
      dist a x ^ 2 - 2*t*(dist a x * ⟪ray x a,u⟫) + t^2*‖u‖^2 := by
    rw [← real_inner_smul_left,along,dist_eq_norm,← sub_sub,norm_sub_sq_real,
      real_inner_smul_right,norm_smul,Real.norm_of_nonneg h,dist_eq_norm]
    ring
  have hmul : 2*dist a x*(‖u‖^2 / (2*dist a x)) = ‖u‖^2 := by
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*dist a x ≠ 0)]
  rw [penalty,if_neg ha]
  apply le_of_mul_le_mul_left _ ht
  linarith only [hd,sq_nonneg (dist a (x+t • u)-dist a x),
    congrArg (fun z : ℝ => t^2*z) hmul]

lemma first_order (v C : ℝ) (hyp : ∀ t : ℝ, 0 ≤ t → 0 ≤ t*v+t^2*C) : 0 ≤ v := by
  by_contra! h
  obtain ⟨t,ht,hb⟩ : ∃ t : ℝ, 0 < t ∧ t*C < -v := by
    rcases lt_or_ge 0 C with hc|hc
    · refine ⟨(-v/2)/C,div_pos (div_pos (neg_pos.mpr h) (by norm_num)) hc,?_⟩
      rw [div_mul_cancel₀ _ hc.ne']
      linarith
    exact ⟨1,one_pos,by linarith⟩
  have hneg := mul_neg_of_pos_of_neg ht (show v+t*C<0 by linarith)
  linarith only [hyp t ht.le,hneg]

lemma Median.force {a b c x : E} (h : Median a b c x) :
    ‖ray x a + ray x b + ray x c‖ ≤ penalty x a + penalty x b + penalty x c := by
  let u := ray x a + ray x b + ray x c
  obtain ⟨A,ha⟩ := shift a x u
  obtain ⟨B,hb⟩ := shift b x u
  obtain ⟨C,hc⟩ := shift c x u
  let k := penalty x a + penalty x b + penalty x c
  have hd : 0 ≤ k * ‖u‖ - ⟪u,u⟫ := by
    apply first_order _ (A+B+C)
    intro t ht
    have hi : ⟪u,u⟫ = ⟪ray x a,u⟫ + ⟪ray x b,u⟫ + ⟪ray x c,u⟫ := by
      change ⟪ray x a + ray x b + ray x c,u⟫ = _
      rw [inner_add_left,inner_add_left]
    rw [hi]
    unfold k
    linarith only [ha t ht,hb t ht,hc t ht,h (x+t • u)]
  rw [real_inner_self_eq_norm_sq] at hd
  change ‖u‖ ≤ k
  rcases (norm_nonneg u).eq_or_lt with hu|hu
  · rw [← hu]
    unfold k penalty
    split_ifs <;> norm_num
  exact le_of_mul_le_mul_right (by linarith only [hd]) hu

lemma Median.balanced {a b c x : E} (h : Median a b c x)
    (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x) :
    ray x a + ray x b + ray x c = 0 := by
  apply norm_le_zero_iff.mp
  simpa [penalty,ha,hb,hc] using h.force

lemma Median.collision {a b x : E} (h : Median a b x x) (ha : a ≠ x) (hb : b ≠ x) :
    2*⟪ray x a,ray x b⟫ ≤ -1 := by
  have hn : ‖ray x a + ray x b‖ ≤ 1 := by
    have h0 : ray x x = 0 := by simp [ray]
    simpa [penalty,ha,hb,h0] using h.force
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [norm_add_sq_real,ray_norm ha,ray_norm hb] at hs
  linarith

end Quadrilateral
end

noncomputable section
namespace Quadrilateral
open scoped RealInnerProductSpace

lemma sixty {u v : E} (hu : ‖u‖=1) (hv : ‖v‖=1) (h : ‖u+v‖=1) :
    2 * ⟪u,v⟫ = -1 := by
  have e := norm_add_sq_real u v
  rw [hu,hv,h] at e
  linarith

lemma gram (a b c : E) :
    ⟪a,a⟫ * ⟪b,b⟫ * ⟪c,c⟫ + 2*⟪a,b⟫*⟪a,c⟫*⟪b,c⟫ =
    ⟪a,a⟫*⟪b,c⟫^2 + ⟪b,b⟫*⟪a,c⟫^2 + ⟪c,c⟫*⟪a,b⟫^2 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two]
  simp [RCLike.inner_apply]
  ring

/-- A nonzero unit sum determines the unordered pair of unit vectors in the plane. -/
lemma axis {u v w z : E} (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1) (hz : ‖z‖=1)
    (hs : u+v = w+z) (hn : ‖u+v‖=1) :
    w = u ∧ z = v ∨ w = v ∧ z = u := by
  have h1 := sixty hu hv hn
  have h2 := sixty hw hz (hs ▸ hn)
  have h3 : 2 * ⟪u+v,w⟫ = 1 := by
    rw [hs,inner_add_left,real_inner_self_eq_norm_sq,hw,real_inner_comm w z]
    linarith only [h2]
  have h4 : ⟪u+v,w-u⟫ = 0 := by
    rw [inner_sub_right,inner_add_left _ _ u,real_inner_self_eq_norm_sq,hu,real_inner_comm u v]
    linarith only [h1,h3]
  have h5 : ⟪u+v,w-v⟫ = 0 := by
    rw [inner_sub_right,inner_add_left _ _ v,real_inner_self_eq_norm_sq,hv]
    linarith only [h1,h3]
  have h6 : ⟪w-u,w-v⟫ = 0 := by
    rw [inner_add_left] at h3
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,hw,
      real_inner_comm v w]
    linarith only [h1,h3]
  have g := gram (u+v) (w-u) (w-v)
  simp only [h4,h5,h6,real_inner_self_eq_norm_sq,hn] at g
  have hor : w = u ∨ w = v := by simpa [sub_eq_zero] using g
  rcases hor with rfl|rfl
  · exact .inl ⟨rfl,add_left_cancel hs.symm⟩
  · exact .inr ⟨rfl,add_left_cancel (hs.symm.trans (add_comm _ _))⟩

lemma packing {u v w z : E} (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1) (hz : ‖z‖=1)
    (h1 : 2*⟪u,v⟫ ≤ -1) (h2 : 2*⟪u,w⟫ ≤ -1) (h3 : 2*⟪u,z⟫ ≤ -1)
    (h4 : 2*⟪v,w⟫ ≤ -1) (h5 : 2*⟪v,z⟫ ≤ -1) (h6 : 2*⟪w,z⟫ ≤ -1) : False := by
  have h := sq_nonneg ‖u+v+w+z‖
  simp only [norm_add_sq_real,inner_add_left,hu,hv,hw,hz] at h
  linarith only [h,h1,h2,h3,h4,h5,h6]

lemma norm_form {u v : E} (hu : ‖u‖=1) (hv : ‖v‖=1) (h : ‖u+v‖=1)
    (a b : ℝ) : ‖a • u + b • v‖ ^ 2 = a^2 - a*b + b^2 := by
  have hh := sixty hu hv h
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,hu,hv,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  linarith only [congrArg (fun x : ℝ => a*b*x) hh]

end Quadrilateral
end

noncomputable section
namespace Quadrilateral
open scoped RealInnerProductSpace

variable {a b c x : E}

lemma ratio (t : ℝ) (ht : 0 ≤ t) : Real.sqrt 3 * t ≤ 2 * t := by
  apply mul_le_mul_of_nonneg_right _ ht
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma Median.swap (m : Median a b c x) : Median b a c x := by
  intro z
  linarith only [m z]

lemma Median.roll (m : Median a b c x) : Median c a b x := by
  intro z
  linarith only [m z]

lemma Median.side (m : Median a b c x)
    (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x) (h : dist a x ≤ dist b x) :
    Real.sqrt 3 * dist a b ≤ dist a x + 2*dist b x := by
  have hs : ‖ray x a + ray x b‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_left (m.balanced ha hb hc),norm_neg,ray_norm hc]
  have he := norm_form (ray_norm ha) (ray_norm hb) hs (dist a x) (-(dist b x))
  rw [neg_smul,along,along,← sub_eq_add_neg,sub_sub_sub_cancel_right,← dist_eq_norm] at he
  have hn := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp : 0 ≤ dist a x := dist_nonneg
  have hq : 0 ≤ dist b x := dist_nonneg
  have hh : (Real.sqrt 3 * dist a b)^2 ≤ (dist a x + 2*dist b x)^2 := by
    rw [mul_pow,hn,he]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ dist b x + 2*dist a x by positivity)]
  exact le_of_sq_le_sq hh (by positivity)

def Via (a b c x : E) : Prop :=
  Real.sqrt 3 * (dist a b + dist a c) ≤ 2*(dist a x + dist b x + dist c x)

lemma Median.shortest (m : Median a b c x)
    (hb : dist a x ≤ dist b x) (hc : dist a x ≤ dist c x) : Via a b c x := by
  unfold Via
  by_cases h : a = x
  · subst x
    rw [dist_self,zero_add,dist_comm b a,dist_comm c a]
    exact ratio _ (add_nonneg dist_nonneg dist_nonneg)
  have h1 := dist_pos.mpr h
  have hb' := dist_pos.mp (h1.trans_le hb)
  have hc' := dist_pos.mp (h1.trans_le hc)
  linarith only [m.side h hb' hc' hb,m.roll.swap.side h hc' hb' hc]

lemma Median.two (m : Median a b c x) : Via a b c x ∨ Via b a c x ∨ Via c a b x := by
  rcases le_total (dist a x) (dist b x) with h|h
  · rcases le_total (dist a x) (dist c x) with k|k
    · exact .inl (m.shortest h k)
    · exact .inr (.inr (m.roll.shortest k (k.trans h)))
  · rcases le_total (dist b x) (dist c x) with k|k
    · exact .inr (.inl (m.swap.shortest h k))
    · exact .inr (.inr (m.roll.shortest (k.trans h) k))

end Quadrilateral
end

noncomputable section
namespace Quadrilateral
open scoped Classical

structure Opt (P : Finset E) (L : ℝ) (a b c d x y : E) : Prop where
  points : P = {a,b,c,d}
  eq : length a b c d x y = L
  minimal : Best P L
  bad : Forbidden P L

namespace Opt
variable {P : Finset E} {L : ℝ} {a b c d x y : E} (s : Opt P L a b c d x y)
include s

lemma left : Median a b y x := by
  intro z
  have h := s.minimal a b c d s.points z y
  rw [← s.eq] at h
  unfold length at h
  rw [dist_comm y x,dist_comm y z]
  linarith only [h]

lemma exchange : Opt P L b a c d x y := by
  refine ⟨?_,?_,s.minimal,s.bad⟩
  · rw [s.points,Finset.insert_comm a b]
  · rw [← s.eq]
    unfold length
    rw [add_comm (dist a x) (dist b x)]

lemma reverse : Opt P L c d a b y x := by
  refine ⟨?_,?_,s.minimal,s.bad⟩
  · rw [s.points]
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · rw [← s.eq]
    unfold length
    rw [dist_comm y x]
    ring

lemma tail : Opt P L a b d c x y := s.reverse.exchange.reverse

/-- If a junction is a terminal, only a three point median remains. -/
lemma first_free : a ≠ x := by
  intro e
  subst x
  have add := ratio (dist b a) dist_nonneg
  have he := s.eq
  unfold length at he
  rw [dist_self] at he
  rcases s.reverse.left.roll.two with h|h|h
  · have H := s.bad.star s.points
    rw [dist_comm a b] at H
    unfold Via at h
    linarith only [he,h,add,H]
  · have H := s.bad.path (a:=b) (b:=a) (c:=c) (d:=d) s.exchange.points
    rw [dist_comm a c] at H
    unfold Via at h
    linarith only [he,h,add,H]
  · have H := s.bad.path (a:=b) (b:=a) (c:=d) (d:=c) s.exchange.tail.points
    rw [dist_comm a d] at H
    unfold Via at h
    linarith only [he,h,add,H]

lemma separate : x ≠ y := by
  intro eq
  subst y
  have h : Opt P L a c b d x x := by
    refine ⟨?_,?_,s.minimal,s.bad⟩
    · rw [s.points]
      ext e
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    · rw [← s.eq]; unfold length; ring
  have k : Opt P L a d b c x x := by
    refine ⟨?_,?_,s.minimal,s.bad⟩
    · rw [s.points]
      ext e
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    · rw [← s.eq]; unfold length; ring
  have ha := s.first_free
  have hb := s.exchange.first_free
  have hc := s.reverse.first_free
  have hd := s.reverse.exchange.first_free
  exact packing (ray_norm ha) (ray_norm hb) (ray_norm hc) (ray_norm hd)
    (s.left.collision ha hb) (h.left.collision ha hc) (k.left.collision ha hd)
    (k.reverse.left.collision hb hc) (h.reverse.left.collision hb hd)
    (s.reverse.left.collision hc hd)

lemma balanced : ray x a + ray x b = -ray x y :=
  eq_neg_of_add_eq_zero_left
    (s.left.balanced s.first_free s.exchange.first_free s.separate.symm)

end Opt
end Quadrilateral
end

noncomputable section
namespace Quadrilateral
namespace Cones

/-- The five input coordinates are the four terminal lengths, then the central length.
The five output coordinates are the scaled distances AB, CD, AC, BD and BC. -/
abbrev Five (α : Type) := α × α × α × α × α
abbrev V := Five ℝ
abbrev N := Five ℕ

inductive Tree
  | bacd | abdc | abcd | starB | acdb | starC

def price {α : Type} [Add α] (t : Tree) (z : Five α) :=
  let (a,b,c,d,e) := z
  match t with
  | .bacd => a+b+c
  | .abdc => a+b+d
  | .abcd => a+b+e
  | .starB => a+d+e
  | .acdb => b+c+d
  | .starC => b+c+e

def total {α : Type} [Add α] (z : Five α) := z.1+z.2.1+z.2.2.1+z.2.2.2.1+z.2.2.2.2

def real (m : N) : V := (m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2)

lemma real_add (m n : N) : real (m+n) = real m + real n := by
  simp [real,Prod.mk_add_mk]

lemma price_mono (t : Tree) {z z' : V} (h : z ≤ z') : price t z ≤ price t z' := by
  rcases z with ⟨a,b,c,d,e⟩
  rcases z' with ⟨f,g,i,j,k⟩
  obtain ⟨ha,hb,hc,hd,he⟩ :
      a ≤ f ∧ b ≤ g ∧ c ≤ i ∧ d ≤ j ∧ e ≤ k := h
  cases t <;> simp only [price] <;> gcongr

lemma price_add (t : Tree) (z z' : V) : price t (z+z') = price t z + price t z' := by
  rcases z with ⟨a,b,c,d,e⟩
  rcases z' with ⟨f,g,i,j,k⟩
  cases t <;> simp [price] <;> ring

lemma price_mul (t : Tree) (k : ℝ) (z : V) : price t (k • z) = k * price t z := by
  rcases z with ⟨a,b,c,d,e⟩
  cases t <;> simp [price,Prod.smul_mk,mul_add]

lemma total_add (z z' : V) : total (z+z') = total z + total z' := by
  simp only [total,Prod.fst_add,Prod.snd_add]
  ring

lemma total_mul (k : ℝ) (z : V) : total (k • z) = k * total z := by
  simp [total,mul_add]

def segment (u v : E) (p q : ℝ) := Real.sqrt 3 * ‖p • u + q • v‖

def costs (u v : E) (z : V) : V :=
  let (p,q,r,t,h) := z
  (segment u (-v) p q, segment u (-v) t r, segment u v (p+h) (r+h),
   segment u v (t+h) (q+h), segment u v h (q+r+h))

def Fit (u v : E) (i j : Tree) (z : V) : Prop :=
  price i (costs u v z) + price j (costs u v z) ≤ 4 * total z

def Fits (u v : E) (z : V) : Prop := ∃ i j, Fit u v i j z

variable {u v : E} {i j : Tree} {z z' : V}

lemma segment_add (u v : E) (p q p' q' : ℝ) :
    segment u v (p+p') (q+q') ≤ segment u v p q + segment u v p' q' := by
  unfold segment
  rw [← mul_add,add_smul,add_smul,add_add_add_comm]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

lemma segment_mul (u v : E) (p q k : ℝ) (h : 0 ≤ k) :
    segment u v (k*p) (k*q) = k * segment u v p q := by
  unfold segment
  rw [mul_smul,mul_smul,← smul_add,norm_smul,Real.norm_of_nonneg h]
  ring

lemma costs_add (u v : E) (z z' : V) : costs u v (z+z') ≤ costs u v z + costs u v z' := by
  rcases z with ⟨p,q,r,t,h⟩
  rcases z' with ⟨a,b,c,d,e⟩
  refine ⟨segment_add _ _ _ _ _ _,segment_add _ _ _ _ _ _,?_,?_,?_⟩
  · change segment u v (p+a+(h+e)) (r+c+(h+e)) ≤ _
    rw [add_add_add_comm p a,add_add_add_comm r c]
    exact segment_add u v (p+h) (r+h) (a+e) (c+e)
  · change segment u v (t+d+(h+e)) (q+b+(h+e)) ≤ _
    rw [add_add_add_comm t d,add_add_add_comm q b]
    exact segment_add u v (t+h) (q+h) (d+e) (b+e)
  · change segment u v (h+e) (q+b+(r+c)+(h+e)) ≤ _
    rw [add_add_add_comm q b,add_add_add_comm (q+r) (b+c)]
    exact segment_add u v h (q+r+h) e (b+c+e)

lemma costs_mul (u v : E) (z : V) {k : ℝ} (hk : 0 ≤ k) :
    costs u v (k • z) = k • costs u v z := by
  rcases z with ⟨p,q,r,t,h⟩
  simp only [costs,Prod.smul_mk,smul_eq_mul,← mul_add,segment_mul _ _ _ _ k hk]

lemma Fit.add (f : Fit u v i j z) (g : Fit u v i j z') : Fit u v i j (z+z') := by
  apply (add_le_add (price_mono i (costs_add u v z z'))
    (price_mono j (costs_add u v z z'))).trans
  rw [price_add,price_add,total_add]
  unfold Fit at f g
  linarith only [f,g]

lemma Fit.mult (f : Fit u v i j z) {k : ℝ} (hk : 0 ≤ k) : Fit u v i j (k • z) := by
  unfold Fit
  rw [costs_mul _ _ _ hk,price_mul,price_mul,← mul_add,total_mul,mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left f hk

end Cones
end Quadrilateral
end

noncomputable section
namespace Quadrilateral.Cones

structure Frame (u v : E) : Prop where
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  hs : ‖u+v‖ = 1

/-- The second tuple bounds eight times the scaled distances. Squaring
gives integer comparisons with the factor 192 = 8 squared times 3. -/
def Check (m n : N) : Prop :=
  let (p,q,r,t,h) := m
  let (a,b,c,d,e) := n
  192*(p^2+p*q+q^2) ≤ a^2 ∧
  192*(t^2+t*r+r^2) ≤ b^2 ∧
  192*((p+h)^2+(r+h)^2) ≤ c^2+192*(p+h)*(r+h) ∧
  192*((t+h)^2+(q+h)^2) ≤ d^2+192*(t+h)*(q+h) ∧
  192*(h^2+(q+r+h)^2) ≤ e^2+192*h*(q+r+h)

instance (m n : N) : Decidable (Check m n) := by
  unfold Check
  dsimp only
  infer_instance

def Bound (u v : E) (m n : N) : Prop :=
  (8:ℝ) • costs u v (real m) ≤ real n

variable {u v : E} {i j : Tree} {m n : N}

lemma Frame.difference (f : Frame u v) {a b c : ℕ}
    (h : 192*(a^2+a*b+b^2) ≤ c^2) :
    8 * segment u (-v) a b ≤ (c:ℝ) := by
  have h' : 192*((a:ℝ)^2+a*b+(b:ℝ)^2) ≤ (c:ℝ)^2 := by exact_mod_cast h
  apply le_of_sq_le_sq _ (by positivity)
  unfold segment
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),smul_neg,← neg_smul,
    norm_form f.hu f.hv f.hs]
  linarith only [h']

lemma Frame.sum (f : Frame u v) {a b c : ℕ}
    (h : 192*(a^2+b^2) ≤ c^2+192*a*b) :
    8 * segment u v a b ≤ (c:ℝ) := by
  have h' : 192*((a:ℝ)^2+(b:ℝ)^2) ≤ (c:ℝ)^2+192*a*b := by exact_mod_cast h
  apply le_of_sq_le_sq _ (by positivity)
  unfold segment
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),norm_form f.hu f.hv f.hs]
  linarith only [h']

lemma Frame.bound (f : Frame u v) (h : Check m n) : Bound u v m n := by
  rcases m with ⟨p,q,r,t,s⟩
  rcases n with ⟨a,b,c,d,e⟩
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  refine ⟨f.difference ha,f.difference hb,?_,?_,?_⟩
  · simpa only [Nat.cast_add] using! f.sum hc
  · simpa only [Nat.cast_add] using! f.sum hd
  · simpa only [Nat.cast_add] using! f.sum he

lemma price_real (t : Tree) (n : N) : price t (real n) = ((price t n : ℕ) : ℝ) := by
  rcases n with ⟨a,b,c,d,e⟩
  cases t <;> simp [price,real]

lemma total_real (m : N) : total (real m) = ((total m : ℕ) : ℝ) := by
  simp [total,real]

lemma Bound.fit (b : Bound u v m n) (h : price i n + price j n ≤ 32 * total m) :
    Fit u v i j (real m) := by
  have hh := add_le_add (price_mono i b) (price_mono j b)
  rw [price_mul,price_mul,price_real,price_real] at hh
  have ht : ((price i n : ℕ) : ℝ) + ((price j n : ℕ) : ℝ) ≤ 32 * ((total m : ℕ) : ℝ) := by exact_mod_cast h
  unfold Fit
  rw [total_real]
  linarith only [hh,ht]

end Quadrilateral.Cones
end

noncomputable section
namespace Quadrilateral.Cones

def Cone (u v : E) (a b c d e : N) : Prop :=
  ∀ p q r t h : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ t → 0 ≤ h →
    Fits u v (p • real a + q • real b + r • real c + t • real d + h • real e)

variable {u v : E} {a b c d e : N}

/-- A fixed pair of trees suffices on a cone if its average cost
works at all five generators. -/
lemma seed (i j : Tree) (ha : Fit u v i j (real a)) (hb : Fit u v i j (real b))
    (hc : Fit u v i j (real c)) (hd : Fit u v i j (real d))
    (he : Fit u v i j (real e)) : Cone u v a b c d e := by
  intro _ _ _ _ _ hp hq hr ht hh
  exact ⟨i,j,((((ha.mult hp).add (hb.mult hq)).add (hc.mult hr)).add
    (hd.mult ht)).add (he.mult hh)⟩

/- To divide a cone, replace one of two generators by their sum.
Compare the two coefficients to choose which generator is replaced. -/
lemma split14 (l : Cone u v a (b+e) c d e)
    (w : Cone u v a b c d (b+e)) : Cone u v a b c d e := by
  intro p q r₀ t h hp hq hr ht hh
  rcases le_total q h with he|he
  · convert l p q r₀ t (h-q)
      hp hq hr ht (sub_nonneg.mpr he) using 1
    rw [real_add]
    module
  · convert w p (q-h) r₀ t h
      hp (sub_nonneg.mpr he) hr ht hh using 1
    rw [real_add]
    module

lemma split24 (l : Cone u v a b (c+e) d e)
    (w : Cone u v a b c d (c+e)) : Cone u v a b c d e := by
  intro p q r₀ t h hp hq hr ht hh
  rcases le_total r₀ h with he|he
  · convert l p q r₀ t (h-r₀)
      hp hq hr ht (sub_nonneg.mpr he) using 1
    rw [real_add]
    module
  · convert w p q (r₀-h) t h
      hp hq (sub_nonneg.mpr he) ht hh using 1
    rw [real_add]
    module

lemma split02 (l : Cone u v (a+c) b c d e)
    (w : Cone u v a b (a+c) d e) : Cone u v a b c d e := by
  intro p q r₀ t h hp hq hr ht hh
  rcases le_total p r₀ with he|he
  · convert l p q (r₀-p) t h
      hp hq (sub_nonneg.mpr he) ht hh using 1
    rw [real_add]
    module
  · convert w (p-r₀) q r₀ t h
      (sub_nonneg.mpr he) hq hr ht hh using 1
    rw [real_add]
    module

lemma split03 (l : Cone u v (a+d) b c d e)
    (w : Cone u v a b c (a+d) e) : Cone u v a b c d e := by
  intro p q r₀ t h hp hq hr ht hh
  rcases le_total p t with he|he
  · convert l p q r₀ (t-p) h
      hp hq hr (sub_nonneg.mpr he) hh using 1
    rw [real_add]
    module
  · convert w (p-t) q r₀ t h
      (sub_nonneg.mpr he) hq hr ht hh using 1
    rw [real_add]
    module

lemma split13 (l : Cone u v a (b+d) c d e)
    (w : Cone u v a b c (b+d) e) : Cone u v a b c d e := by
  intro p q r₀ t h hp hq hr ht hh
  rcases le_total q t with he|he
  · convert l p q r₀ (t-q) h
      hp hq hr (sub_nonneg.mpr he) hh using 1
    rw [real_add]
    module
  · convert w p (q-t) r₀ t h
      hp (sub_nonneg.mpr he) hr ht hh using 1
    rw [real_add]
    module

lemma split34 (l : Cone u v a b c (d+e) e)
    (w : Cone u v a b c d (d+e)) : Cone u v a b c d e := by
  intro p q r₀ t h hp hq hr ht hh
  rcases le_total t h with he|he
  · convert l p q r₀ t (h-t)
      hp hq hr ht (sub_nonneg.mpr he) using 1
    rw [real_add]
    module
  · convert w p q r₀ (t-h) h
      hp hq hr (sub_nonneg.mpr he) hh using 1
    rw [real_add]
    module

end Quadrilateral.Cones
end

noncomputable section
namespace Quadrilateral.Cones
variable {u v : E}

/- Integer upper bounds for the five scaled distances at the generating rays. -/

lemma ray10000 (f : Frame u v) : Bound u v (1,0,0,0,0) (14,0,14,0,0) :=
  f.bound (by decide)

lemma ray11001 (f : Frame u v) : Bound u v (1,1,0,0,1) (24,0,24,24,24) :=
  f.bound (by decide)

lemma ray11101 (f : Frame u v) : Bound u v (1,1,1,0,1) (24,14,28,24,37) :=
  f.bound (by decide)

lemma ray11110 (f : Frame u v) : Bound u v (1,1,1,1,0) (24,24,14,14,28) :=
  f.bound (by decide)

lemma ray00001 (f : Frame u v) : Bound u v (0,0,0,0,1) (0,0,14,14,14) :=
  f.bound (by decide)

lemma ray11100 (f : Frame u v) : Bound u v (1,1,1,0,0) (24,14,14,14,28) :=
  f.bound (by decide)

lemma ray11000 (f : Frame u v) : Bound u v (1,1,0,0,0) (24,0,14,14,14) :=
  f.bound (by decide)

lemma ray32121 (f : Frame u v) : Bound u v (3,2,1,2,1) (61,37,48,42,50) :=
  f.bound (by decide)

lemma ray11011 (f : Frame u v) : Bound u v (1,1,0,1,1) (24,14,24,28,24) :=
  f.bound (by decide)

lemma ray21011 (f : Frame u v) : Bound u v (2,1,0,1,1) (37,14,37,28,24) :=
  f.bound (by decide)

lemma ray11010 (f : Frame u v) : Bound u v (1,1,0,1,0) (24,14,14,14,14) :=
  f.bound (by decide)

lemma ray10100 (f : Frame u v) : Bound u v (1,0,1,0,0) (14,14,14,0,14) :=
  f.bound (by decide)

lemma ray10111 (f : Frame u v) : Bound u v (1,0,1,1,1) (14,24,28,24,24) :=
  f.bound (by decide)

lemma ray10110 (f : Frame u v) : Bound u v (1,0,1,1,0) (14,24,14,14,14) :=
  f.bound (by decide)

lemma ray21121 (f : Frame u v) : Bound u v (2,1,1,2,1) (37,37,37,37,37) :=
  f.bound (by decide)

lemma ray21120 (f : Frame u v) : Bound u v (2,1,1,2,0) (37,37,24,24,28) :=
  f.bound (by decide)

lemma ray10010 (f : Frame u v) : Bound u v (1,0,0,1,0) (14,14,14,14,0) :=
  f.bound (by decide)

/- The orders of the four pendant lengths with p largest.
Averaging two trees handles cones crossing a change of optimal tree. -/

lemma region_pqrt (f : Frame u v) :
    Cone u v (1,0,0,0,0) (1,1,0,0,0) (1,1,1,0,0) (1,1,1,1,0) (0,0,0,0,1) := by
  refine split14 ?_ ?_
  · refine split24 ?_ ?_
    · exact seed .abdc .abdc
        ((ray10000 f).fit (by decide))
        ((ray11001 f).fit (by decide))
        ((ray11101 f).fit (by decide))
        ((ray11110 f).fit (by decide))
        ((ray00001 f).fit (by decide))
    · exact seed .abdc .acdb
        ((ray10000 f).fit (by decide))
        ((ray11001 f).fit (by decide))
        ((ray11100 f).fit (by decide))
        ((ray11110 f).fit (by decide))
        ((ray11101 f).fit (by decide))
  · exact seed .acdb .acdb
      ((ray10000 f).fit (by decide))
      ((ray11000 f).fit (by decide))
      ((ray11100 f).fit (by decide))
      ((ray11110 f).fit (by decide))
      ((ray11001 f).fit (by decide))

lemma region_pqtr (f : Frame u v) :
    Cone u v (1,0,0,0,0) (1,1,0,0,0) (1,1,0,1,0) (1,1,1,1,0) (0,0,0,0,1) := by
  refine split14 ?_ ?_
  · refine split24 ?_ ?_
    · refine split02 ?_ ?_
      · refine split03 ?_ ?_
        · exact seed .bacd .abdc
            ((ray32121 f).fit (by decide))
            ((ray11001 f).fit (by decide))
            ((ray11011 f).fit (by decide))
            ((ray11110 f).fit (by decide))
            ((ray00001 f).fit (by decide))
        · exact seed .abdc .abcd
            ((ray21011 f).fit (by decide))
            ((ray11001 f).fit (by decide))
            ((ray11011 f).fit (by decide))
            ((ray32121 f).fit (by decide))
            ((ray00001 f).fit (by decide))
      · exact seed .abdc .abdc
          ((ray10000 f).fit (by decide))
          ((ray11001 f).fit (by decide))
          ((ray21011 f).fit (by decide))
          ((ray11110 f).fit (by decide))
          ((ray00001 f).fit (by decide))
    · exact seed .abdc .starC
        ((ray10000 f).fit (by decide))
        ((ray11001 f).fit (by decide))
        ((ray11010 f).fit (by decide))
        ((ray11110 f).fit (by decide))
        ((ray11011 f).fit (by decide))
  · exact seed .acdb .acdb
      ((ray10000 f).fit (by decide))
      ((ray11000 f).fit (by decide))
      ((ray11010 f).fit (by decide))
      ((ray11110 f).fit (by decide))
      ((ray11001 f).fit (by decide))

lemma region_prqt (f : Frame u v) :
    Cone u v (1,0,0,0,0) (1,0,1,0,0) (1,1,1,0,0) (1,1,1,1,0) (0,0,0,0,1) := by
  refine split24 ?_ ?_
  · exact seed .abdc .abdc
      ((ray10000 f).fit (by decide))
      ((ray10100 f).fit (by decide))
      ((ray11101 f).fit (by decide))
      ((ray11110 f).fit (by decide))
      ((ray00001 f).fit (by decide))
  · exact seed .abdc .acdb
      ((ray10000 f).fit (by decide))
      ((ray10100 f).fit (by decide))
      ((ray11100 f).fit (by decide))
      ((ray11110 f).fit (by decide))
      ((ray11101 f).fit (by decide))

lemma region_prtq (f : Frame u v) :
    Cone u v (1,0,0,0,0) (1,0,1,0,0) (1,0,1,1,0) (1,1,1,1,0) (0,0,0,0,1) := by
  refine split24 ?_ ?_
  · exact seed .abdc .abdc
      ((ray10000 f).fit (by decide))
      ((ray10100 f).fit (by decide))
      ((ray10111 f).fit (by decide))
      ((ray11110 f).fit (by decide))
      ((ray00001 f).fit (by decide))
  · exact seed .abdc .starB
      ((ray10000 f).fit (by decide))
      ((ray10100 f).fit (by decide))
      ((ray10110 f).fit (by decide))
      ((ray11110 f).fit (by decide))
      ((ray10111 f).fit (by decide))

lemma region_ptqr (f : Frame u v) :
    Cone u v (1,0,0,0,0) (1,0,0,1,0) (1,1,0,1,0) (1,1,1,1,0) (0,0,0,0,1) := by
  refine split24 ?_ ?_
  · refine split13 ?_ ?_
    · refine split14 ?_ ?_
      · refine split02 ?_ ?_
        · refine split03 ?_ ?_
          · exact seed .bacd .abdc
              ((ray32121 f).fit (by decide))
              ((ray21121 f).fit (by decide))
              ((ray11011 f).fit (by decide))
              ((ray11110 f).fit (by decide))
              ((ray00001 f).fit (by decide))
          · exact seed .abdc .abcd
              ((ray21011 f).fit (by decide))
              ((ray21121 f).fit (by decide))
              ((ray11011 f).fit (by decide))
              ((ray32121 f).fit (by decide))
              ((ray00001 f).fit (by decide))
        · exact seed .abdc .abdc
            ((ray10000 f).fit (by decide))
            ((ray21121 f).fit (by decide))
            ((ray21011 f).fit (by decide))
            ((ray11110 f).fit (by decide))
            ((ray00001 f).fit (by decide))
      · exact seed .abdc .starC
          ((ray10000 f).fit (by decide))
          ((ray21120 f).fit (by decide))
          ((ray11011 f).fit (by decide))
          ((ray11110 f).fit (by decide))
          ((ray21121 f).fit (by decide))
    · refine split34 ?_ ?_
      · exact seed .abcd .abcd
          ((ray10000 f).fit (by decide))
          ((ray10010 f).fit (by decide))
          ((ray11011 f).fit (by decide))
          ((ray21121 f).fit (by decide))
          ((ray00001 f).fit (by decide))
      · exact seed .starC .starC
          ((ray10000 f).fit (by decide))
          ((ray10010 f).fit (by decide))
          ((ray11011 f).fit (by decide))
          ((ray21120 f).fit (by decide))
          ((ray21121 f).fit (by decide))
  · refine split13 ?_ ?_
    · exact seed .abdc .starC
        ((ray10000 f).fit (by decide))
        ((ray21120 f).fit (by decide))
        ((ray11010 f).fit (by decide))
        ((ray11110 f).fit (by decide))
        ((ray11011 f).fit (by decide))
    · exact seed .starC .starC
        ((ray10000 f).fit (by decide))
        ((ray10010 f).fit (by decide))
        ((ray11010 f).fit (by decide))
        ((ray21120 f).fit (by decide))
        ((ray11011 f).fit (by decide))

lemma region_ptrq (f : Frame u v) :
    Cone u v (1,0,0,0,0) (1,0,0,1,0) (1,0,1,1,0) (1,1,1,1,0) (0,0,0,0,1) := by
  refine split24 ?_ ?_
  · refine split13 ?_ ?_
    · refine split14 ?_ ?_
      · exact seed .abdc .abdc
          ((ray10000 f).fit (by decide))
          ((ray21121 f).fit (by decide))
          ((ray10111 f).fit (by decide))
          ((ray11110 f).fit (by decide))
          ((ray00001 f).fit (by decide))
      · exact seed .abdc .starB
          ((ray10000 f).fit (by decide))
          ((ray21120 f).fit (by decide))
          ((ray10111 f).fit (by decide))
          ((ray11110 f).fit (by decide))
          ((ray21121 f).fit (by decide))
    · refine split34 ?_ ?_
      · exact seed .abcd .abcd
          ((ray10000 f).fit (by decide))
          ((ray10010 f).fit (by decide))
          ((ray10111 f).fit (by decide))
          ((ray21121 f).fit (by decide))
          ((ray00001 f).fit (by decide))
      · exact seed .starB .starB
          ((ray10000 f).fit (by decide))
          ((ray10010 f).fit (by decide))
          ((ray10111 f).fit (by decide))
          ((ray21120 f).fit (by decide))
          ((ray21121 f).fit (by decide))
  · refine split13 ?_ ?_
    · exact seed .abdc .starB
        ((ray10000 f).fit (by decide))
        ((ray21120 f).fit (by decide))
        ((ray10110 f).fit (by decide))
        ((ray11110 f).fit (by decide))
        ((ray10111 f).fit (by decide))
    · exact seed .starB .starB
        ((ray10000 f).fit (by decide))
        ((ray10010 f).fit (by decide))
        ((ray10110 f).fit (by decide))
        ((ray21120 f).fit (by decide))
        ((ray10111 f).fit (by decide))

end Quadrilateral.Cones
end

noncomputable section
namespace Quadrilateral.Cones

lemma sorted (q r t : ℝ) :
    r ≤ q ∧ t ≤ r ∨ t ≤ q ∧ r ≤ t ∨ q ≤ r ∧ t ≤ q ∨
    t ≤ r ∧ q ≤ t ∨ q ≤ t ∧ r ≤ q ∨ r ≤ t ∧ q ≤ r := by
  grind

/-- The longest pendant edge is at A. The other three have six possible orders. -/
theorem estimate {u v : E} (f : Frame u v) {p q r t h : ℝ}
    (nq : 0 ≤ q) (nr : 0 ≤ r) (nt : 0 ≤ t) (nh : 0 ≤ h)
    (hq : q ≤ p) (hr : r ≤ p) (ht : t ≤ p) :
    Fits u v (p,q,r,t,h) := by
  rcases sorted q r t with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have m := region_pqrt f (p-q) (q-r) (r-t) t h (sub_nonneg.mpr hq)
      (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) nt nh
    convert m using 1
    ext <;> simp [real]
  · have m := region_pqtr f (p-q) (q-t) (t-r) r h (sub_nonneg.mpr hq)
      (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) nr nh
    convert m using 1
    ext <;> simp [real]
  · have m := region_prqt f (p-r) (r-q) (q-t) t h (sub_nonneg.mpr hr)
      (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) nt nh
    convert m using 1
    ext <;> simp [real]
  · have m := region_prtq f (p-r) (r-t) (t-q) q h (sub_nonneg.mpr hr)
      (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) nq nh
    convert m using 1
    ext <;> simp [real]
  · have m := region_ptqr f (p-t) (t-q) (q-r) r h (sub_nonneg.mpr ht)
      (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) nr nh
    convert m using 1
    ext <;> simp [real]
  · have m := region_ptrq f (p-t) (t-r) (r-q) q h (sub_nonneg.mpr ht)
      (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) nq nh
    convert m using 1
    ext <;> simp [real]

end Quadrilateral.Cones
end

noncomputable section
namespace Quadrilateral
open Cones
open scoped Classical

def actual (a b c d : E) : V :=
  (Real.sqrt 3 * dist a b,Real.sqrt 3 * dist c d,Real.sqrt 3 * dist a c,
   Real.sqrt 3 * dist b d,Real.sqrt 3 * dist b c)

lemma Forbidden.combo {P : Finset E} {L : ℝ} {a b c d : E} (bad : Forbidden P L)
    (hp : P = {a,b,c,d}) (i : Tree) : 2*L < price i (actual a b c d) := by
  cases i <;> simp only [actual,price]
  · have h := bad.path (a:=b) (b:=a) (c:=c) (d:=d) (by
      rw [hp,Finset.insert_comm a b])
    rw [dist_comm b a] at h
    linarith only [h]
  · have h := bad.path (a:=a) (b:=b) (c:=d) (d:=c) (by
      rw [hp];ext e;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    rw [dist_comm d c] at h
    linarith only [h]
  · linarith only [bad.path hp]
  · have h := bad.star (a:=b) (b:=a) (c:=c) (d:=d) (by
      rw [hp,Finset.insert_comm a b])
    rw [dist_comm b a] at h
    linarith only [h]
  · have h := bad.path (a:=a) (b:=c) (c:=d) (d:=b) (by
      rw [hp];ext e;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    rw [dist_comm d b] at h
    linarith only [h]
  · have h := bad.star (a:=c) (b:=d) (c:=a) (d:=b) (by
      rw [hp];ext e;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    rw [dist_comm c a,dist_comm c b] at h
    linarith only [h]

lemma diagram {a b c d x y u v : E} {p q r t h : ℝ}
    (ha : p • u = x-a) (hb : q • v = x-b) (hc : r • v = c-y)
    (hd : t • u = d-y) (he : h • (u+v) = y-x) :
    costs u v (p,q,r,t,h) = actual a b c d := by
  have ac : (p+h) • u + (r+h) • v = c-a := by
    rw [add_smul,add_smul,ha,hc,add_add_add_comm,← smul_add,he]
    abel
  have bd : (t+h) • u + (q+h) • v = d-b := by
    rw [add_smul,add_smul,hd,hb,add_add_add_comm,← smul_add,he]
    abel
  have bc : h • u + (q+r+h) • v = c-b := by
    rw [add_smul,add_smul,hb,hc,add_left_comm,← smul_add,he]
    abel
  have ab : p • u + q • (-v) = b-a := by rw [smul_neg,ha,hb];abel
  have cd : t • u + r • (-v) = d-c := by rw [smul_neg,hd,hc];abel
  simp only [costs,Cones.segment,actual,ac,bd,bc,ab,cd,← dist_eq_norm]
  rw [dist_comm b a,dist_comm d c,dist_comm c a,dist_comm d b,dist_comm c b]

lemma opposite (x y : E) : -ray y x = ray x y := by
  rw [ray,ray,dist_comm x y,← smul_neg,neg_sub]

namespace Opt
variable {P : Finset E} {L : ℝ} {a b c d x y : E} (s : Opt P L a b c d x y)
include s

lemma center : -ray x a + -ray x b = ray x y := by
  rw [← neg_add,s.balanced,neg_neg]

lemma frame : Frame (-ray x a) (-ray x b) :=
  ⟨by rw [norm_neg,ray_norm s.first_free],
   by rw [norm_neg,ray_norm s.exchange.first_free],
   by rw [s.center,ray_norm s.separate.symm]⟩

lemma aligned (hb : dist b x ≤ dist a x) (hc : dist c y ≤ dist a x)
    (hd : dist d y ≤ dist a x) (ec : ray y c = -ray x b) (ed : ray y d = -ray x a) :
    False := by
  have ha' : dist a x • (-ray x a) = x-a := by rw [smul_neg,along,neg_sub]
  have hb' : dist b x • (-ray x b) = x-b := by rw [smul_neg,along,neg_sub]
  have hc' : dist c y • (-ray x b) = c-y := by rw [← ec,along]
  have hd' : dist d y • (-ray x a) = d-y := by rw [← ed,along]
  have he : dist x y • (-ray x a + -ray x b) = y-x := by
    rw [s.center,dist_comm x y,along]
  obtain ⟨i,j,h⟩ := estimate s.frame dist_nonneg dist_nonneg dist_nonneg
    (dist_nonneg (x:=x) (y:=y)) hb hc hd
  unfold Fit at h
  rw [diagram ha' hb' hc' hd' he] at h
  have ht : total (dist a x,dist b x,dist c y,dist d y,dist x y) = L := by
    rw [← s.eq];simp only [total,length];ring
  rw [ht] at h
  linarith only [s.bad.combo s.points i,s.bad.combo s.points j,h]

lemma longest (hb : dist b x ≤ dist a x) (hc : dist c y ≤ dist a x)
    (hd : dist d y ≤ dist a x) : False := by
  have h : -ray x a + -ray x b = ray y c + ray y d := by
    rw [s.center,s.reverse.balanced,opposite]
  rcases axis s.frame.hu s.frame.hv (ray_norm s.reverse.first_free)
      (ray_norm s.reverse.exchange.first_free) h s.frame.hs with ⟨u,v⟩|⟨u,v⟩
  · exact s.tail.aligned hb hd hc v u
  exact s.aligned hb hc hd u v

lemma impossible : False := by
  have hx :
      (dist b x ≤ dist a x ∧ dist c y ≤ dist a x ∧ dist d y ≤ dist a x) ∨
      (dist a x ≤ dist b x ∧ dist c y ≤ dist b x ∧ dist d y ≤ dist b x) ∨
      (dist d y ≤ dist c y ∧ dist a x ≤ dist c y ∧ dist b x ≤ dist c y) ∨
      (dist c y ≤ dist d y ∧ dist a x ≤ dist d y ∧ dist b x ≤ dist d y) := by grind
  rcases hx with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · exact s.longest p q r
  · exact s.exchange.longest p q r
  · exact s.reverse.longest p q r
  exact s.reverse.exchange.longest p q r

end Opt
end Quadrilateral
end

namespace Quadrilateral

lemma build_four {P : Finset E} {a b c d : E} {L : ℝ}
    (hp : P = {a,b,c,d}) (h : Network a b c d L) :
    ∃ D, Built P D ∧ Real.sqrt 3 * D ≤ 2 * L := by
  obtain ⟨i,j,k,l,x,y,hm,hmin,hl⟩ := optimize hp h
  by_contra! hn
  have hf : Forbidden P (length i j k l x y) := by
    intro D hD
    linarith only [hn D hD,hl]
  have hs : Opt P (length i j k l x y) i j k l x y := ⟨hm,rfl,hmin,hf⟩
  exact hs.impossible

end Quadrilateral

namespace Pentagon
open Quadrilateral
open SimpleGraph (Walk Dart)

section
variable {V : Type} {T : SimpleGraph V} {a b c d x y : V}

lemma edge_split [DecidableEq V] (p : T.Walk a b) (hx : x ∈ p.support) :
    p.edges = (p.takeUntil x hx).edges ++ (p.dropUntil x hx).edges := by
  rw [← Walk.edges_append,p.take_spec hx]

/-- A tripod with no repeated edges. The arms may have zero length. -/
lemma tripod (ht : T.Connected) (a b c : V) :
    ∃ x : V, ∃ p : T.Walk a x, ∃ q : T.Walk b x, ∃ r : T.Walk c x,
      (p.edges ++ q.edges ++ r.edges).Nodup := by
  classical
  obtain ⟨w,hw⟩ := ht.exists_isPath a b
  obtain ⟨x,hx,r,hr,hdis⟩ := first_meeting ht c w.support.toFinset
    ⟨a,List.mem_toFinset.mpr w.start_mem_support⟩
  have hm := List.mem_toFinset.mp hx
  have H : (w.edges ++ r.edges).Nodup := List.nodup_append'.mpr
    ⟨hw.isTrail.edges_nodup,hr,(hdis a b w fun _ h => List.mem_toFinset.mpr h).symm⟩
  rw [edge_split w hm] at H
  refine ⟨x,w.takeUntil x hm,(w.dropUntil x hm).reverse,r,?_⟩
  rw [Walk.edges_reverse]
  exact (((List.reverse_perm _).append_left _).append_right _).nodup_iff.mpr H

def Arms (T : SimpleGraph V) (a b c d : V) : Prop :=
  ∃ x y : V, ∃ p : T.Walk a x, ∃ q : T.Walk b x, ∃ w : T.Walk x y,
    ∃ r : T.Walk c y, ∃ s : T.Walk d y,
      (p.edges ++ q.edges ++ w.edges ++ r.edges ++ s.edges).Nodup

lemma fourth (p : T.Walk a x) (q : T.Walk b x) (r : T.Walk c x) (s : T.Walk d y)
    (hy : y ∈ p.support) (hn : (p.edges ++ q.edges ++ r.edges ++ s.edges).Nodup) :
    Arms T a d b c := by
  classical
  rw [edge_split p hy] at hn
  refine ⟨y,x,p.takeUntil y hy,s,p.dropUntil y hy,q,r,?_⟩
  simp only [List.append_assoc] at hn ⊢
  have eq : ((p.dropUntil y hy).edges ++ q.edges ++ r.edges) ++ s.edges =
      (p.dropUntil y hy).edges ++ (q.edges ++ (r.edges ++ s.edges)) := by
    simp only [List.append_assoc]
  have hh := (List.perm_append_comm :
    List.Perm (s.edges ++ ((p.dropUntil y hy).edges ++ q.edges ++ r.edges))
      (((p.dropUntil y hy).edges ++ q.edges ++ r.edges) ++ s.edges))
  rw [eq,List.append_assoc (p.dropUntil y hy).edges] at hh
  exact (hh.append_left _).nodup_iff.mpr hn

lemma all_arms (ht : T.Connected) (a b c d : V) :
    Arms T a d b c ∨ Arms T b d a c ∨ Arms T c d a b := by
  classical
  obtain ⟨x,p,q,r,hn⟩ := tripod ht a b c
  let S := (p.support ++ q.support ++ r.support).toFinset
  obtain ⟨y,hy,s,hs,hu⟩ := first_meeting ht d S
    ⟨a,by simp [S]⟩
  have h1 := hu a x p (by intro t h; simp [S,h])
  have h2 := hu b x q (by intro t h; simp [S,h])
  have h3 := hu c x r (by intro t h; simp [S,h])
  have H : (p.edges ++ q.edges ++ r.edges ++ s.edges).Nodup := by
    refine List.nodup_append'.mpr ⟨hn,hs,?_⟩
    intro e he hm
    simp only [List.mem_append] at he
    rcases he with (h|h)|h
    · exact h1 hm h
    · exact h2 hm h
    exact h3 hm h
  simp only [S,List.mem_toFinset,List.mem_append] at hy
  rcases hy with (h|h)|h
  · exact .inl (fourth p q r s h H)
  · refine .inr (.inl (fourth q p r s h ?_))
    exact ((List.perm_append_comm.append_right _).append_right _).nodup_iff.mpr H
  · refine .inr (.inr (fourth r p q s h ?_))
    rw [List.append_assoc r.edges p.edges q.edges]
    exact (List.perm_append_comm.append_right _).nodup_iff.mpr H

end
end Pentagon


noncomputable section
namespace Pentagon
open Quadrilateral Metric
open scoped Classical

/-- Two pairs meet at x and y, with the fifth terminal joined at z. -/
def route (a b c d e x y z : E) :=
  dist a x + dist b x + dist c y + dist d y + dist e z + dist x z + dist y z

def ExistsNet (P : Finset E) (L : ℝ) : Prop :=
  ∃ a b c d e x y z : E, P = {a,b,c,d,e} ∧ route a b c d e x y z ≤ L

def Minimal (P : Finset E) (L : ℝ) : Prop :=
  ∀ a b c d e : E, P = {a,b,c,d,e} → ∀ x y z, L ≤ route a b c d e x y z

structure Opt (P : Finset E) (L : ℝ) (a b c d e x y z : E) : Prop where
  pts : P = {a,b,c,d,e}
  val : route a b c d e x y z = L
  best : Minimal P L
  bad : Forbidden P L

lemma attain (a b c d e : E) :
    ∃ w : E × E × E, ∀ x y z, route a b c d e w.1 w.2.1 w.2.2 ≤
      route a b c d e x y z := by
  let F : E × E × E → ℝ := fun w => route a b c d e w.1 w.2.1 w.2.2
  let R := F (a,c,e)
  have hr : 0 ≤ R := by dsimp [R,F,route];positivity
  let S := closedBall a R ×ˢ closedBall c R ×ˢ closedBall e R
  have hc : IsCompact S := (isCompact_closedBall a R).prod
    ((isCompact_closedBall c R).prod (isCompact_closedBall e R))
  have h0 : (a,c,e) ∈ S :=
    ⟨mem_closedBall_self hr,mem_closedBall_self hr,mem_closedBall_self hr⟩
  have hf : Continuous F := by dsimp [F,route];fun_prop
  obtain ⟨w,_,hw⟩ := hc.exists_isMinOn ⟨(a,c,e),h0⟩ hf.continuousOn
  refine ⟨w,fun x y z => ?_⟩
  change F w ≤ F (x,y,z)
  rcases le_total (F (x,y,z)) R with h|h
  · apply hw
    dsimp [F,route] at h
    have ha : 0 ≤ dist a x := dist_nonneg
    have hb : 0 ≤ dist b x := dist_nonneg
    have hc' : 0 ≤ dist c y := dist_nonneg
    have hd : 0 ≤ dist d y := dist_nonneg
    have he : 0 ≤ dist e z := dist_nonneg
    have hx : 0 ≤ dist x z := dist_nonneg
    have hy : 0 ≤ dist y z := dist_nonneg
    change x ∈ closedBall a R ∧ y ∈ closedBall c R ∧ z ∈ closedBall e R
    rw [mem_closedBall,mem_closedBall,mem_closedBall,dist_comm x a,dist_comm y c,dist_comm z e]
    exact ⟨by linarith,by linarith,by linarith⟩
  exact (hw h0).trans h

lemma optimal {P : Finset E} {L : ℝ} (net : ExistsNet P L) (bad : Forbidden P L) :
    ∃ l a b c d e x y z, Opt P l a b c d e x y z := by
  obtain ⟨a,b,c,d,e,x,y,z,hp,hl⟩ := net
  let A := E × E × E × E × E
  let S : Finset A := (P ×ˢ P ×ˢ P ×ˢ P ×ˢ P).filter
    (fun p => P = {p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2})
  have mem (i j k l m : E) (h : P = {i,j,k,l,m}) : (i,j,k,l,m) ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_product]
    refine ⟨?_,h⟩
    rw [h];simp
  choose Z hZ using attain
  let f : A → ℝ := fun p =>
    let w := Z p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    route p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 w.1 w.2.1 w.2.2
  obtain ⟨⟨i,j,k,l,m⟩,hs,hm⟩ := Finset.exists_min_image S f ⟨_,mem a b c d e hp⟩
  have H : Minimal P (f (i,j,k,l,m)) := by
    intro i' j' k' l' m' he x' y' z'
    exact (hm _ (mem _ _ _ _ _ he)).trans (hZ _ _ _ _ _ x' y' z')
  let w := Z i j k l m
  refine ⟨f (i,j,k,l,m),i,j,k,l,m,w.1,w.2.1,w.2.2,
    ⟨(Finset.mem_filter.mp hs).2,rfl,H,?_⟩⟩
  intro D hD
  linarith only [bad D hD,H a b c d e hp x y z,hl]

end Pentagon
end

noncomputable section
namespace Pentagon
open Quadrilateral
open OMA.S_wp_gilbert_pollak_conjecture
open OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1
open SimpleGraph (Walk Dart)
open scoped Classical

variable {P Q : Finset E} {T : SimpleGraph Q} {a b c d e : Q}

set_option maxHeartbeats 750000 in
lemma Arms.expand (h : Arms T a b c d) (htree : T.Connected) (e : Q)
    (hp : P = {a.val,b.val,c.val,d.val,e.val}) : ExistsNet P (treeLength Q T) := by
  obtain ⟨x,y,p,q,w,r,s,hn⟩ := h
  let S := (p.support ++ q.support ++ w.support ++ r.support ++ s.support).toFinset
  obtain ⟨z,hz,t,ht,hu⟩ := first_meeting htree e S ⟨a,by simp [S]⟩
  have h1 := hu a x p (by intro i hi; simp [S,hi])
  have h2 := hu b x q (by intro i hi; simp [S,hi])
  have h3 := hu x y w (by intro i hi; simp [S,hi])
  have h4 := hu c y r (by intro i hi; simp [S,hi])
  have h5 := hu d y s (by intro i hi; simp [S,hi])
  let ds := p.darts ++ q.darts ++ w.darts ++ r.darts ++ s.darts ++ t.darts
  have nodup : (ds.map Dart.edge).Nodup := by
    simp only [ds,List.map_append,← Walk.edges_eq_map_darts]
    refine List.nodup_append'.mpr ⟨hn,ht,?_⟩
    intro j hj hjt
    simp only [List.mem_append] at hj
    rcases hj with ((((hh|hh)|hh)|hh)|hh)
    · exact h1 hjt hh
    · exact h2 hjt hh
    · exact h3 hjt hh
    · exact h4 hjt hh
    exact h5 hjt hh
  have H : walkCost p + walkCost q + walkCost w + walkCost r + walkCost s + walkCost t ≤
      treeLength Q T := by
    simpa only [ds,List.map_append,List.sum_append,walkCost] using
      sum_darts_le_treeLength Q T ds nodup
  simp only [S,List.mem_toFinset,List.mem_append] at hz
  rcases hz with ((((h|h)|h)|h)|h)
  · refine ⟨a.val,e.val,c.val,d.val,b.val,z.val,y.val,x.val,?_,?_⟩
    · rw [hp];ext i;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    unfold route
    rw [dist_comm y.val x.val]
    linarith only [H,via_one p h,endpoint q,endpoint r,endpoint s,endpoint t,endpoint w]
  · refine ⟨b.val,e.val,c.val,d.val,a.val,z.val,y.val,x.val,?_,?_⟩
    · rw [hp];ext i;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    unfold route
    rw [dist_comm y.val x.val]
    linarith only [H,endpoint p,via_one q h,endpoint r,endpoint s,endpoint t,endpoint w]
  · refine ⟨a.val,b.val,c.val,d.val,e.val,x.val,y.val,z.val,hp,?_⟩
    unfold route
    rw [dist_comm y.val z.val]
    linarith only [H,endpoint p,endpoint q,endpoint r,endpoint s,endpoint t,via_one w h]
  · refine ⟨a.val,b.val,c.val,e.val,d.val,x.val,z.val,y.val,?_,?_⟩
    · rw [hp];ext i;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    unfold route
    linarith only [H,endpoint p,endpoint q,via_one r h,endpoint s,endpoint t,endpoint w]
  · refine ⟨a.val,b.val,d.val,e.val,c.val,x.val,z.val,y.val,?_,?_⟩
    · rw [hp];ext i;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    unfold route
    linarith only [H,endpoint p,endpoint q,endpoint r,via_one s h,endpoint t,endpoint w]

lemma extract (ht : T.Connected) (hs : P ⊆ Q) (hP : P.card=5) :
    ExistsNet P (treeLength Q T) := by
  obtain ⟨i,F,_,hi,hf⟩ := Finset.card_eq_succ.mp hP
  obtain ⟨j,k,l,m,_,_,_,_,_,_,he⟩ := Finset.card_eq_four.mp hf
  have hp : P = {i,j,k,l,m} := by rw [← hi,he]
  let A : Q := ⟨i,hs (by rw [hp];simp)⟩
  let B : Q := ⟨j,hs (by rw [hp];simp)⟩
  let C : Q := ⟨k,hs (by rw [hp];simp)⟩
  let D : Q := ⟨l,hs (by rw [hp];simp)⟩
  let W : Q := ⟨m,hs (by rw [hp];simp)⟩
  rcases all_arms ht A B C D with h|h|h
  · apply h.expand ht W
    change P = {i,l,j,k,m}
    rw [hp];ext z;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  · apply h.expand ht W
    change P = {j,l,i,k,m}
    rw [hp];ext z;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  · apply h.expand ht W
    change P = {k,l,i,j,m}
    rw [hp];ext z;simp only [Finset.mem_insert,Finset.mem_singleton];tauto

end Pentagon
end

noncomputable section
namespace Pentagon
open Quadrilateral
open scoped Classical

lemma centered (a b c : E) : Built {a,b,c} (dist a b + dist a c) := by
  have h := (Built.edge a b).attach (a:=a) (by simp) c
  rw [show ({a,b,c} : Finset E) = {c,a,b} by ext u; simp only [Finset.mem_insert,Finset.mem_singleton];tauto]
  exact h

lemma triple {a b c x : E} (m : Median a b c x) :
    ∃ D, Built {a,b,c} D ∧ Real.sqrt 3 * D ≤ 2*(dist a x + dist b x + dist c x) := by
  rcases m.two with h|h|h
  · exact ⟨_,centered a b c,h⟩
  · rw [Finset.insert_comm a b]
    refine ⟨_,centered b a c,?_⟩
    unfold Via at h
    linarith only [h]
  · rw [show ({a,b,c} : Finset E) = {c,a,b} by ext u; simp only [Finset.mem_insert,Finset.mem_singleton];tauto]
    refine ⟨_,centered c a b,?_⟩
    unfold Via at h
    linarith only [h]

namespace Opt
variable {P : Finset E} {L : ℝ} {a b c d e x y z : E}

section
variable (s : Opt P L a b c d e x y z)
include s

lemma left : Median a b z x := by
  intro w
  have h := s.best a b c d e s.pts w y z
  rw [← s.val] at h
  unfold route at h
  rw [dist_comm z x,dist_comm z w]
  linarith only [h]

lemma middle : Median x y e z := by
  intro w
  have h := s.best a b c d e s.pts x y w
  rw [← s.val] at h
  unfold route at h
  linarith only [h]

lemma exchange : Opt P L b a c d e x y z := by
  refine ⟨?_,?_,s.best,s.bad⟩
  · rw [s.pts,Finset.insert_comm a b]
  rw [← s.val]
  unfold route
  ring

lemma reverse : Opt P L c d a b e y x z := by
  refine ⟨?_,?_,s.best,s.bad⟩
  · rw [s.pts]; ext u; simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  rw [← s.val]
  unfold route
  ring

lemma tail : Opt P L a b d c e x y z := s.reverse.exchange.reverse

lemma first_free : a ≠ x := by
  intro ha
  subst x
  have hh : Network c d a e (length c d a e y z) := ⟨y,z,le_rfl⟩
  obtain ⟨D,hD,hd⟩ := build_four rfl hh
  have H := hD.attach (a:=a) (by simp) b
  have hp : insert b ({c,d,a,e} : Finset E) = P := by
    rw [s.pts];ext u;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  rw [hp] at H
  have hlen := s.val
  unfold route at hlen
  rw [dist_self,dist_comm b a] at hlen
  unfold length at hd
  linarith only [s.bad _ H,hd,hlen,ratio (dist a b) dist_nonneg]

lemma last_free : e ≠ z := by
  intro he
  subst z
  obtain ⟨D,hD,hd⟩ := triple s.left
  obtain ⟨F,hF,hf⟩ := triple s.reverse.left
  have H := hD.glue (a:=e) hF (by simp) (by simp)
  have hp : ({a,b,e} : Finset E) ∪ {c,d,e} = P := by
    rw [s.pts];ext u;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
  rw [hp] at H
  have hlen := s.val
  unfold route at hlen
  rw [dist_self,dist_comm x e,dist_comm y e] at hlen
  linarith only [s.bad _ H,hd,hf,hlen]

end

/-- Four of the five directions would be pairwise separated by at least
120 degrees if all three junctions were equal. -/
lemma star (s : Opt P L a b c d e x x x) : False := by
  have u : Opt P L a c b d e x x x := by
    refine ⟨?_,?_,s.best,s.bad⟩
    · rw [s.pts];ext i;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    rw [← s.val];unfold route;ring
  have v : Opt P L a d b c e x x x := by
    refine ⟨?_,?_,s.best,s.bad⟩
    · rw [s.pts];ext i;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    rw [← s.val];unfold route;ring
  have ha := s.first_free
  have hb := s.exchange.first_free
  have hc := s.reverse.first_free
  have hd := s.reverse.exchange.first_free
  exact packing (ray_norm ha) (ray_norm hb) (ray_norm hc) (ray_norm hd)
    (s.left.collision ha hb) (u.left.collision ha hc) (v.left.collision ha hd)
    (v.reverse.left.collision hb hc) (u.reverse.left.collision hb hd)
    (s.reverse.left.collision hc hd)

section
variable (s : Opt P L a b c d e x y z)
include s

lemma separate : x ≠ z := by
  intro he
  subst z
  by_cases hy : y = x
  · subst y;exact s.star
  have u : Opt P L a e c d b x y x := by
    refine ⟨?_,?_,s.best,s.bad⟩
    · rw [s.pts];ext i;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    rw [← s.val];unfold route;ring
  have v : Opt P L b e c d a x y x := by
    refine ⟨?_,?_,s.best,s.bad⟩
    · rw [s.pts];ext i;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    rw [← s.val];unfold route;ring
  have ha := s.first_free
  have hb := s.exchange.first_free
  have hc := s.last_free
  exact packing (ray_norm ha) (ray_norm hb) (ray_norm hc) (ray_norm hy)
    (s.left.collision ha hb) (u.left.collision ha hc)
    (v.middle.roll.roll.swap.collision ha hy) (v.left.collision hb hc)
    (u.middle.roll.roll.swap.collision hb hy) (s.middle.roll.roll.swap.collision hc hy)

lemma road : ray z x + ray z y = -ray z e :=
  eq_neg_of_add_eq_zero_left
    (s.middle.balanced s.separate s.reverse.separate s.last_free)

lemma frame : Cones.Frame (ray z x) (ray z y) :=
  ⟨ray_norm s.separate,ray_norm s.reverse.separate,
    by rw [s.road,norm_neg,ray_norm s.last_free]⟩

lemma ends :
    (ray x a = -ray z y ∧ ray x b = -ray z e) ∨
    (ray x a = -ray z e ∧ ray x b = -ray z y) := by
  have h : -ray z y + -ray z e = ray z x := by
    rw [← s.road]
    abel
  have hx : ray x a + ray x b = ray z x := by
    rw [eq_neg_of_add_eq_zero_left
      (s.left.balanced s.first_free s.exchange.first_free s.separate.symm),opposite]
  exact axis (by rw [norm_neg,ray_norm s.reverse.separate])
    (by rw [norm_neg,ray_norm s.last_free]) (ray_norm s.first_free)
    (ray_norm s.exchange.first_free) (h.trans hx.symm) (by rw [h,ray_norm s.separate])

end
end Opt
end Pentagon
end

noncomputable section
namespace Pentagon.Fan
open Quadrilateral
open scoped Classical

abbrev Seven (α : Type) := α × α × α × α × α × α × α
abbrev Nine (α : Type) := α × α × α × α × α × α × α × α × α
abbrev V := Seven ℝ
abbrev N := Seven ℕ
abbrev W := Nine ℝ
abbrev M := Nine ℕ

/- The nine distances in their fixed order are AB, AC, AE, BC, BD, BE, CD, CE, DE.
We do not need AD. The letters after a tree shape specify a traversal.
For the fork, the first vertex meets the next three and the fourth meets the fifth. -/
inductive Shape
  | fork_abecd
  | fork_cdeab
  | fork_bcdae
  | path_eabcd
  | path_cdbae
  | path_baecd
  | path_cdeab
  | fork_ecdab
  | star_bacde
  | fork_badce
  | fork_baecd
  | fork_cdeba
  | fork_baedc
  | fork_badec
  | path_abdce
  | fork_dceba
  | path_abdec
  | path_abecd
  | path_abedc
  | fork_ecdba
  | path_aebdc
  | fork_eacbd
  | fork_eabcd

def price {α : Type} [Add α] (i : Shape) (w : Nine α) : α :=
  let (ab,ac,ae,bc,bd,be,cd,ce,de) := w
  match i with
  | .fork_abecd => ab+ae+ac+cd
  | .fork_cdeab => cd+ce+ac+ab
  | .fork_bcdae => bc+bd+ab+ae
  | .path_eabcd => ae+ab+bc+cd
  | .path_cdbae => cd+bd+ab+ae
  | .path_baecd => ab+ae+ce+cd
  | .path_cdeab => cd+de+ae+ab
  | .fork_ecdab => ce+de+ae+ab
  | .star_bacde => ab+bc+bd+be
  | .fork_badce => ab+bd+bc+ce
  | .fork_baecd => ab+be+bc+cd
  | .fork_cdeba => cd+ce+bc+ab
  | .fork_baedc => ab+be+bd+cd
  | .fork_badec => ab+bd+be+ce
  | .path_abdce => ab+bd+cd+ce
  | .fork_dceba => cd+de+bd+ab
  | .path_abdec => ab+bd+de+ce
  | .path_abecd => ab+be+ce+cd
  | .path_abedc => ab+be+de+cd
  | .fork_ecdba => ce+de+be+ab
  | .path_aebdc => ae+be+bd+cd
  | .fork_eacbd => ae+ce+be+bd
  | .fork_eabcd => ae+be+ce+cd

def actual (a b c d e : E) : W :=
  (Real.sqrt 3 * dist a b,Real.sqrt 3 * dist a c,Real.sqrt 3 * dist a e,
    Real.sqrt 3 * dist b c,Real.sqrt 3 * dist b d,Real.sqrt 3 * dist b e,
    Real.sqrt 3 * dist c d,Real.sqrt 3 * dist c e,Real.sqrt 3 * dist d e)

variable {P : Finset E} {L : ℝ} {a b c d e : E}

lemma path (bad : Forbidden P L) (hp : P = {a,b,c,d,e}) :
    2*L < Real.sqrt 3*(dist a b + dist b c + dist c d + dist d e) := by
  have h := (Built.path a b c d).attach (a:=d) (by simp) e
  have eq : insert e ({a,b,c,d} : Finset E) = P := by
    rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  rw [eq] at h
  exact bad _ h

lemma star (bad : Forbidden P L) (hp : P = {a,b,c,d,e}) :
    2*L < Real.sqrt 3*(dist a b + dist a c + dist a d + dist a e) := by
  have h := (Built.star a b c d).attach (a:=a) (by simp) e
  have eq : insert e ({a,b,c,d} : Finset E) = P := by
    rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  rw [eq] at h
  exact bad _ h

lemma fork (bad : Forbidden P L) (hp : P = {a,b,c,d,e}) :
    2*L < Real.sqrt 3*(dist a b + dist a c + dist a d + dist d e) := by
  have h := (Built.star a b c d).attach (a:=d) (by simp) e
  have eq : insert e ({a,b,c,d} : Finset E) = P := by
    rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  rw [eq] at h
  exact bad _ h

set_option maxHeartbeats 1800000 in
lemma all_shapes (bad : Forbidden P L) (hp : P = {a,b,c,d,e}) (i : Shape) :
    2*L < price i (actual a b c d e) := by
  cases i <;> simp only [price,actual]
  · have h := fork (a:=a) (b:=b) (c:=e) (d:=c) (e:=d) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add] using h
  · have h := fork (a:=c) (b:=d) (c:=e) (d:=a) (e:=b) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm c a] using h
  · have h := fork (a:=b) (b:=c) (c:=d) (d:=a) (e:=e) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm b a] using h
  · have h := path (a:=e) (b:=a) (c:=b) (d:=c) (e:=d) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm e a] using h
  · have h := path (a:=c) (b:=d) (c:=b) (d:=a) (e:=e) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm d b, dist_comm b a] using h
  · have h := path (a:=b) (b:=a) (c:=e) (d:=c) (e:=d) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm b a, dist_comm e c] using h
  · have h := path (a:=c) (b:=d) (c:=e) (d:=a) (e:=b) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm e a] using h
  · have h := fork (a:=e) (b:=c) (c:=d) (d:=a) (e:=b) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm e c, dist_comm e d, dist_comm e a] using h
  · have h := star (a:=b) (b:=a) (c:=c) (d:=d) (e:=e) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm b a] using h
  · have h := fork (a:=b) (b:=a) (c:=d) (d:=c) (e:=e) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm b a] using h
  · have h := fork (a:=b) (b:=a) (c:=e) (d:=c) (e:=d) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm b a] using h
  · have h := fork (a:=c) (b:=d) (c:=e) (d:=b) (e:=a) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm c b, dist_comm b a] using h
  · have h := fork (a:=b) (b:=a) (c:=e) (d:=d) (e:=c) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm b a, dist_comm d c] using h
  · have h := fork (a:=b) (b:=a) (c:=d) (d:=e) (e:=c) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm b a, dist_comm e c] using h
  · have h := path (a:=a) (b:=b) (c:=d) (d:=c) (e:=e) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm d c] using h
  · have h := fork (a:=d) (b:=c) (c:=e) (d:=b) (e:=a) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm d c, dist_comm d b, dist_comm b a] using h
  · have h := path (a:=a) (b:=b) (c:=d) (d:=e) (e:=c) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm e c] using h
  · have h := path (a:=a) (b:=b) (c:=e) (d:=c) (e:=d) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm e c] using h
  · have h := path (a:=a) (b:=b) (c:=e) (d:=d) (e:=c) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm e d, dist_comm d c] using h
  · have h := fork (a:=e) (b:=c) (c:=d) (d:=b) (e:=a) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm e c, dist_comm e d, dist_comm e b, dist_comm b a] using h
  · have h := path (a:=a) (b:=e) (c:=b) (d:=d) (e:=c) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm e b, dist_comm d c] using h
  · have h := fork (a:=e) (b:=a) (c:=c) (d:=b) (e:=d) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm e a, dist_comm e c, dist_comm e b] using h
  · have h := fork (a:=e) (b:=a) (c:=b) (d:=c) (e:=d) bad (by
      rw [hp];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto)
    simpa only [mul_add, dist_comm e a, dist_comm e b, dist_comm e c] using h

end Pentagon.Fan
end

noncomputable section
namespace Pentagon.Fan

def asR (s : N) : V :=
  let (p,q,r,t,e,h,k) := s
  (p,q,r,t,e,h,k)

def upper (z : M) : W :=
  let (a,b,c,d,e,f,g,h,i) := z
  (a,b,c,d,e,f,g,h,i)

def total {α : Type} [Add α] (s : Seven α) : α :=
  let (p,q,r,t,e,h,k) := s
  p+q+r+t+e+h+k

lemma asR_add (s t : N) : asR (s+t) = asR s + asR t := by
  rcases s with ⟨a,b,c,d,e,f,g⟩
  rcases t with ⟨i,j,k,l,m,n,o⟩
  simp [asR]

lemma total_cast (s : N) : total (asR s) = ((total s : ℕ) : ℝ) := by
  rcases s with ⟨a,b,c,d,e,f,g⟩
  simp [total,asR]

lemma total_add (s t : V) : total (s+t) = total s + total t := by
  rcases s with ⟨a,b,c,d,e,f,g⟩
  rcases t with ⟨i,j,k,l,m,n,o⟩
  simp [total]
  ring

lemma total_mul (x : ℝ) (s : V) : total (x • s) = x * total s := by
  rcases s with ⟨a,b,c,d,e,f,g⟩
  simp [total,Prod.smul_mk,mul_add]

set_option maxHeartbeats 650000 in
lemma price_add (i : Shape) (w z : W) : price i (w+z) = price i w + price i z := by
  rcases w with ⟨a,b,c,d,e,f,g,h,k⟩
  rcases z with ⟨l,m,n,p,q,r,s,t,u⟩
  cases i <;> simp [price] <;> ring

lemma price_mul (i : Shape) (x : ℝ) (w : W) : price i (x • w) = x * price i w := by
  rcases w with ⟨a,b,c,d,e,f,g,h,k⟩
  cases i <;> simp [price,Prod.smul_mk,mul_add]

lemma price_mono (i : Shape) {w z : W} (h : w ≤ z) : price i w ≤ price i z := by
  rcases w with ⟨a,b,c,d,e,f,g,k,o⟩
  rcases z with ⟨l,m,n,p,q,r,s,t,u⟩
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hk,ho⟩ :
      a ≤ l ∧ b ≤ m ∧ c ≤ n ∧ d ≤ p ∧ e ≤ q ∧ f ≤ r ∧ g ≤ s ∧ k ≤ t ∧ o ≤ u := h
  cases i <;> simp only [price] <;> gcongr

lemma price_cast (i : Shape) (z : M) : price i (upper z) = ((price i z : ℕ) : ℝ) := by
  rcases z with ⟨a,b,c,d,e,f,g,h,k⟩
  cases i <;> simp [price,upper]

/-- The natural number following each tree records the number of extra copies. -/
abbrev Mix := List (Shape × ℕ)

def mass : Mix → ℕ
  | [] => 0
  | (_,n)::l => (n+1) + mass l

def bill {α : Type} [Semiring α] (w : Nine α) : Mix → α
  | [] => 0
  | (i,n)::l => (↑(n+1 : ℕ) : α) * price i w + bill w l

lemma bill_add (w z : W) (l : Mix) : bill (w+z) l = bill w l + bill z l := by
  induction l with
  | nil => simp [bill]
  | cons a l ih =>
    obtain ⟨i,n⟩ := a
    simp only [bill,price_add,ih]
    ring

lemma bill_mul (x : ℝ) (w : W) (l : Mix) : bill (x • w) l = x * bill w l := by
  induction l with
  | nil => simp [bill]
  | cons a l ih =>
    obtain ⟨i,n⟩ := a
    simp only [bill,price_mul,ih]
    ring

lemma bill_mono {w z : W} (h : w ≤ z) (l : Mix) : bill w l ≤ bill z l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    obtain ⟨i,n⟩ := a
    exact add_le_add (mul_le_mul_of_nonneg_left (price_mono i h) (Nat.cast_nonneg _)) ih

lemma bill_cast (z : M) (l : Mix) : bill (upper z) l = ((bill z l : ℕ) : ℝ) := by
  induction l with
  | nil => simp [bill]
  | cons a l ih =>
    obtain ⟨i,n⟩ := a
    simp [bill,price_cast,ih]

lemma bill_gt {L : ℝ} {w : W} (h : ∀ i, 2*L < price i w) (l : Mix) :
    l = [] ∨ 2 * mass l * L < bill w l := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    obtain ⟨i,n⟩ := a
    right
    have ht := mul_lt_mul_of_pos_left (h i) (by positivity : 0 < ((n+1 : ℕ) : ℝ))
    rcases ih with rfl|ih
    · simp only [bill,mass,Nat.cast_add,add_zero] at ht ⊢
      linarith only [ht]
    · simp only [bill,mass,Nat.cast_add] at ht ⊢
      linarith only [ht,ih]

end Pentagon.Fan
end

noncomputable section
namespace Pentagon.Fan
open Quadrilateral

/-- With directions u and v making an angle of 120 degrees, the five
terminals relative to the central junction have coordinates
(h, −p), (h+q, q), (−r, k), (t, k+t), (−e, −e).
Here are the nine displacements, each oriented for convenience. -/
def vecs {α : Type} [Add α] [Neg α] [Sub α] (w : Seven α) : Nine (α × α) :=
  let (p,q,r,t,e,h,k) := w
  ((q,p+q),(h+r,-(p+k)),(h+e,e-p),
   (h+q+r,q-k),(h+q-t,q-t-k),(h+q+e,q+e),
   (r+t,t),(e-r,k+e),(t+e,k+t+e))

def apply9 {α β : Type} (f : α → β) (z : Nine α) : Nine β :=
  (f z.1,
    f z.2.1,
    f z.2.2.1,
    f z.2.2.2.1,
    f z.2.2.2.2.1,
    f z.2.2.2.2.2.1,
    f z.2.2.2.2.2.2.1,
    f z.2.2.2.2.2.2.2.1,
    f z.2.2.2.2.2.2.2.2)

def mag (u v : E) (a : ℝ × ℝ) := Cones.segment u v a.1 a.2

def costs (u v : E) (z : V) : W := apply9 (mag u v) (vecs z)

lemma mag_add (u v : E) (a b : ℝ × ℝ) : mag u v (a+b) ≤ mag u v a + mag u v b :=
  Cones.segment_add u v a.1 a.2 b.1 b.2

lemma mag_mul (u v : E) (a : ℝ × ℝ) {x : ℝ} (hx : 0 ≤ x) :
    mag u v (x • a) = x * mag u v a := Cones.segment_mul u v a.1 a.2 x hx

lemma vecs_add (s t : V) : vecs (s+t) = vecs s + vecs t := by
  rcases s with ⟨a,b,c,d,e,f,g⟩
  rcases t with ⟨i,j,k,l,m,n,o⟩
  ext <;> simp [vecs] <;> ring

lemma vecs_mul (s : V) (x : ℝ) : vecs (x • s) = x • vecs s := by
  rcases s with ⟨a,b,c,d,e,f,g⟩
  simp [vecs,Prod.smul_mk,mul_add,mul_sub]

lemma costs_add (u v : E) (s t : V) :
    costs u v (s+t) ≤ costs u v s + costs u v t := by
  unfold costs
  rw [vecs_add]
  exact ⟨mag_add _ _ _ _,
    mag_add _ _ _ _,
    mag_add _ _ _ _,
    mag_add _ _ _ _,
    mag_add _ _ _ _,
    mag_add _ _ _ _,
    mag_add _ _ _ _,
    mag_add _ _ _ _,
    mag_add _ _ _ _⟩

lemma costs_mul (u v : E) (s : V) {x : ℝ} (hx : 0 ≤ x) :
    costs u v (x • s) = x • costs u v s := by
  unfold costs
  rw [vecs_mul]
  generalize vecs s = w
  rcases w with ⟨a,b,c,d,e,f,g,h,i⟩
  simp only [apply9,Prod.smul_mk,smul_eq_mul,mag_mul _ _ _ hx]

def Fit (u v : E) (l : Mix) (z : V) : Prop :=
  bill (costs u v z) l ≤ 2 * (mass l : ℝ) * total z

def Fits (u v : E) (z : V) : Prop := ∃ l : Mix, l ≠ [] ∧ Fit u v l z

variable {u v : E} {l : Mix} {s t : V}

lemma Fit.add (h : Fit u v l s) (g : Fit u v l t) : Fit u v l (s+t) := by
  apply (bill_mono (costs_add u v s t) _).trans
  rw [bill_add,total_add,mul_add]
  exact add_le_add h g

lemma Fit.scale (h : Fit u v l s) {k : ℝ} (hk : 0 ≤ k) : Fit u v l (k • s) := by
  unfold Fit
  rw [costs_mul _ _ _ hk,bill_mul,total_mul,mul_left_comm (2 * (mass l : ℝ))]
  exact mul_le_mul_of_nonneg_left h hk

end Pentagon.Fan
end

noncomputable section
namespace Pentagon.Fan
open Quadrilateral

def asI (s : N) : Seven ℤ :=
  let (p,q,r,t,e,h,k) := s
  (p,q,r,t,e,h,k)

/-- Upper bound for 384 times a scaled distance, tested by squaring. -/
def ok (x : ℤ × ℤ) (c : ℕ) : Prop :=
  3 * 384^2 * (x.1^2 - x.1*x.2 + x.2^2) ≤ (c:ℤ)^2

def Check (m : N) (n : M) : Prop :=
  let a := vecs (asI m)
  ok a.1 n.1 ∧
  ok a.2.1 n.2.1 ∧
  ok a.2.2.1 n.2.2.1 ∧
  ok a.2.2.2.1 n.2.2.2.1 ∧
  ok a.2.2.2.2.1 n.2.2.2.2.1 ∧
  ok a.2.2.2.2.2.1 n.2.2.2.2.2.1 ∧
  ok a.2.2.2.2.2.2.1 n.2.2.2.2.2.2.1 ∧
  ok a.2.2.2.2.2.2.2.1 n.2.2.2.2.2.2.2.1 ∧
  ok a.2.2.2.2.2.2.2.2 n.2.2.2.2.2.2.2.2

instance (m : N) (n : M) : Decidable (Check m n) := by
  unfold Check
  dsimp only
  unfold ok
  infer_instance

def Bound (u v : E) (m : N) (n : M) : Prop :=
  (384:ℝ) • costs u v (asR m) ≤ upper n

variable {u v : E} {m : N} {n : M} {l : Mix}

lemma mag_upper (f : Cones.Frame u v) {a : ℤ × ℤ} {c : ℕ} (h : ok a c) :
    384 * mag u v ((a.1:ℝ),(a.2:ℝ)) ≤ (c:ℝ) := by
  unfold ok at h
  have h' : 3 * 384^2 * ((a.1:ℝ)^2 - (a.1:ℝ)*a.2 + (a.2:ℝ)^2) ≤ (c:ℝ)^2 := by
    exact_mod_cast h
  apply le_of_sq_le_sq _ (by positivity)
  unfold mag Cones.segment
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),norm_form f.hu f.hv f.hs]
  linarith only [h']

lemma bound (f : Cones.Frame u v) (h : Check m n) : Bound u v m n := by
  rcases m with ⟨p,q,r,t,s,h₀,k⟩
  rcases n with ⟨a,b,c,d,e,g,i,j,o⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [asI,vecs,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_natCast] using! mag_upper f h1
  · simpa only [asI,vecs,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_natCast] using! mag_upper f h2
  · simpa only [asI,vecs,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_natCast] using! mag_upper f h3
  · simpa only [asI,vecs,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_natCast] using! mag_upper f h4
  · simpa only [asI,vecs,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_natCast] using! mag_upper f h5
  · simpa only [asI,vecs,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_natCast] using! mag_upper f h6
  · simpa only [asI,vecs,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_natCast] using! mag_upper f h7
  · simpa only [asI,vecs,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_natCast] using! mag_upper f h8
  · simpa only [asI,vecs,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_natCast] using! mag_upper f h9

lemma Bound.fit (b : Bound u v m n) (h : bill n l ≤ 768 * mass l * total m) :
    Fit u v l (asR m) := by
  have hh := bill_mono b l
  rw [bill_mul,bill_cast] at hh
  have ht : ((bill n l:ℕ):ℝ) ≤ 768 * (mass l:ℝ) * ((total m:ℕ):ℝ) := by exact_mod_cast h
  unfold Fit
  rw [total_cast]
  linarith only [hh,ht]

end Pentagon.Fan
end

noncomputable section
namespace Pentagon.Fan
open Quadrilateral

def Cone (u v : E) (a b c d e f g : N) : Prop :=
  ∀ p q r t z h k : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ t → 0 ≤ z → 0 ≤ h → 0 ≤ k →
    Fits u v (p • asR a + q • asR b + r • asR c + t • asR d +
      z • asR e + h • asR f + k • asR g)

variable {u v : E} {a b c d e f g : N}

/-- A common distribution on trees works on the whole cone if it
works at all seven generators, by subadditivity of the norm. -/
lemma seed (l : Mix) (hl : l ≠ [])
    (ha : Fit u v l (asR a)) (hb : Fit u v l (asR b))
    (hc : Fit u v l (asR c)) (hd : Fit u v l (asR d))
    (he : Fit u v l (asR e)) (hf : Fit u v l (asR f))
    (hg : Fit u v l (asR g)) : Cone u v a b c d e f g := by
  intro _ _ _ _ _ _ _ hp hq hr ht hz hh hk
  exact ⟨l,hl,((((((ha.scale hp).add (hb.scale hq)).add (hc.scale hr)).add
    (hd.scale ht)).add (he.scale hz)).add (hf.scale hh)).add (hg.scale hk)⟩

/- Split a cone into two along the sum of two generators.
The comparison of the coefficients selects the half containing the point. -/
lemma split01 (left : Cone u v (a+b) b c d e f g)
    (right : Cone u v a (a+b) c d e f g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total p q with he|he
  · convert left p (q-p) r t z h k
      hp (sub_nonneg.mpr he) hr ht hz hh hk using 1
    rw [asR_add]
    module
  · convert right (p-q) q r t z h k
      (sub_nonneg.mpr he) hq hr ht hz hh hk using 1
    rw [asR_add]
    module

lemma split02 (left : Cone u v (a+c) b c d e f g)
    (right : Cone u v a b (a+c) d e f g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total p r with he|he
  · convert left p q (r-p) t z h k
      hp hq (sub_nonneg.mpr he) ht hz hh hk using 1
    rw [asR_add]
    module
  · convert right (p-r) q r t z h k
      (sub_nonneg.mpr he) hq hr ht hz hh hk using 1
    rw [asR_add]
    module

lemma split03 (left : Cone u v (a+d) b c d e f g)
    (right : Cone u v a b c (a+d) e f g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total p t with he|he
  · convert left p q r (t-p) z h k
      hp hq hr (sub_nonneg.mpr he) hz hh hk using 1
    rw [asR_add]
    module
  · convert right (p-t) q r t z h k
      (sub_nonneg.mpr he) hq hr ht hz hh hk using 1
    rw [asR_add]
    module

lemma split04 (left : Cone u v (a+e) b c d e f g)
    (right : Cone u v a b c d (a+e) f g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total p z with he|he
  · convert left p q r t (z-p) h k
      hp hq hr ht (sub_nonneg.mpr he) hh hk using 1
    rw [asR_add]
    module
  · convert right (p-z) q r t z h k
      (sub_nonneg.mpr he) hq hr ht hz hh hk using 1
    rw [asR_add]
    module

lemma split05 (left : Cone u v (a+f) b c d e f g)
    (right : Cone u v a b c d e (a+f) g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total p h with he|he
  · convert left p q r t z (h-p) k
      hp hq hr ht hz (sub_nonneg.mpr he) hk using 1
    rw [asR_add]
    module
  · convert right (p-h) q r t z h k
      (sub_nonneg.mpr he) hq hr ht hz hh hk using 1
    rw [asR_add]
    module

lemma split06 (left : Cone u v (a+g) b c d e f g)
    (right : Cone u v a b c d e f (a+g)) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total p k with he|he
  · convert left p q r t z h (k-p)
      hp hq hr ht hz hh (sub_nonneg.mpr he) using 1
    rw [asR_add]
    module
  · convert right (p-k) q r t z h k
      (sub_nonneg.mpr he) hq hr ht hz hh hk using 1
    rw [asR_add]
    module

lemma split12 (left : Cone u v a (b+c) c d e f g)
    (right : Cone u v a b (b+c) d e f g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total q r with he|he
  · convert left p q (r-q) t z h k
      hp hq (sub_nonneg.mpr he) ht hz hh hk using 1
    rw [asR_add]
    module
  · convert right p (q-r) r t z h k
      hp (sub_nonneg.mpr he) hr ht hz hh hk using 1
    rw [asR_add]
    module

lemma split13 (left : Cone u v a (b+d) c d e f g)
    (right : Cone u v a b c (b+d) e f g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total q t with he|he
  · convert left p q r (t-q) z h k
      hp hq hr (sub_nonneg.mpr he) hz hh hk using 1
    rw [asR_add]
    module
  · convert right p (q-t) r t z h k
      hp (sub_nonneg.mpr he) hr ht hz hh hk using 1
    rw [asR_add]
    module

lemma split14 (left : Cone u v a (b+e) c d e f g)
    (right : Cone u v a b c d (b+e) f g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total q z with he|he
  · convert left p q r t (z-q) h k
      hp hq hr ht (sub_nonneg.mpr he) hh hk using 1
    rw [asR_add]
    module
  · convert right p (q-z) r t z h k
      hp (sub_nonneg.mpr he) hr ht hz hh hk using 1
    rw [asR_add]
    module

lemma split15 (left : Cone u v a (b+f) c d e f g)
    (right : Cone u v a b c d e (b+f) g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total q h with he|he
  · convert left p q r t z (h-q) k
      hp hq hr ht hz (sub_nonneg.mpr he) hk using 1
    rw [asR_add]
    module
  · convert right p (q-h) r t z h k
      hp (sub_nonneg.mpr he) hr ht hz hh hk using 1
    rw [asR_add]
    module

lemma split16 (left : Cone u v a (b+g) c d e f g)
    (right : Cone u v a b c d e f (b+g)) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total q k with he|he
  · convert left p q r t z h (k-q)
      hp hq hr ht hz hh (sub_nonneg.mpr he) using 1
    rw [asR_add]
    module
  · convert right p (q-k) r t z h k
      hp (sub_nonneg.mpr he) hr ht hz hh hk using 1
    rw [asR_add]
    module

lemma split23 (left : Cone u v a b (c+d) d e f g)
    (right : Cone u v a b c (c+d) e f g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total r t with he|he
  · convert left p q r (t-r) z h k
      hp hq hr (sub_nonneg.mpr he) hz hh hk using 1
    rw [asR_add]
    module
  · convert right p q (r-t) t z h k
      hp hq (sub_nonneg.mpr he) ht hz hh hk using 1
    rw [asR_add]
    module

lemma split24 (left : Cone u v a b (c+e) d e f g)
    (right : Cone u v a b c d (c+e) f g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total r z with he|he
  · convert left p q r t (z-r) h k
      hp hq hr ht (sub_nonneg.mpr he) hh hk using 1
    rw [asR_add]
    module
  · convert right p q (r-z) t z h k
      hp hq (sub_nonneg.mpr he) ht hz hh hk using 1
    rw [asR_add]
    module

lemma split25 (left : Cone u v a b (c+f) d e f g)
    (right : Cone u v a b c d e (c+f) g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total r h with he|he
  · convert left p q r t z (h-r) k
      hp hq hr ht hz (sub_nonneg.mpr he) hk using 1
    rw [asR_add]
    module
  · convert right p q (r-h) t z h k
      hp hq (sub_nonneg.mpr he) ht hz hh hk using 1
    rw [asR_add]
    module

lemma split26 (left : Cone u v a b (c+g) d e f g)
    (right : Cone u v a b c d e f (c+g)) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total r k with he|he
  · convert left p q r t z h (k-r)
      hp hq hr ht hz hh (sub_nonneg.mpr he) using 1
    rw [asR_add]
    module
  · convert right p q (r-k) t z h k
      hp hq (sub_nonneg.mpr he) ht hz hh hk using 1
    rw [asR_add]
    module

lemma split34 (left : Cone u v a b c (d+e) e f g)
    (right : Cone u v a b c d (d+e) f g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total t z with he|he
  · convert left p q r t (z-t) h k
      hp hq hr ht (sub_nonneg.mpr he) hh hk using 1
    rw [asR_add]
    module
  · convert right p q r (t-z) z h k
      hp hq hr (sub_nonneg.mpr he) hz hh hk using 1
    rw [asR_add]
    module

lemma split35 (left : Cone u v a b c (d+f) e f g)
    (right : Cone u v a b c d e (d+f) g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total t h with he|he
  · convert left p q r t z (h-t) k
      hp hq hr ht hz (sub_nonneg.mpr he) hk using 1
    rw [asR_add]
    module
  · convert right p q r (t-h) z h k
      hp hq hr (sub_nonneg.mpr he) hz hh hk using 1
    rw [asR_add]
    module

lemma split36 (left : Cone u v a b c (d+g) e f g)
    (right : Cone u v a b c d e f (d+g)) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total t k with he|he
  · convert left p q r t z h (k-t)
      hp hq hr ht hz hh (sub_nonneg.mpr he) using 1
    rw [asR_add]
    module
  · convert right p q r (t-k) z h k
      hp hq hr (sub_nonneg.mpr he) hz hh hk using 1
    rw [asR_add]
    module

lemma split45 (left : Cone u v a b c d (e+f) f g)
    (right : Cone u v a b c d e (e+f) g) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total z h with he|he
  · convert left p q r t z (h-z) k
      hp hq hr ht hz (sub_nonneg.mpr he) hk using 1
    rw [asR_add]
    module
  · convert right p q r t (z-h) h k
      hp hq hr ht (sub_nonneg.mpr he) hh hk using 1
    rw [asR_add]
    module

lemma split46 (left : Cone u v a b c d (e+g) f g)
    (right : Cone u v a b c d e f (e+g)) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total z k with he|he
  · convert left p q r t z h (k-z)
      hp hq hr ht hz hh (sub_nonneg.mpr he) using 1
    rw [asR_add]
    module
  · convert right p q r t (z-k) h k
      hp hq hr ht (sub_nonneg.mpr he) hh hk using 1
    rw [asR_add]
    module

lemma split56 (left : Cone u v a b c d e (f+g) g)
    (right : Cone u v a b c d e f (f+g)) : Cone u v a b c d e f g := by
  intro p q r t z h k hp hq hr ht hz hh hk
  rcases le_total h k with he|he
  · convert left p q r t z h (k-h)
      hp hq hr ht hz hh (sub_nonneg.mpr he) using 1
    rw [asR_add]
    module
  · convert right p q r t z (h-k) k
      hp hq hr ht hz (sub_nonneg.mpr he) hk using 1
    rw [asR_add]
    module

end Pentagon.Fan
end

noncomputable section
namespace Pentagon.Fan
open Quadrilateral

variable {u v : E}

/- For each generating direction, the second tuple bounds 384 times
the nine scaled distances in the order AB, AC, AE, BC, BD, BE, CD, CE, DE. -/
lemma ray0000001 (f : Cones.Frame u v) :
    Bound u v (0,0,0,0,0,0,1) (0,666,0,666,666,0,0,666,666) := bound f (by decide)

lemma ray0000010 (f : Cones.Frame u v) :
    Bound u v (0,0,0,0,0,1,0) (0,666,666,666,666,666,0,0,0) := bound f (by decide)

lemma ray0000011 (f : Cones.Frame u v) :
    Bound u v (0,0,0,0,0,1,1) (0,1152,666,1152,1152,666,0,666,666) := bound f (by decide)

lemma ray0000100 (f : Cones.Frame u v) :
    Bound u v (0,0,0,0,1,0,0) (0,0,666,0,0,666,0,666,666) := bound f (by decide)

lemma ray0000101 (f : Cones.Frame u v) :
    Bound u v (0,0,0,0,1,0,1) (0,666,666,666,666,666,0,1152,1152) := bound f (by decide)

lemma ray0000111 (f : Cones.Frame u v) :
    Bound u v (0,0,0,0,1,1,1) (0,1152,1152,1152,1152,1152,0,1152,1152) := bound f (by decide)

lemma ray0001000 (f : Cones.Frame u v) :
    Bound u v (0,0,0,1,0,0,0) (0,0,0,0,666,0,666,0,666) := bound f (by decide)

lemma ray0001001 (f : Cones.Frame u v) :
    Bound u v (0,0,0,1,0,0,1) (0,666,0,666,1152,0,666,666,1152) := bound f (by decide)

lemma ray0001010 (f : Cones.Frame u v) :
    Bound u v (0,0,0,1,0,1,0) (0,666,666,666,666,666,666,0,666) := bound f (by decide)

lemma ray0010000 (f : Cones.Frame u v) :
    Bound u v (0,0,1,0,0,0,0) (0,666,0,666,0,0,666,666,0) := bound f (by decide)

lemma ray0010001 (f : Cones.Frame u v) :
    Bound u v (0,0,1,0,0,0,1) (0,1152,0,1152,666,0,666,1152,666) := bound f (by decide)

lemma ray0010100 (f : Cones.Frame u v) :
    Bound u v (0,0,1,0,1,0,0) (0,666,666,666,0,666,666,666,666) := bound f (by decide)

lemma ray0010110 (f : Cones.Frame u v) :
    Bound u v (0,0,1,0,1,1,0) (0,1331,1152,1331,666,1152,666,666,666) := bound f (by decide)

lemma ray0010111 (f : Cones.Frame u v) :
    Bound u v (0,0,1,0,1,1,1) (0,1760,1152,1760,1152,1152,666,1331,1152) := bound f (by decide)

lemma ray0011001 (f : Cones.Frame u v) :
    Bound u v (0,0,1,1,0,0,1) (0,1152,0,1152,1152,0,1152,1152,1152) := bound f (by decide)

lemma ray0011100 (f : Cones.Frame u v) :
    Bound u v (0,0,1,1,1,0,0) (0,666,666,666,666,666,1152,666,1331) := bound f (by decide)

lemma ray0011101 (f : Cones.Frame u v) :
    Bound u v (0,0,1,1,1,0,1) (0,1152,666,1152,1152,666,1152,1331,1760) := bound f (by decide)

lemma ray0011110 (f : Cones.Frame u v) :
    Bound u v (0,0,1,1,1,1,0) (0,1331,1152,1331,666,1152,1152,666,1331) := bound f (by decide)

lemma ray0011111 (f : Cones.Frame u v) :
    Bound u v (0,0,1,1,1,1,1) (0,1760,1152,1760,1331,1152,1152,1331,1760) := bound f (by decide)

lemma ray0011121 (f : Cones.Frame u v) :
    Bound u v (0,0,1,1,1,2,1) (0,2399,1760,2399,1760,1760,1152,1331,1760) := bound f (by decide)

lemma ray0011211 (f : Cones.Frame u v) :
    Bound u v (0,0,1,1,2,1,1) (0,1760,1760,1760,1331,1760,1152,1760,2399) := bound f (by decide)

lemma ray0012110 (f : Cones.Frame u v) :
    Bound u v (0,0,1,2,1,1,0) (0,1331,1152,1331,1152,1152,1760,666,1996) := bound f (by decide)

lemma ray0012111 (f : Cones.Frame u v) :
    Bound u v (0,0,1,2,1,1,1) (0,1760,1152,1760,1760,1152,1760,1331,2399) := bound f (by decide)

lemma ray0012210 (f : Cones.Frame u v) :
    Bound u v (0,0,1,2,2,1,0) (0,1331,1760,1331,1152,1760,1760,1152,2661) := bound f (by decide)

lemma ray0021111 (f : Cones.Frame u v) :
    Bound u v (0,0,2,1,1,1,1) (0,2399,1152,2399,1331,1152,1760,1760,1760) := bound f (by decide)

lemma ray0021121 (f : Cones.Frame u v) :
    Bound u v (0,0,2,1,1,2,1) (0,3048,1760,3048,1760,1760,1760,1760,1760) := bound f (by decide)

lemma ray0021221 (f : Cones.Frame u v) :
    Bound u v (0,0,2,1,2,2,1) (0,3048,2304,3048,1760,2304,1760,1996,2399) := bound f (by decide)

lemma ray0022211 (f : Cones.Frame u v) :
    Bound u v (0,0,2,2,2,1,1) (0,2399,1760,2399,1760,1760,2304,1996,3048) := bound f (by decide)

lemma ray0101000 (f : Cones.Frame u v) :
    Bound u v (0,1,0,1,0,0,0) (666,0,0,666,0,666,666,0,666) := bound f (by decide)

lemma ray0101001 (f : Cones.Frame u v) :
    Bound u v (0,1,0,1,0,0,1) (666,666,0,666,666,666,666,666,1152) := bound f (by decide)

lemma ray0101010 (f : Cones.Frame u v) :
    Bound u v (0,1,0,1,0,1,0) (666,666,666,1152,666,1152,666,0,666) := bound f (by decide)

lemma ray0111000 (f : Cones.Frame u v) :
    Bound u v (0,1,1,1,0,0,0) (666,666,0,1152,0,666,1152,666,666) := bound f (by decide)

lemma ray0111001 (f : Cones.Frame u v) :
    Bound u v (0,1,1,1,0,0,1) (666,1152,0,1331,666,666,1152,1152,1152) := bound f (by decide)

lemma ray0111111 (f : Cones.Frame u v) :
    Bound u v (0,1,1,1,1,1,1) (666,1760,1152,1996,1152,1760,1152,1331,1760) := bound f (by decide)

lemma ray0112101 (f : Cones.Frame u v) :
    Bound u v (0,1,1,2,1,0,1) (666,1152,666,1331,1152,1331,1760,1331,2399) := bound f (by decide)

lemma ray0121111 (f : Cones.Frame u v) :
    Bound u v (0,1,2,1,1,1,1) (666,2399,1152,2661,1152,1760,1760,1760,1760) := bound f (by decide)

lemma ray1000000 (f : Cones.Frame u v) :
    Bound u v (1,0,0,0,0,0,0) (666,666,666,0,0,0,0,0,0) := bound f (by decide)

lemma ray1000100 (f : Cones.Frame u v) :
    Bound u v (1,0,0,0,1,0,0) (666,666,666,0,0,666,0,666,666) := bound f (by decide)

lemma ray1000110 (f : Cones.Frame u v) :
    Bound u v (1,0,0,0,1,1,0) (666,1152,1331,666,666,1152,0,666,666) := bound f (by decide)

lemma ray1000111 (f : Cones.Frame u v) :
    Bound u v (1,0,0,0,1,1,1) (666,1760,1331,1152,1152,1152,0,1152,1152) := bound f (by decide)

lemma ray1010111 (f : Cones.Frame u v) :
    Bound u v (1,0,1,0,1,1,1) (666,2304,1331,1760,1152,1152,666,1331,1152) := bound f (by decide)

lemma ray1011101 (f : Cones.Frame u v) :
    Bound u v (1,0,1,1,1,0,1) (666,1760,666,1152,1152,666,1152,1331,1760) := bound f (by decide)

lemma ray1011110 (f : Cones.Frame u v) :
    Bound u v (1,0,1,1,1,1,0) (666,1760,1331,1331,666,1152,1152,666,1331) := bound f (by decide)

lemma ray1011210 (f : Cones.Frame u v) :
    Bound u v (1,0,1,1,2,1,0) (666,1760,1760,1331,666,1760,1152,1152,1996) := bound f (by decide)

lemma ray1011211 (f : Cones.Frame u v) :
    Bound u v (1,0,1,1,2,1,1) (666,2304,1760,1760,1331,1760,1152,1760,2399) := bound f (by decide)

lemma ray1101000 (f : Cones.Frame u v) :
    Bound u v (1,1,0,1,0,0,0) (1152,666,666,666,0,666,666,0,666) := bound f (by decide)

lemma ray1101010 (f : Cones.Frame u v) :
    Bound u v (1,1,0,1,0,1,0) (1152,1152,1152,1152,666,1152,666,0,666) := bound f (by decide)

lemma ray1101100 (f : Cones.Frame u v) :
    Bound u v (1,1,0,1,1,0,0) (1152,666,666,666,0,1331,666,666,1331) := bound f (by decide)

lemma ray1101101 (f : Cones.Frame u v) :
    Bound u v (1,1,0,1,1,0,1) (1152,1331,666,666,666,1331,666,1152,1760) := bound f (by decide)

lemma ray1101111 (f : Cones.Frame u v) :
    Bound u v (1,1,0,1,1,1,1) (1152,1760,1331,1331,1152,1760,666,1152,1760) := bound f (by decide)

lemma ray1111000 (f : Cones.Frame u v) :
    Bound u v (1,1,1,1,0,0,0) (1152,1152,666,1152,0,666,1152,666,666) := bound f (by decide)

lemma ray1111010 (f : Cones.Frame u v) :
    Bound u v (1,1,1,1,0,1,0) (1152,1760,1152,1760,666,1152,1152,666,666) := bound f (by decide)

lemma ray1111011 (f : Cones.Frame u v) :
    Bound u v (1,1,1,1,0,1,1) (1152,2304,1152,1996,1152,1152,1152,1152,1152) := bound f (by decide)

lemma ray1111111 (f : Cones.Frame u v) :
    Bound u v (1,1,1,1,1,1,1) (1152,2304,1331,1996,1152,1760,1152,1331,1760) := bound f (by decide)

lemma ray1111121 (f : Cones.Frame u v) :
    Bound u v (1,1,1,1,1,2,1) (1152,2900,1996,2661,1760,2304,1152,1331,1760) := bound f (by decide)

lemma ray1112110 (f : Cones.Frame u v) :
    Bound u v (1,1,1,2,1,1,0) (1152,1760,1331,1760,666,1760,1760,666,1996) := bound f (by decide)

lemma ray2011110 (f : Cones.Frame u v) :
    Bound u v (2,0,1,1,1,1,0) (1331,2304,1760,1331,666,1152,1152,666,1331) := bound f (by decide)

lemma ray2101101 (f : Cones.Frame u v) :
    Bound u v (2,1,0,1,1,0,1) (1760,1996,1152,666,666,1331,666,1152,1760) := bound f (by decide)

lemma ray2101102 (f : Cones.Frame u v) :
    Bound u v (2,1,0,1,1,0,2) (1760,2661,1152,1152,1331,1331,666,1760,2304) := bound f (by decide)

/- Distributions on terminal trees are encoded as integer multiplicities.
Each entry (i,n) gives n+1 copies of the tree i. -/
def mix0 : Mix :=
  [(.path_cdbae,2), (.path_baecd,16)]

def mix1 : Mix :=
  [(.path_cdbae,16), (.path_abecd,2)]

def mix2 : Mix :=
  [(.fork_cdeba,16), (.path_abdce,2)]

def mix3 : Mix :=
  [(.path_cdbae,0), (.fork_baedc,4), (.path_abdce,0)]

def mix4 : Mix :=
  [(.path_cdbae,2), (.path_abdce,10), (.fork_dceba,5)]

def mix5 : Mix :=
  [(.path_cdbae,2), (.path_abecd,16)]

def mix6 : Mix :=
  [(.path_abecd,0), (.path_aebdc,0), (.fork_eacbd,0), (.fork_eabcd,3)]

def mix7 : Mix :=
  [(.path_baecd,0), (.fork_badec,5)]

def mix8 : Mix :=
  [(.fork_ecdab,16), (.fork_badec,2)]

def mix9 : Mix :=
  [(.path_cdbae,49), (.path_aebdc,0), (.fork_eacbd,8)]

def mix10 : Mix :=
  [(.fork_baedc,3), (.fork_badec,0), (.path_aebdc,1)]

def mix11 : Mix :=
  [(.path_baecd,0), (.path_abdce,0), (.path_abecd,4)]

def mix12 : Mix :=
  [(.path_cdbae,0), (.path_abdce,0), (.fork_dceba,4)]

def mix13 : Mix :=
  [(.path_baecd,10), (.path_abdce,2), (.path_abecd,5)]

def mix14 : Mix :=
  [(.path_cdeab,2), (.fork_baedc,2), (.path_abecd,2), (.path_abedc,10)]

def mix15 : Mix :=
  [(.fork_badce,0)]

def mix16 : Mix :=
  [(.fork_bcdae,16), (.fork_badec,2)]

def mix17 : Mix :=
  [(.fork_badec,2), (.fork_ecdba,16)]

def mix18 : Mix :=
  [(.path_cdbae,0), (.path_baecd,5), (.fork_ecdab,1)]

def mix19 : Mix :=
  [(.path_baecd,10), (.fork_cdeba,5), (.path_abdce,2)]

def mix20 : Mix :=
  [(.path_cdbae,2), (.path_baecd,2), (.path_cdeab,13)]

def mix21 : Mix :=
  [(.path_cdbae,4), (.fork_baedc,16), (.path_abdce,4), (.path_aebdc,5)]

def mix22 : Mix :=
  [(.path_abdce,0), (.path_abecd,1)]

def mix23 : Mix :=
  [(.fork_dceba,0), (.path_abdec,2)]

def mix24 : Mix :=
  [(.star_bacde,5), (.fork_badec,0)]

def mix25 : Mix :=
  [(.path_baecd,2), (.fork_baedc,16)]

def mix26 : Mix :=
  [(.fork_cdeab,16), (.path_abdce,2)]

def mix27 : Mix :=
  [(.path_baecd,2), (.fork_baecd,16)]

def mix28 : Mix :=
  [(.path_abdce,2), (.fork_dceba,16)]

def mix29 : Mix :=
  [(.path_baecd,5), (.path_abdce,0), (.fork_eabcd,1)]

def mix30 : Mix :=
  [(.path_cdbae,10), (.fork_dceba,5), (.path_abdec,2)]

def mix31 : Mix :=
  [(.path_cdbae,15), (.path_baecd,21), (.path_cdeab,0)]

def mix32 : Mix :=
  [(.path_cdeab,0), (.fork_baedc,15), (.path_abecd,21)]

def mix33 : Mix :=
  [(.fork_abecd,4), (.path_eabcd,18), (.path_cdbae,3), (.path_baecd,4)]

def mix34 : Mix :=
  [(.path_cdbae,12), (.path_baecd,33), (.path_cdeab,23), (.path_abdce,14)]

def mix35 : Mix :=
  [(.path_cdbae,34), (.fork_baedc,27), (.path_abdce,13), (.path_aebdc,14)]

def mix36 : Mix :=
  [(.path_cdeab,6), (.fork_baedc,6), (.path_abdce,5), (.fork_dceba,5), (.path_abecd,19)]

def mix37 : Mix :=
  [(.path_baecd,7), (.fork_cdeba,4), (.path_abdce,2), (.path_abecd,31), (.path_aebdc,4)]

def mix38 : Mix :=
  [(.path_baecd,8), (.path_abdce,8), (.path_abecd,30), (.path_aebdc,1), (.fork_eabcd,7)]

def mix39 : Mix :=
  [(.path_abdce,0)]

def mix40 : Mix :=
  [(.path_baecd,1), (.path_abdce,0)]

def mix41 : Mix :=
  [(.path_cdbae,1), (.path_abdce,0)]

def mix42 : Mix :=
  [(.fork_baedc,1), (.path_abdce,0)]

def mix43 : Mix :=
  [(.path_cdbae,1), (.fork_badec,0)]

def mix44 : Mix :=
  [(.fork_baedc,1), (.fork_badec,0)]

def mix45 : Mix :=
  [(.fork_bcdae,2), (.fork_badec,0)]

def mix46 : Mix :=
  [(.path_cdbae,5), (.fork_badec,0)]

def mix47 : Mix :=
  [(.path_eabcd,4), (.fork_baecd,3)]

def mix48 : Mix :=
  [(.path_baecd,2), (.star_bacde,16)]

def mix49 : Mix :=
  [(.path_eabcd,0), (.path_baecd,4), (.path_abdce,0)]

def mix50 : Mix :=
  [(.path_cdbae,4), (.path_baecd,0), (.fork_badec,0)]

def mix51 : Mix :=
  [(.fork_abecd,0), (.path_cdbae,2), (.path_baecd,3)]

def mix52 : Mix :=
  [(.path_eabcd,3), (.path_cdbae,0), (.fork_cdeba,3)]

def mix53 : Mix :=
  [(.fork_abecd,13), (.path_cdbae,2), (.path_baecd,2)]

def mix54 : Mix :=
  [(.path_cdbae,7), (.path_baecd,2), (.path_cdeab,8)]

def mix55 : Mix :=
  [(.fork_bcdae,2), (.star_bacde,5), (.fork_badec,10)]

def mix56 : Mix :=
  [(.fork_abecd,0), (.fork_bcdae,9), (.path_baecd,13)]

def mix57 : Mix :=
  [(.path_cdbae,0), (.path_baecd,0), (.path_cdeab,4), (.fork_ecdab,1)]

def mix58 : Mix :=
  [(.path_cdbae,2), (.path_baecd,7), (.path_cdeab,5), (.path_abdce,2)]

def mix59 : Mix :=
  [(.path_baecd,10), (.fork_badec,20), (.path_abecd,30), (.fork_eacbd,8)]

def mix60 : Mix :=
  [(.fork_abecd,0), (.fork_bcdae,0), (.path_eabcd,0), (.path_cdbae,0), (.path_baecd,2)]

def mix61 : Mix :=
  [(.fork_bcdae,1), (.star_bacde,2), (.fork_badce,2), (.path_aebdc,1), (.fork_eacbd,3)]

def mix62 : Mix :=
  [(.path_baecd,9), (.fork_baecd,1), (.fork_cdeba,2), (.fork_baedc,2), (.path_abecd,1)]

def mix63 : Mix :=
  [(.path_baecd,4), (.fork_baedc,18), (.fork_badec,0), (.path_abdce,3), (.path_abecd,3)]

def mix64 : Mix :=
  [(.path_baecd,42), (.fork_baedc,178), (.fork_badec,21), (.path_abdce,20), (.path_abecd,15)]

def mix65 : Mix :=
  [(.path_baecd,5), (.path_abdce,0), (.path_abecd,3), (.path_aebdc,0), (.fork_eacbd,0), (.fork_eabcd,0)]

def mix66 : Mix :=
  [(.path_baecd,2), (.fork_baecd,6), (.fork_cdeba,8), (.fork_baedc,3), (.fork_badec,1), (.path_abecd,2)]

end Pentagon.Fan
end

noncomputable section
namespace Pentagon.Fan
open Quadrilateral
variable {u v : E}

/- Choose a distribution at each leaf. The split lemmas certify coverage. -/

set_option maxHeartbeats 1000000 in
lemma region1 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,1,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (0,0,0,0,1,1,1) (0,0,0,0,0,1,1) (0,0,0,0,0,0,1) := by
  refine split05 ?_ ?_
  · exact seed mix13 (by intro h; cases h)
      ((ray1000111 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray0000111 f).fit (by decide))
      ((ray0000011 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split16 ?_ ?_
    · refine split02 ?_ ?_
      · exact seed mix13 (by intro h; cases h)
          ((ray1011210 f).fit (by decide))
          ((ray0101001 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray0000111 f).fit (by decide))
          ((ray1000111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · refine split26 ?_ ?_
        · exact seed mix47 (by intro h; cases h)
            ((ray1000100 f).fit (by decide))
            ((ray0101001 f).fit (by decide))
            ((ray1011211 f).fit (by decide))
            ((ray0001000 f).fit (by decide))
            ((ray0000111 f).fit (by decide))
            ((ray1000111 f).fit (by decide))
            ((ray0000001 f).fit (by decide))
        · exact seed mix52 (by intro h; cases h)
            ((ray1000100 f).fit (by decide))
            ((ray0101001 f).fit (by decide))
            ((ray1011210 f).fit (by decide))
            ((ray0001000 f).fit (by decide))
            ((ray0000111 f).fit (by decide))
            ((ray1000111 f).fit (by decide))
            ((ray1011211 f).fit (by decide))
    · refine split01 ?_ ?_
      · exact seed mix19 (by intro h; cases h)
          ((ray1101100 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray0000111 f).fit (by decide))
          ((ray1000111 f).fit (by decide))
          ((ray0101001 f).fit (by decide))
      · refine split06 ?_ ?_
        · exact seed mix19 (by intro h; cases h)
            ((ray1101101 f).fit (by decide))
            ((ray1101100 f).fit (by decide))
            ((ray0011110 f).fit (by decide))
            ((ray0001000 f).fit (by decide))
            ((ray0000111 f).fit (by decide))
            ((ray1000111 f).fit (by decide))
            ((ray0101001 f).fit (by decide))
        · exact seed mix2 (by intro h; cases h)
            ((ray1000100 f).fit (by decide))
            ((ray1101100 f).fit (by decide))
            ((ray0011110 f).fit (by decide))
            ((ray0001000 f).fit (by decide))
            ((ray0000111 f).fit (by decide))
            ((ray1000111 f).fit (by decide))
            ((ray1101101 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region2 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,1,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,1) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,0,0,1,1,1) (0,0,0,0,0,0,1) := by
  refine split01 ?_ ?_
  · refine split23 ?_ ?_
    · exact seed mix53 (by intro h; cases h)
        ((ray1101100 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0012111 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix1 (by intro h; cases h)
        ((ray1101100 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0011111 f).fit (by decide))
        ((ray0012111 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
  · refine split23 ?_ ?_
    · exact seed mix33 (by intro h; cases h)
        ((ray1000100 f).fit (by decide))
        ((ray1101100 f).fit (by decide))
        ((ray0012111 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix1 (by intro h; cases h)
        ((ray1000100 f).fit (by decide))
        ((ray1101100 f).fit (by decide))
        ((ray0011111 f).fit (by decide))
        ((ray0012111 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region3 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,1,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,0,0,1,1,1) (0,0,1,1,1,1,1) := by
  refine split46 ?_ ?_
  · refine split01 ?_ ?_
    · exact seed mix0 (by intro h; cases h)
        ((ray1101100 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0011211 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0011111 f).fit (by decide))
    · refine split06 ?_ ?_
      · exact seed mix0 (by intro h; cases h)
          ((ray1011211 f).fit (by decide))
          ((ray1101100 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray0011211 f).fit (by decide))
          ((ray0000111 f).fit (by decide))
          ((ray0011111 f).fit (by decide))
      · exact seed mix2 (by intro h; cases h)
          ((ray1000100 f).fit (by decide))
          ((ray1101100 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray0011211 f).fit (by decide))
          ((ray0000111 f).fit (by decide))
          ((ray1011211 f).fit (by decide))
  · refine split01 ?_ ?_
    · exact seed mix26 (by intro h; cases h)
        ((ray1101100 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0011211 f).fit (by decide))
    · exact seed mix2 (by intro h; cases h)
        ((ray1000100 f).fit (by decide))
        ((ray1101100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0011211 f).fit (by decide))

lemma region4 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,1,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,0,0,1,1,1) (0,0,0,0,0,0,1) := by
  exact split26 (region2 f) (region3 f)

lemma region5 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,1,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,0,0,0,1,1) (0,0,0,0,0,0,1) := by
  exact split45 (region1 f) (region4 f)

set_option maxHeartbeats 1000000 in
lemma region6 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,1,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,1,1) := by
  refine split46 ?_ ?_
  · refine split06 ?_ ?_
    · exact seed mix13 (by intro h; cases h)
        ((ray1000111 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
    · refine split01 ?_ ?_
      · exact seed mix19 (by intro h; cases h)
          ((ray1101100 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray0000111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray1000111 f).fit (by decide))
      · exact seed mix2 (by intro h; cases h)
          ((ray1000100 f).fit (by decide))
          ((ray1101100 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray0000111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray1000111 f).fit (by decide))
  · refine split01 ?_ ?_
    · exact seed mix26 (by intro h; cases h)
        ((ray1101100 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
    · exact seed mix2 (by intro h; cases h)
        ((ray1000100 f).fit (by decide))
        ((ray1101100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000111 f).fit (by decide))

lemma region7 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,1,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split56 (region5 f) (region6 f)

set_option maxHeartbeats 1000000 in
lemma region8 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,1,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (1,0,0,0,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  refine split46 ?_ ?_
  · refine split16 ?_ ?_
    · refine split15 ?_ ?_
      · exact seed mix11 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray1000111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · refine split01 ?_ ?_
        · exact seed mix62 (by intro h; cases h)
            ((ray2101101 f).fit (by decide))
            ((ray1101101 f).fit (by decide))
            ((ray0011110 f).fit (by decide))
            ((ray0001000 f).fit (by decide))
            ((ray1000111 f).fit (by decide))
            ((ray1101111 f).fit (by decide))
            ((ray0000001 f).fit (by decide))
        · refine split16 ?_ ?_
          · exact seed mix37 (by intro h; cases h)
              ((ray1000000 f).fit (by decide))
              ((ray2101102 f).fit (by decide))
              ((ray0011110 f).fit (by decide))
              ((ray0001000 f).fit (by decide))
              ((ray1000111 f).fit (by decide))
              ((ray1101111 f).fit (by decide))
              ((ray0000001 f).fit (by decide))
          · exact seed mix2 (by intro h; cases h)
              ((ray1000000 f).fit (by decide))
              ((ray2101101 f).fit (by decide))
              ((ray0011110 f).fit (by decide))
              ((ray0001000 f).fit (by decide))
              ((ray1000111 f).fit (by decide))
              ((ray1101111 f).fit (by decide))
              ((ray2101102 f).fit (by decide))
    · exact seed mix2 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1000111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray1101101 f).fit (by decide))
  · exact seed mix2 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray1101100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray1000110 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray1000111 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region9 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,1,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (1,0,0,0,1,0,0) (1,0,0,0,1,1,0) (0,0,0,0,0,0,1) := by
  refine split56 ?_ ?_
  · refine split16 ?_ ?_
    · refine split23 ?_ ?_
      · refine split26 ?_ ?_
        · exact seed mix27 (by intro h; cases h)
            ((ray1000000 f).fit (by decide))
            ((ray1101101 f).fit (by decide))
            ((ray0012111 f).fit (by decide))
            ((ray0001000 f).fit (by decide))
            ((ray1000100 f).fit (by decide))
            ((ray1000111 f).fit (by decide))
            ((ray0000001 f).fit (by decide))
        · exact seed mix66 (by intro h; cases h)
            ((ray1000000 f).fit (by decide))
            ((ray1101101 f).fit (by decide))
            ((ray0012110 f).fit (by decide))
            ((ray0001000 f).fit (by decide))
            ((ray1000100 f).fit (by decide))
            ((ray1000111 f).fit (by decide))
            ((ray0012111 f).fit (by decide))
      · exact seed mix63 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101101 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0012110 f).fit (by decide))
          ((ray1000100 f).fit (by decide))
          ((ray1000111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
    · exact seed mix2 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1000100 f).fit (by decide))
        ((ray1000111 f).fit (by decide))
        ((ray1101101 f).fit (by decide))
  · exact seed mix2 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray1101100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray1000100 f).fit (by decide))
      ((ray1000110 f).fit (by decide))
      ((ray1000111 f).fit (by decide))

lemma region10 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,1,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (1,0,0,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split45 (region8 f) (region9 f)

set_option maxHeartbeats 1000000 in
lemma region11 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,1,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (1,1,0,1,1,0,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  refine split45 ?_ ?_
  · refine split01 ?_ ?_
    · exact seed mix0 (by intro h; cases h)
        ((ray1101010 f).fit (by decide))
        ((ray0101010 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1101111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix11 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101010 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1101111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
  · refine split01 ?_ ?_
    · exact seed mix0 (by intro h; cases h)
        ((ray1101010 f).fit (by decide))
        ((ray0101010 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1101101 f).fit (by decide))
        ((ray1101111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split04 ?_ ?_
      · exact seed mix49 (by intro h; cases h)
          ((ray2101101 f).fit (by decide))
          ((ray1101010 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray1101101 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · refine split46 ?_ ?_
        · exact seed mix37 (by intro h; cases h)
            ((ray1000000 f).fit (by decide))
            ((ray1101010 f).fit (by decide))
            ((ray0011110 f).fit (by decide))
            ((ray0001000 f).fit (by decide))
            ((ray2101102 f).fit (by decide))
            ((ray1101111 f).fit (by decide))
            ((ray0000001 f).fit (by decide))
        · exact seed mix2 (by intro h; cases h)
            ((ray1000000 f).fit (by decide))
            ((ray1101010 f).fit (by decide))
            ((ray0011110 f).fit (by decide))
            ((ray0001000 f).fit (by decide))
            ((ray2101101 f).fit (by decide))
            ((ray1101111 f).fit (by decide))
            ((ray2101102 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region12 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (1,1,0,1,1,0,1) (0,1,0,1,0,1,0) (0,0,0,0,0,0,1) := by
  refine split02 ?_ ?_
  · exact seed mix0 (by intro h; cases h)
      ((ray1011110 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray1101101 f).fit (by decide))
      ((ray0101010 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split05 ?_ ?_
    · exact seed mix0 (by intro h; cases h)
        ((ray1101010 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray1011110 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1101101 f).fit (by decide))
        ((ray0101010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split02 ?_ ?_
      · exact seed mix13 (by intro h; cases h)
          ((ray2011110 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray1011110 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray1101101 f).fit (by decide))
          ((ray1101010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix6 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray2011110 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray1101101 f).fit (by decide))
          ((ray1101010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))

lemma region13 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (1,1,0,1,1,0,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split15 (region11 f) (region12 f)

set_option maxHeartbeats 1000000 in
lemma region14 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (1,1,0,1,1,0,0) (0,0,0,0,0,1,0) (1,1,0,1,1,0,1) := by
  refine split35 ?_ ?_
  · exact seed mix39 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0001010 f).fit (by decide))
      ((ray1101100 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray1101101 f).fit (by decide))
  · exact seed mix15 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray1101100 f).fit (by decide))
      ((ray0001010 f).fit (by decide))
      ((ray1101101 f).fit (by decide))

lemma region15 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (1,1,0,1,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split46 (region13 f) (region14 f)

lemma region16 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (1,0,0,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split14 (region10 f) (region15 f)

lemma region17 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split04 (region7 f) (region16 f)

set_option maxHeartbeats 1000000 in
lemma region18 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,1,0,0) (0,1,0,1,0,0,1) (0,0,1,1,1,0,1) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  refine split35 ?_ ?_
  · refine split34 ?_ ?_
    · exact seed mix46 (by intro h; cases h)
        ((ray1000100 f).fit (by decide))
        ((ray0101001 f).fit (by decide))
        ((ray0011101 f).fit (by decide))
        ((ray0012210 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix50 (by intro h; cases h)
        ((ray1000100 f).fit (by decide))
        ((ray0101001 f).fit (by decide))
        ((ray0011101 f).fit (by decide))
        ((ray0012110 f).fit (by decide))
        ((ray0012210 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
  · refine split56 ?_ ?_
    · exact seed mix33 (by intro h; cases h)
        ((ray1000100 f).fit (by decide))
        ((ray0101001 f).fit (by decide))
        ((ray0011101 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0012111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix16 (by intro h; cases h)
        ((ray1000100 f).fit (by decide))
        ((ray0101001 f).fit (by decide))
        ((ray0011101 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0012110 f).fit (by decide))
        ((ray0012111 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region19 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,1,0,1) (0,0,1,1,1,0,1) (0,0,0,1,0,0,0) (1,0,0,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  refine split35 ?_ ?_
  · exact seed mix64 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray1101101 f).fit (by decide))
      ((ray0011101 f).fit (by decide))
      ((ray0012110 f).fit (by decide))
      ((ray1000100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split56 ?_ ?_
    · exact seed mix27 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101101 f).fit (by decide))
        ((ray0011101 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1000100 f).fit (by decide))
        ((ray0012111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix48 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101101 f).fit (by decide))
        ((ray0011101 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1000100 f).fit (by decide))
        ((ray0012110 f).fit (by decide))
        ((ray0012111 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region20 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,1) (0,0,1,1,1,0,1) (0,0,0,1,0,0,0) (1,1,0,1,1,0,1) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  refine split02 ?_ ?_
  · refine split25 ?_ ?_
    · exact seed mix0 (by intro h; cases h)
        ((ray1011101 f).fit (by decide))
        ((ray0101001 f).fit (by decide))
        ((ray0022211 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1101101 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix60 (by intro h; cases h)
        ((ray1011101 f).fit (by decide))
        ((ray0101001 f).fit (by decide))
        ((ray0011101 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1101101 f).fit (by decide))
        ((ray0022211 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
  · refine split05 ?_ ?_
    · exact seed mix0 (by intro h; cases h)
        ((ray1011110 f).fit (by decide))
        ((ray0101001 f).fit (by decide))
        ((ray1011101 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1101101 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split05 ?_ ?_
      · exact seed mix65 (by intro h; cases h)
          ((ray2011110 f).fit (by decide))
          ((ray0101001 f).fit (by decide))
          ((ray1011101 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray1101101 f).fit (by decide))
          ((ray1011110 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix6 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray0101001 f).fit (by decide))
          ((ray1011101 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray1101101 f).fit (by decide))
          ((ray2011110 f).fit (by decide))
          ((ray0000001 f).fit (by decide))

lemma region21 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,1) (0,0,1,1,1,0,1) (0,0,0,1,0,0,0) (1,0,0,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  exact split14 (region19 f) (region20 f)

lemma region22 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,1) (0,0,1,1,1,0,1) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  exact split04 (region18 f) (region21 f)

set_option maxHeartbeats 1000000 in
lemma region23 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,0,1) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,1,1,1,1,0) (0,1,0,1,0,0,1) := by
  refine split04 ?_ ?_
  · exact seed mix16 (by intro h; cases h)
      ((ray1000100 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0011101 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray0000100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0101001 f).fit (by decide))
  · refine split02 ?_ ?_
    · exact seed mix16 (by intro h; cases h)
        ((ray1011101 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0011101 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1000100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0101001 f).fit (by decide))
    · refine split05 ?_ ?_
      · exact seed mix45 (by intro h; cases h)
          ((ray1011110 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray1011101 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray1000100 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0101001 f).fit (by decide))
      · exact seed mix61 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray1011101 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray1000100 f).fit (by decide))
          ((ray1011110 f).fit (by decide))
          ((ray0101001 f).fit (by decide))

lemma region24 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,0,1) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  exact split16 (region22 f) (region23 f)

set_option maxHeartbeats 1000000 in
lemma region25 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,0,0) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,1,1,1,1,0) (0,0,1,1,1,0,1) := by
  refine split16 ?_ ?_
  · exact seed mix24 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray0112101 f).fit (by decide))
      ((ray0011100 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray0000100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0011101 f).fit (by decide))
  · exact seed mix15 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0011100 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray0000100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0112101 f).fit (by decide))

lemma region26 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,0,0) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  exact split26 (region24 f) (region25 f)

lemma region27 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,1,0,0) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split25 (region17 f) (region26 f)

set_option maxHeartbeats 1000000 in
lemma region28 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,1,1) (0,0,1,1,1,1,0) (0,0,0,0,1,1,1) (0,0,0,0,0,1,1) (0,0,0,0,0,0,1) := by
  refine split02 ?_ ?_
  · exact seed mix31 (by intro h; cases h)
      ((ray1111111 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0010111 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000111 f).fit (by decide))
      ((ray0000011 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split04 ?_ ?_
    · exact seed mix0 (by intro h; cases h)
        ((ray1101111 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray1111111 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split03 ?_ ?_
      · exact seed mix0 (by intro h; cases h)
          ((ray1112110 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray0000011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix29 (by intro h; cases h)
          ((ray1101000 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray0000011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region29 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,1,1) (0,0,1,0,1,1,1) (0,0,0,0,0,0,1) := by
  refine split04 ?_ ?_
  · exact seed mix1 (by intro h; cases h)
      ((ray1101111 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0010100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000111 f).fit (by decide))
      ((ray0010111 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split05 ?_ ?_
    · exact seed mix1 (by intro h; cases h)
        ((ray1111111 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1101111 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split03 ?_ ?_
      · exact seed mix1 (by intro h; cases h)
          ((ray1112110 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix9 (by intro h; cases h)
          ((ray1101000 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))

lemma region30 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,1,1) (0,0,0,0,0,1,1) (0,0,0,0,0,0,1) := by
  exact split25 (region28 f) (region29 f)

set_option maxHeartbeats 1000000 in
lemma region31 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,1,1) := by
  refine split26 ?_ ?_
  · refine split02 ?_ ?_
    · exact seed mix34 (by intro h; cases h)
        ((ray1111111 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
    · exact seed mix40 (by intro h; cases h)
        ((ray1101000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray1111111 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
  · exact seed mix4 (by intro h; cases h)
      ((ray1101000 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0010100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000111 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray0010111 f).fit (by decide))

lemma region32 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split56 (region30 f) (region31 f)

set_option maxHeartbeats 1000000 in
lemma region33 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (0,0,1,0,1,1,1) (0,0,1,1,1,1,0) (0,0,0,0,1,1,1) (0,0,0,0,0,1,1) (0,0,0,0,0,0,1) := by
  refine split12 ?_ ?_
  · exact seed mix32 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray1111111 f).fit (by decide))
      ((ray0010111 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000111 f).fit (by decide))
      ((ray0000011 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split14 ?_ ?_
    · exact seed mix11 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101111 f).fit (by decide))
        ((ray1111111 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split13 ?_ ?_
      · exact seed mix11 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray0000011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix38 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101000 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray0000011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region34 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,1,1) (0,0,1,0,1,1,1) (0,0,0,0,0,0,1) := by
  refine split14 ?_ ?_
  · exact seed mix3 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray1101111 f).fit (by decide))
      ((ray0010100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000111 f).fit (by decide))
      ((ray0010111 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split15 ?_ ?_
    · exact seed mix3 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1111111 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1101111 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split13 ?_ ?_
      · exact seed mix3 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix21 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101000 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))

lemma region35 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,1,1) (0,0,0,0,0,1,1) (0,0,0,0,0,0,1) := by
  exact split25 (region33 f) (region34 f)

set_option maxHeartbeats 1000000 in
lemma region36 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,1,1) := by
  refine split26 ?_ ?_
  · refine split12 ?_ ?_
    · exact seed mix36 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1111111 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
    · exact seed mix22 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101000 f).fit (by decide))
        ((ray1111111 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
  · exact seed mix4 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray1101000 f).fit (by decide))
      ((ray0010100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000111 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray0010111 f).fit (by decide))

lemma region37 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split56 (region35 f) (region36 f)

lemma region38 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split01 (region32 f) (region37 f)

set_option maxHeartbeats 1000000 in
lemma region39 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,0,1) (0,0,0,0,1,1,1) (0,0,0,0,0,0,1) := by
  refine split01 ?_ ?_
  · refine split05 ?_ ?_
    · exact seed mix1 (by intro h; cases h)
        ((ray1101111 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000101 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split03 ?_ ?_
      · exact seed mix1 (by intro h; cases h)
          ((ray1112110 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0000101 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix35 (by intro h; cases h)
          ((ray1101000 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray0000101 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
  · refine split15 ?_ ?_
    · exact seed mix3 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101111 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000101 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split13 ?_ ?_
      · exact seed mix3 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0000101 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix21 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101000 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray0000101 f).fit (by decide))
          ((ray1101111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))

lemma region40 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,0,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split45 (region38 f) (region39 f)

set_option maxHeartbeats 1000000 in
lemma region41 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,1,0,1) := by
  refine split56 ?_ ?_
  · refine split01 ?_ ?_
    · exact seed mix41 (by intro h; cases h)
        ((ray1101000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000101 f).fit (by decide))
    · exact seed mix42 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101000 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0000111 f).fit (by decide))
        ((ray0000101 f).fit (by decide))
  · exact seed mix4 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0010100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000100 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray0000111 f).fit (by decide))

lemma region42 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split46 (region40 f) (region41 f)

set_option maxHeartbeats 1000000 in
lemma region43 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,0,0) (0,0,0,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  refine split36 ?_ ?_
  · refine split03 ?_ ?_
    · exact seed mix1 (by intro h; cases h)
        ((ray1011101 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0011101 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split04 ?_ ?_
      · exact seed mix1 (by intro h; cases h)
          ((ray1000100 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray1011101 f).fit (by decide))
          ((ray0000100 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · refine split05 ?_ ?_
        · exact seed mix1 (by intro h; cases h)
            ((ray1011110 f).fit (by decide))
            ((ray0101000 f).fit (by decide))
            ((ray0010100 f).fit (by decide))
            ((ray1011101 f).fit (by decide))
            ((ray1000100 f).fit (by decide))
            ((ray0011110 f).fit (by decide))
            ((ray0000001 f).fit (by decide))
        · refine split01 ?_ ?_
          · exact seed mix9 (by intro h; cases h)
              ((ray1101000 f).fit (by decide))
              ((ray0101000 f).fit (by decide))
              ((ray0010100 f).fit (by decide))
              ((ray1011101 f).fit (by decide))
              ((ray1000100 f).fit (by decide))
              ((ray1011110 f).fit (by decide))
              ((ray0000001 f).fit (by decide))
          · exact seed mix10 (by intro h; cases h)
              ((ray1000000 f).fit (by decide))
              ((ray1101000 f).fit (by decide))
              ((ray0010100 f).fit (by decide))
              ((ray1011101 f).fit (by decide))
              ((ray1000100 f).fit (by decide))
              ((ray1011110 f).fit (by decide))
              ((ray0000001 f).fit (by decide))
  · refine split16 ?_ ?_
    · exact seed mix24 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray0112101 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0011100 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0011101 f).fit (by decide))
    · exact seed mix15 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0011100 f).fit (by decide))
        ((ray0000100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0112101 f).fit (by decide))

lemma region44 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,0,0) (0,0,0,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split35 (region42 f) (region43 f)

lemma region45 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split23 (region27 f) (region44 f)

set_option maxHeartbeats 1000000 in
lemma region46 (f : Cones.Frame u v) :
    Cone u v (1,1,1,1,0,1,1) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,1) (0,0,0,0,0,0,1) := by
  refine split35 ?_ ?_
  · refine split12 ?_ ?_
    · exact seed mix54 (by intro h; cases h)
        ((ray1111011 f).fit (by decide))
        ((ray0111000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011121 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix31 (by intro h; cases h)
        ((ray1111011 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0111000 f).fit (by decide))
        ((ray0011121 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
  · exact seed mix1 (by intro h; cases h)
      ((ray1111011 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0010000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0010111 f).fit (by decide))
      ((ray0011121 f).fit (by decide))
      ((ray0000001 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region47 (f : Cones.Frame u v) :
    Cone u v (1,1,1,1,0,1,1) (0,1,1,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,1,1) := by
  refine split36 ?_ ?_
  · refine split14 ?_ ?_
    · exact seed mix20 (by intro h; cases h)
        ((ray1111011 f).fit (by decide))
        ((ray0121111 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011121 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
    · refine split23 ?_ ?_
      · exact seed mix18 (by intro h; cases h)
          ((ray1111011 f).fit (by decide))
          ((ray0111000 f).fit (by decide))
          ((ray0021121 f).fit (by decide))
          ((ray0011121 f).fit (by decide))
          ((ray0121111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0000011 f).fit (by decide))
      · exact seed mix57 (by intro h; cases h)
          ((ray1111011 f).fit (by decide))
          ((ray0111000 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0021121 f).fit (by decide))
          ((ray0121111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0000011 f).fit (by decide))
  · refine split14 ?_ ?_
    · exact seed mix28 (by intro h; cases h)
        ((ray1111011 f).fit (by decide))
        ((ray0121111 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0011121 f).fit (by decide))
    · refine split26 ?_ ?_
      · exact seed mix18 (by intro h; cases h)
          ((ray1111011 f).fit (by decide))
          ((ray0111000 f).fit (by decide))
          ((ray0021121 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0121111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0011121 f).fit (by decide))
      · exact seed mix8 (by intro h; cases h)
          ((ray1111011 f).fit (by decide))
          ((ray0111000 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0121111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0021121 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region48 (f : Cones.Frame u v) :
    Cone u v (1,1,1,1,0,1,1) (0,1,0,1,0,0,0) (0,1,1,1,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,1,1) := by
  refine split24 ?_ ?_
  · exact seed mix34 (by intro h; cases h)
      ((ray1111011 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0121111 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0010111 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray0000011 f).fit (by decide))
  · exact seed mix18 (by intro h; cases h)
      ((ray1111011 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0111000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0121111 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray0000011 f).fit (by decide))

lemma region49 (f : Cones.Frame u v) :
    Cone u v (1,1,1,1,0,1,1) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,1,1) := by
  exact split12 (region47 f) (region48 f)

lemma region50 (f : Cones.Frame u v) :
    Cone u v (1,1,1,1,0,1,1) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split56 (region46 f) (region49 f)

set_option maxHeartbeats 1000000 in
lemma region51 (f : Cones.Frame u v) :
    Cone u v (1,1,1,1,0,1,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (1,1,1,1,0,1,1) := by
  refine split14 ?_ ?_
  · exact seed mix12 (by intro h; cases h)
      ((ray1111010 f).fit (by decide))
      ((ray0111111 f).fit (by decide))
      ((ray0010000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0010111 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray1111011 f).fit (by decide))
  · refine split24 ?_ ?_
    · exact seed mix4 (by intro h; cases h)
        ((ray1111010 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0121111 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0111111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
    · exact seed mix8 (by intro h; cases h)
        ((ray1111010 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0121111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray1111011 f).fit (by decide))

lemma region52 (f : Cones.Frame u v) :
    Cone u v (1,1,1,1,0,1,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split06 (region50 f) (region51 f)

set_option maxHeartbeats 1000000 in
lemma region53 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,1,0) (0,1,0,1,0,0,0) (1,1,1,1,0,1,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  refine split26 ?_ ?_
  · refine split04 ?_ ?_
    · refine split34 ?_ ?_
      · exact seed mix58 (by intro h; cases h)
          ((ray1111121 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0021221 f).fit (by decide))
          ((ray0010111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix0 (by intro h; cases h)
          ((ray1111121 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0021221 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
    · exact seed mix0 (by intro h; cases h)
        ((ray1101010 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1111121 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
  · exact seed mix4 (by intro h; cases h)
      ((ray1101010 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray1111010 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0010111 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray1111011 f).fit (by decide))

lemma region54 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,1,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split02 (region52 f) (region53 f)

set_option maxHeartbeats 1000000 in
lemma region55 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (1,1,1,1,0,1,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (1,1,0,1,0,1,0) (0,0,0,0,0,0,1) := by
  refine split26 ?_ ?_
  · refine split04 ?_ ?_
    · refine split45 ?_ ?_
      · exact seed mix0 (by intro h; cases h)
          ((ray1111111 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1111121 f).fit (by decide))
          ((ray1101010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix1 (by intro h; cases h)
          ((ray1111111 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0010111 f).fit (by decide))
          ((ray1111121 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
    · refine split03 ?_ ?_
      · exact seed mix0 (by intro h; cases h)
          ((ray1112110 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray1101010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix29 (by intro h; cases h)
          ((ray1101000 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray1101010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
  · exact seed mix4 (by intro h; cases h)
      ((ray1101000 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray1111010 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0010111 f).fit (by decide))
      ((ray1101010 f).fit (by decide))
      ((ray1111011 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region56 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (1,1,1,1,0,1,0) (0,0,0,0,0,0,1) := by
  refine split56 ?_ ?_
  · refine split04 ?_ ?_
    · exact seed mix1 (by intro h; cases h)
        ((ray1111111 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split03 ?_ ?_
      · exact seed mix1 (by intro h; cases h)
          ((ray1112110 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix9 (by intro h; cases h)
          ((ray1101000 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
  · refine split04 ?_ ?_
    · exact seed mix30 (by intro h; cases h)
        ((ray1111111 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray1111010 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
    · exact seed mix7 (by intro h; cases h)
        ((ray1101000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1111111 f).fit (by decide))
        ((ray1111010 f).fit (by decide))
        ((ray1111011 f).fit (by decide))

lemma region57 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (1,1,0,1,0,1,0) (0,0,0,0,0,0,1) := by
  exact split25 (region55 f) (region56 f)

lemma region58 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split05 (region54 f) (region57 f)

set_option maxHeartbeats 1000000 in
lemma region59 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,1,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  refine split56 ?_ ?_
  · refine split15 ?_ ?_
    · refine split35 ?_ ?_
      · exact seed mix14 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011121 f).fit (by decide))
          ((ray0010111 f).fit (by decide))
          ((ray0000011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix25 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0010111 f).fit (by decide))
          ((ray0011121 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
    · exact seed mix3 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1111000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
  · refine split16 ?_ ?_
    · refine split36 ?_ ?_
      · exact seed mix14 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011121 f).fit (by decide))
          ((ray0010111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0000011 f).fit (by decide))
      · exact seed mix28 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0010111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0011121 f).fit (by decide))
    · exact seed mix12 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1111000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray1111011 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region60 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (1,1,1,1,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,1) (0,0,0,0,0,0,1) := by
  refine split25 ?_ ?_
  · refine split14 ?_ ?_
    · exact seed mix32 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1111111 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split13 ?_ ?_
      · exact seed mix5 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray0000011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix38 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray0000011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
  · refine split14 ?_ ?_
    · exact seed mix3 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1111111 f).fit (by decide))
        ((ray1111000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split13 ?_ ?_
      · exact seed mix3 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1111000 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix10 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101000 f).fit (by decide))
          ((ray1111000 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1111111 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region61 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (1,1,1,1,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,1,1) := by
  refine split26 ?_ ?_
  · refine split14 ?_ ?_
    · exact seed mix36 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1111111 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
    · exact seed mix22 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101000 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1111111 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000011 f).fit (by decide))
  · exact seed mix4 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray1101000 f).fit (by decide))
      ((ray1111000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0010111 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray1111011 f).fit (by decide))

lemma region62 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (1,1,1,1,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split56 (region60 f) (region61 f)

lemma region63 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split12 (region59 f) (region62 f)

lemma region64 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,1) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split01 (region58 f) (region63 f)

set_option maxHeartbeats 1000000 in
lemma region65 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,0) (0,0,0,0,0,1,0) (0,0,1,0,1,1,1) := by
  refine split16 ?_ ?_
  · exact seed mix12 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray0111111 f).fit (by decide))
      ((ray0010000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0010110 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray0010111 f).fit (by decide))
  · refine split26 ?_ ?_
    · exact seed mix4 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0121111 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010110 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0111111 f).fit (by decide))
    · exact seed mix23 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010110 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0121111 f).fit (by decide))

lemma region66 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split46 (region64 f) (region65 f)

set_option maxHeartbeats 1000000 in
lemma region67 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,0,0,1) (0,0,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  refine split05 ?_ ?_
  · exact seed mix0 (by intro h; cases h)
      ((ray1101010 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0011001 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split04 ?_ ?_
    · exact seed mix0 (by intro h; cases h)
        ((ray1112110 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1101010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix6 (by intro h; cases h)
        ((ray1101000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1112110 f).fit (by decide))
        ((ray1101010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region68 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,1,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,1) (0,0,1,1,0,0,1) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  refine split02 ?_ ?_
  · refine split24 ?_ ?_
    · exact seed mix0 (by intro h; cases h)
        ((ray1111011 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0021111 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split12 ?_ ?_
      · exact seed mix20 (by intro h; cases h)
          ((ray1111011 f).fit (by decide))
          ((ray0111001 f).fit (by decide))
          ((ray0010001 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0021111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix0 (by intro h; cases h)
          ((ray1111011 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0111001 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0021111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
  · exact seed mix0 (by intro h; cases h)
      ((ray1101010 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray1111011 f).fit (by decide))
      ((ray0011001 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray0000001 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region69 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,1) (0,0,1,1,0,0,1) (0,0,1,1,1,1,0) (1,1,0,1,0,1,0) (0,0,0,0,0,0,1) := by
  refine split25 ?_ ?_
  · refine split04 ?_ ?_
    · exact seed mix0 (by intro h; cases h)
        ((ray1112110 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1101010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix6 (by intro h; cases h)
        ((ray1101000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray1112110 f).fit (by decide))
        ((ray1101010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
  · refine split04 ?_ ?_
    · exact seed mix1 (by intro h; cases h)
        ((ray1112110 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010001 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix9 (by intro h; cases h)
        ((ray1101000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010001 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray1112110 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0000001 f).fit (by decide))

lemma region70 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,1) (0,0,1,1,0,0,1) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split05 (region68 f) (region69 f)

lemma region71 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,1) (0,0,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split23 (region67 f) (region70 f)

set_option maxHeartbeats 1000000 in
lemma region72 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,0,0,1) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,1,0,0,0,1) := by
  refine split05 ?_ ?_
  · refine split06 ?_ ?_
    · refine split46 ?_ ?_
      · refine split16 ?_ ?_
        · exact seed mix20 (by intro h; cases h)
            ((ray1111011 f).fit (by decide))
            ((ray0111001 f).fit (by decide))
            ((ray0010000 f).fit (by decide))
            ((ray0011001 f).fit (by decide))
            ((ray0021111 f).fit (by decide))
            ((ray0000010 f).fit (by decide))
            ((ray0010001 f).fit (by decide))
        · exact seed mix8 (by intro h; cases h)
            ((ray1111011 f).fit (by decide))
            ((ray0101000 f).fit (by decide))
            ((ray0010000 f).fit (by decide))
            ((ray0011001 f).fit (by decide))
            ((ray0021111 f).fit (by decide))
            ((ray0000010 f).fit (by decide))
            ((ray0111001 f).fit (by decide))
      · exact seed mix8 (by intro h; cases h)
          ((ray1111011 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0021111 f).fit (by decide))
    · exact seed mix8 (by intro h; cases h)
        ((ray1101010 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
  · refine split56 ?_ ?_
    · exact seed mix43 (by intro h; cases h)
        ((ray1101000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0010001 f).fit (by decide))
    · exact seed mix7 (by intro h; cases h)
        ((ray1101000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1101010 f).fit (by decide))
        ((ray1111011 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region73 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,1,1,0,0,1) := by
  refine split05 ?_ ?_
  · exact seed mix8 (by intro h; cases h)
      ((ray1101010 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0010000 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray0011001 f).fit (by decide))
  · exact seed mix7 (by intro h; cases h)
      ((ray1101000 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0010000 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray1101010 f).fit (by decide))
      ((ray0011001 f).fit (by decide))

lemma region74 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,1,0,0,0,1) := by
  exact split36 (region72 f) (region73 f)

lemma region75 (f : Cones.Frame u v) :
    Cone u v (1,1,0,1,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split26 (region71 f) (region74 f)

set_option maxHeartbeats 1000000 in
lemma region76 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (0,0,1,1,0,0,1) (0,0,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  refine split15 ?_ ?_
  · exact seed mix5 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray1101010 f).fit (by decide))
      ((ray0011001 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000010 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split14 ?_ ?_
    · exact seed mix5 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1112110 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1101010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix6 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101000 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray1112110 f).fit (by decide))
        ((ray1101010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region77 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (0,0,1,0,0,0,1) (0,0,1,1,0,0,1) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  refine split15 ?_ ?_
  · refine split12 ?_ ?_
    · refine split24 ?_ ?_
      · exact seed mix5 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0021111 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix14 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0010001 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0021111 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
    · exact seed mix5 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101010 f).fit (by decide))
        ((ray1111011 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
  · refine split25 ?_ ?_
    · refine split14 ?_ ?_
      · exact seed mix5 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1101010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix6 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101000 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1101010 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
    · refine split14 ?_ ?_
      · exact seed mix25 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray0010001 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix10 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101000 f).fit (by decide))
          ((ray0010001 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0000001 f).fit (by decide))

lemma region78 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (0,0,1,0,0,0,1) (0,0,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split23 (region76 f) (region77 f)

set_option maxHeartbeats 1000000 in
lemma region79 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,1,0,0,0,1) := by
  refine split36 ?_ ?_
  · refine split15 ?_ ?_
    · refine split16 ?_ ?_
      · refine split46 ?_ ?_
        · exact seed mix14 (by intro h; cases h)
            ((ray1000000 f).fit (by decide))
            ((ray1111011 f).fit (by decide))
            ((ray0010000 f).fit (by decide))
            ((ray0011001 f).fit (by decide))
            ((ray0021111 f).fit (by decide))
            ((ray0000010 f).fit (by decide))
            ((ray0010001 f).fit (by decide))
        · exact seed mix17 (by intro h; cases h)
            ((ray1000000 f).fit (by decide))
            ((ray1111011 f).fit (by decide))
            ((ray0010000 f).fit (by decide))
            ((ray0011001 f).fit (by decide))
            ((ray0011110 f).fit (by decide))
            ((ray0000010 f).fit (by decide))
            ((ray0021111 f).fit (by decide))
      · exact seed mix17 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101010 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0000010 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
    · refine split56 ?_ ?_
      · exact seed mix44 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101000 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
          ((ray0010001 f).fit (by decide))
      · exact seed mix7 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101000 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray1101010 f).fit (by decide))
          ((ray1111011 f).fit (by decide))
  · refine split15 ?_ ?_
    · exact seed mix17 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101010 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000010 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
    · exact seed mix7 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray1101010 f).fit (by decide))
        ((ray0011001 f).fit (by decide))

lemma region80 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (1,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split26 (region78 f) (region79 f)

lemma region81 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split01 (region75 f) (region80 f)

lemma region82 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,1,0,1,1,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split34 (region66 f) (region81 f)

set_option maxHeartbeats 1000000 in
lemma region83 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,1,1,0) (0,0,1,0,1,0,0) (0,0,1,0,1,1,0) (0,0,0,0,0,0,1) := by
  refine split56 ?_ ?_
  · refine split05 ?_ ?_
    · exact seed mix1 (by intro h; cases h)
        ((ray1010111 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split03 ?_ ?_
      · exact seed mix1 (by intro h; cases h)
          ((ray1011110 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray1010111 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · refine split01 ?_ ?_
        · exact seed mix35 (by intro h; cases h)
            ((ray1101000 f).fit (by decide))
            ((ray0101000 f).fit (by decide))
            ((ray0010000 f).fit (by decide))
            ((ray1011110 f).fit (by decide))
            ((ray0010100 f).fit (by decide))
            ((ray1010111 f).fit (by decide))
            ((ray0000001 f).fit (by decide))
        · exact seed mix21 (by intro h; cases h)
            ((ray1000000 f).fit (by decide))
            ((ray1101000 f).fit (by decide))
            ((ray0010000 f).fit (by decide))
            ((ray1011110 f).fit (by decide))
            ((ray0010100 f).fit (by decide))
            ((ray1010111 f).fit (by decide))
            ((ray0000001 f).fit (by decide))
  · refine split16 ?_ ?_
    · exact seed mix12 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray0111111 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0010110 f).fit (by decide))
        ((ray0010111 f).fit (by decide))
    · refine split06 ?_ ?_
      · exact seed mix30 (by intro h; cases h)
          ((ray1111111 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray0010110 f).fit (by decide))
          ((ray0111111 f).fit (by decide))
      · exact seed mix23 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0010000 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray0010110 f).fit (by decide))
          ((ray1111111 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region84 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,0,0,1) (0,0,1,1,1,0,1) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  refine split03 ?_ ?_
  · exact seed mix1 (by intro h; cases h)
      ((ray1011101 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0011001 f).fit (by decide))
      ((ray0011101 f).fit (by decide))
      ((ray0010100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split05 ?_ ?_
    · exact seed mix1 (by intro h; cases h)
        ((ray1011110 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray1011101 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split01 ?_ ?_
      · exact seed mix9 (by intro h; cases h)
          ((ray1101000 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray1011101 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray1011110 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix10 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1101000 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray1011101 f).fit (by decide))
          ((ray0010100 f).fit (by decide))
          ((ray1011110 f).fit (by decide))
          ((ray0000001 f).fit (by decide))

set_option maxHeartbeats 1000000 in
lemma region85 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,0,0,1) (0,0,0,1,0,0,1) (0,0,1,1,1,0,1) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  refine split04 ?_ ?_
  · exact seed mix51 (by intro h; cases h)
      ((ray1011101 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0011001 f).fit (by decide))
      ((ray0001001 f).fit (by decide))
      ((ray0011101 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split05 ?_ ?_
    · exact seed mix0 (by intro h; cases h)
        ((ray1011110 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0001001 f).fit (by decide))
        ((ray1011101 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · refine split15 ?_ ?_
      · exact seed mix5 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0001001 f).fit (by decide))
          ((ray1011101 f).fit (by decide))
          ((ray1011110 f).fit (by decide))
          ((ray0000001 f).fit (by decide))
      · exact seed mix6 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0001001 f).fit (by decide))
          ((ray1011101 f).fit (by decide))
          ((ray1112110 f).fit (by decide))
          ((ray0000001 f).fit (by decide))

lemma region86 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,1,0,0,1) (0,0,0,1,0,0,1) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  exact split34 (region84 f) (region85 f)

set_option maxHeartbeats 1000000 in
lemma region87 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,1,1,0,0,1) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  refine split05 ?_ ?_
  · exact seed mix1 (by intro h; cases h)
      ((ray1011110 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0010000 f).fit (by decide))
      ((ray0011001 f).fit (by decide))
      ((ray0010100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0000001 f).fit (by decide))
  · refine split01 ?_ ?_
    · exact seed mix9 (by intro h; cases h)
        ((ray1101000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray1011110 f).fit (by decide))
        ((ray0000001 f).fit (by decide))
    · exact seed mix10 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray1101000 f).fit (by decide))
        ((ray0010000 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray1011110 f).fit (by decide))
        ((ray0000001 f).fit (by decide))

lemma region88 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,1) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  exact split23 (region86 f) (region87 f)

set_option maxHeartbeats 1000000 in
lemma region89 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,1,0,0,1) := by
  refine split26 ?_ ?_
  · refine split46 ?_ ?_
    · refine split04 ?_ ?_
      · exact seed mix56 (by intro h; cases h)
          ((ray1011101 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray0011101 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0001001 f).fit (by decide))
      · exact seed mix59 (by intro h; cases h)
          ((ray1000000 f).fit (by decide))
          ((ray0101000 f).fit (by decide))
          ((ray0011001 f).fit (by decide))
          ((ray0001000 f).fit (by decide))
          ((ray1011101 f).fit (by decide))
          ((ray0011110 f).fit (by decide))
          ((ray0001001 f).fit (by decide))
    · exact seed mix55 (by intro h; cases h)
        ((ray1000000 f).fit (by decide))
        ((ray0101000 f).fit (by decide))
        ((ray0011001 f).fit (by decide))
        ((ray0001000 f).fit (by decide))
        ((ray0010100 f).fit (by decide))
        ((ray0011110 f).fit (by decide))
        ((ray0011101 f).fit (by decide))
  · exact seed mix7 (by intro h; cases h)
      ((ray1000000 f).fit (by decide))
      ((ray0101000 f).fit (by decide))
      ((ray0010000 f).fit (by decide))
      ((ray0001000 f).fit (by decide))
      ((ray0010100 f).fit (by decide))
      ((ray0011110 f).fit (by decide))
      ((ray0011001 f).fit (by decide))

lemma region90 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,1,1,1,0) (0,0,0,0,0,0,1) := by
  exact split36 (region88 f) (region89 f)

lemma region91 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,1,0,1,1,0) (0,0,0,0,0,0,1) := by
  exact split35 (region83 f) (region90 f)

lemma region92 (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,1,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split45 (region82 f) (region91 f)

lemma region (f : Cones.Frame u v) :
    Cone u v (1,0,0,0,0,0,0) (0,1,0,1,0,0,0) (0,0,1,0,0,0,0) (0,0,0,1,0,0,0) (0,0,0,0,1,0,0) (0,0,0,0,0,1,0) (0,0,0,0,0,0,1) := by
  exact split24 (region45 f) (region92 f)

/-- Exchange the two pairs of terminals beforehand so that q ≤ t. -/
lemma estimate (f : Cones.Frame u v) {p q r t e h k : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : q ≤ t)
    (he : 0 ≤ e) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    Fits u v (p,q,r,t,e,h,k) := by
  convert region f p q r (t-q) e h k hp hq hr (sub_nonneg.mpr ht) he hh hk using 1
  ext <;> simp [asR,Prod.smul_mk]

end Pentagon.Fan
end

noncomputable section
open OMA.S_wp_gilbert_pollak_conjecture
namespace Pentagon
open Quadrilateral
open Fan
open scoped Classical

namespace Opt
variable {P : Finset E} {L : ℝ} {a b c d e x y z : E}
variable (s : Opt P L a b c d e x y z)
include s

set_option maxHeartbeats 700000 in
/-- Coordinates in the two unit directions from the middle junction. -/
lemma diagram (ha : ray x a = -ray z y) (hb : ray x b = -ray z e)
    (hc : ray y c = -ray z x) (hd : ray y d = -ray z e) :
    costs (ray z x) (ray z y)
      (dist a x,dist b x,dist c y,dist d y,dist e z,dist x z,dist y z) =
      Fan.actual a b c d e := by
  have A : a = z + dist x z • ray z x - dist a x • ray z y := by
    have h := along x a
    rw [ha,smul_neg] at h
    rw [along]
    rw [sub_eq_add_neg, h]
    abel
  have B : b = z + dist x z • ray z x + dist b x • (ray z x + ray z y) := by
    rw [s.road,← hb,along,along]
    abel
  have C : c = z + dist y z • ray z y - dist c y • ray z x := by
    have h := along y c
    rw [hc,smul_neg] at h
    rw [along]
    rw [sub_eq_add_neg, h]
    abel
  have D : d = z + dist y z • ray z y + dist d y • (ray z x + ray z y) := by
    rw [s.road,← hd,along,along]
    abel
  have F : e = z - dist e z • (ray z x + ray z y) := by
    rw [s.road,smul_neg,along]
    abel
  have disp_ab : dist b x • ray z x +
      (dist a x + dist b x) • ray z y = b - a := by
    conv_rhs => rw [B,A]
    module
  have disp_ac : (dist x z + dist c y) • ray z x +
      (-(dist a x + dist y z)) • ray z y = a - c := by
    conv_rhs => rw [A,C]
    module
  have disp_ae : (dist x z + dist e z) • ray z x +
      (dist e z - dist a x) • ray z y = a - e := by
    conv_rhs => rw [A,F]
    module
  have disp_bc : (dist x z + dist b x + dist c y) • ray z x +
      (dist b x - dist y z) • ray z y = b - c := by
    conv_rhs => rw [B,C]
    module
  have disp_bd : (dist x z + dist b x - dist d y) • ray z x +
      (dist b x - dist d y - dist y z) • ray z y = b - d := by
    conv_rhs => rw [B,D]
    module
  have disp_be : (dist x z + dist b x + dist e z) • ray z x +
      (dist b x + dist e z) • ray z y = b - e := by
    conv_rhs => rw [B,F]
    module
  have disp_cd : (dist c y + dist d y) • ray z x +
      dist d y • ray z y = d - c := by
    conv_rhs => rw [D,C]
    module
  have disp_ce : (dist e z - dist c y) • ray z x +
      (dist y z + dist e z) • ray z y = c - e := by
    conv_rhs => rw [C,F]
    module
  have disp_de : (dist d y + dist e z) • ray z x +
      (dist y z + dist d y + dist e z) • ray z y = d - e := by
    conv_rhs => rw [D,F]
    module
  simp only [costs,vecs,apply9,mag,Cones.segment,Fan.actual,
    disp_ab,disp_ac,disp_ae,disp_bc,disp_bd,disp_be,disp_cd,disp_ce,disp_de,← dist_eq_norm]
  rw [dist_comm b a,dist_comm d c]

end Opt
end Pentagon
end

noncomputable section
open OMA.S_wp_gilbert_pollak_conjecture
namespace Pentagon
open Quadrilateral
open Fan
open scoped Classical

namespace Opt
variable {P : Finset E} {L : ℝ} {a b c d e x y z : E}
variable (s : Opt P L a b c d e x y z)
include s

lemma ordered (ha : ray x a = -ray z y) (hb : ray x b = -ray z e)
    (hc : ray y c = -ray z x) (hd : ray y d = -ray z e)
    (hq : dist b x ≤ dist d y) : False := by
  obtain ⟨l,hn,hf⟩ := Fan.estimate s.frame
    (p:=dist a x) (r:=dist c y) (e:=dist e z) (h:=dist x z) (k:=dist y z)
    dist_nonneg dist_nonneg dist_nonneg hq dist_nonneg dist_nonneg dist_nonneg
  have hv : total (dist a x,dist b x,dist c y,dist d y,dist e z,dist x z,dist y z) = L := s.val
  unfold Fit at hf
  rw [s.diagram ha hb hc hd,hv] at hf
  exact (bill_gt (all_shapes s.bad s.pts) l).elim hn (not_lt_of_ge hf)

lemma aligned (ha : ray x a = -ray z y) (hb : ray x b = -ray z e)
    (hc : ray y c = -ray z x) (hd : ray y d = -ray z e) : False := by
  rcases le_total (dist b x) (dist d y) with h|h
  · exact s.ordered ha hb hc hd h
  · exact s.reverse.ordered hc hd ha hb h

lemma orient (ha : ray x a = -ray z y) (hb : ray x b = -ray z e) : False := by
  rcases s.reverse.ends with ⟨hc,hd⟩|⟨hc,hd⟩
  · exact s.aligned ha hb hc hd
  · exact s.tail.aligned ha hb hd hc

lemma impossible : False := by
  rcases s.ends with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact s.orient ha hb
  · exact s.exchange.orient hb ha

end Opt

/-- Five terminal comparison for any finite connected network in the plane. -/
theorem five (P : Finset E) (hp : P.card = 5) (Q : Finset E)
    (hs : P ⊆ Q) (T : SimpleGraph Q) (ht : T.Connected) :
    ∃ M : SimpleGraph P, M.IsTree ∧ Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T := by
  by_contra! hn
  have bad : Forbidden P (treeLength Q T) := by
    intro D hD
    obtain ⟨M,hM,hb⟩ := hD.finish (Finset.card_pos.mp (by omega))
    have hh := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg 3)
    linarith only [hn M hM,hh]
  obtain ⟨L,a,b,c,d,e,x,y,z,s⟩ := optimal (extract ht hs hp) bad
  exact s.impossible

end Pentagon
end

theorem OMA.solution : OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1.H3 := by
  intro P hp Q hs T ht
  exact Pentagon.five P hp Q hs T ht.connected

