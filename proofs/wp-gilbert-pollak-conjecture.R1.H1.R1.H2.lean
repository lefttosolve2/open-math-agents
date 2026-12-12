import OMAReductions.R_wp_gilbert_pollak_conjecture_R1_H1_R1

-- Credit: @thehalvo

/-
# The four terminal case of the Gilbert Pollak conjecture

H. O. Pollak proved the four point case in 1978. See also R. S. Booth,
Analytic Formulas for Full Steiner Trees, Theorem 3 (1991).

Here the geometric estimate is a finite convexity argument. No
assumptions about Steiner configurations are needed as inputs.

* Connect two terminals, then attach each remaining one by a path
  stopping at the first intersection. This gives five lengths with
  total no larger than that of the given connected graph.
* Minimize over junction locations and terminal orderings. A variation
  bounds the norm of the sum of the outward unit directions. This
  settles terminal junctions by a three point estimate and excludes
  coincident free junctions by a sum of inner products.
* In the plane the Gram determinant identifies the directions at the
  second junction. After relabeling, the five lengths give a linear
  formula for every displacement between terminals.
* Order the pendant lengths and divide the resulting six cones into
  26 cones. In each one a fixed pair of terminal trees works on average.
  Their costs are subadditive and positively homogeneous, so it suffices
  to check the generators. There are only 17 distinct generators. All
  numerical certificates are integer inequalities checked in Lean.

The proof uses the walk and dart estimates from the imported reduction
by @dzako. Theorem Quadrilateral.four also allows networks with cycles.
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

lemma dovetail (p : T.Walk a b) (q : T.Walk c x) (r : T.Walk d y)
    (hp : p.edges.Nodup) (hq : q.edges.Nodup) (hr : r.edges.Nodup)
    (hqp : q.edges.Disjoint p.edges) (hrp : r.edges.Disjoint p.edges)
    (hrq : r.edges.Disjoint q.edges) :
    walkCost p + walkCost q + walkCost r ≤ treeLength Q T := by
  have hnd : ((p.darts ++ q.darts ++ r.darts).map Dart.edge).Nodup := by
    rw [List.map_append,List.map_append]
    change (p.edges ++ q.edges ++ r.edges).Nodup
    rw [List.nodup_append',List.nodup_append']
    exact ⟨⟨hp,hq,hqp.symm⟩,hr,by
      intro e he h
      rcases List.mem_append.mp he with hh|hh
      · exact hrp h hh
      · exact hrq h hh⟩
  simpa only [List.map_append,List.sum_append,walkCost] using
    sum_darts_le_treeLength Q T _ hnd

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

lemma via_two (p : T.Walk a b) (h : x ∈ p.support) (k : y ∈ p.support) :
    dist a.val y.val + dist y.val x.val + dist x.val b.val ≤ walkCost p ∨
    dist a.val x.val + dist x.val y.val + dist y.val b.val ≤ walkCost p := by
  classical
  rw [← p.take_spec h,Walk.mem_support_append_iff] at k
  rw [← split_walk p h]
  rcases k with ky|ky
  · exact .inl (add_le_add (via_one _ ky) (endpoint _))
  · right
    rw [add_assoc]
    exact add_le_add (endpoint _) (via_one _ ky)

theorem compress (hT : T.Connected) (a b c d : Q) :
    Network a b c d (treeLength Q T) ∨ Network a d b c (treeLength Q T) ∨
      Network b d a c (treeLength Q T) := by
  classical
  obtain ⟨p,hp⟩ := hT.exists_isPath a b
  obtain ⟨x,hx,q,hq,havoid⟩ := first_meeting hT c p.support.toFinset
    ⟨a,List.mem_toFinset.mpr p.start_mem_support⟩
  have h1 : x ∈ p.support := List.mem_toFinset.mp hx
  obtain ⟨y,hy,r,hr,haway⟩ := first_meeting hT d (p.support.toFinset ∪ q.support.toFinset)
    ⟨x,Finset.mem_union_left _ hx⟩
  have H := dovetail p q r hp.isTrail.edges_nodup hq hr
    (havoid a b p fun _ h => List.mem_toFinset.mpr h)
    (haway a b p fun _ h => Finset.mem_union_left _ (List.mem_toFinset.mpr h))
    (haway c x q fun _ h => Finset.mem_union_right _ (List.mem_toFinset.mpr h))
  have rd := endpoint r
  rcases Finset.mem_union.mp hy with hy|hy
  · have qc := endpoint q
    rcases via_two p h1 (List.mem_toFinset.mp hy) with ht|ht
    · refine .inr (.inl ⟨y.val,x.val,?_⟩)
      unfold length
      rw [dist_comm b.val x.val]
      linarith only [qc,rd,ht,H]
    · refine .inr (.inr ⟨y.val,x.val,?_⟩)
      unfold length
      rw [dist_comm b.val y.val,dist_comm y.val x.val]
      linarith only [qc,rd,ht,H]
  · refine .inl ⟨x.val,y.val,?_⟩
    unfold length
    rw [dist_comm b.val x.val,dist_comm x.val y.val]
    linarith only [via_one p h1,via_one q (List.mem_toFinset.mp hy),rd,H]

end
end Quadrilateral
end

noncomputable section
open OMA.S_wp_gilbert_pollak_conjecture
open SimpleGraph (edge edge_adj sup_adj connected_iff_exists_forall_reachable)
open scoped Classical

namespace Quadrilateral

variable {P : Finset E} {L : ℝ} {a b c d : E}

def Forbidden (P : Finset E) (L : ℝ) : Prop :=
  ∀ M : SimpleGraph P, M.IsTree → 2*L < Real.sqrt 3 * treeLength P M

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

lemma Forbidden.three (bad : Forbidden P L) (x y z t : P)
    (hcover : ∀ v : P, v = x ∨ v = y ∨ v = z ∨ v = t)
    (u v : P) (hu : u = x ∨ u = y) (hv : v = x ∨ v = y ∨ v = z) :
    2 * L < Real.sqrt 3 * (dist x.val y.val + dist u.val z.val + dist v.val t.val) := by
  let G := edge x y ⊔ edge u z ⊔ edge v t
  have hy : G.Reachable x y := reach_edge (le_sup_left.trans le_sup_left)
  have hz : G.Reachable x z := by
    have hr : G.Reachable u z := reach_edge (le_sup_right.trans le_sup_left)
    rcases hu with rfl|rfl
    · exact hr
    · exact hy.trans hr
  have ht : G.Reachable x t := by
    have hr : G.Reachable v t := reach_edge le_sup_right
    rcases hv with rfl|rfl|rfl
    · exact hr
    · exact hy.trans hr
    · exact hz.trans hr
  have hc : G.Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨x,fun w => ?_⟩
    rcases hcover w with rfl|rfl|rfl|rfl
    · exact .rfl
    · exact hy
    · exact hz
    · exact ht
  obtain ⟨M,hm,hmt⟩ := hc.exists_isTree_le
  refine (bad M hmt).trans_le (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (length_mono M G hm).trans <| (length_union _ _).trans <|
    add_le_add ((length_union _ _).trans (add_le_add (length_edge x y) (length_edge u z)))
      (length_edge v t)

lemma Forbidden.both (bad : Forbidden P L) (h : P = {a,b,c,d}) :
    2 * L < Real.sqrt 3 * (dist a b + dist b c + dist c d) ∧
    2 * L < Real.sqrt 3 * (dist a b + dist a c + dist a d) := by
  let x : P := ⟨a,by rw [h]; simp⟩
  let y : P := ⟨b,by rw [h]; simp⟩
  let z : P := ⟨c,by rw [h]; simp⟩
  let t : P := ⟨d,by rw [h]; simp⟩
  have hc : ∀ v : P, v = x ∨ v = y ∨ v = z ∨ v = t := by
    intro v
    have hv : v.val ∈ ({a,b,c,d} : Finset E) :=
      (congrArg (fun S : Finset E => v.val ∈ S) h).mp v.property
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    simpa only [Subtype.ext_iff,x,y,z,t] using hv
  exact ⟨bad.three x y z t hc y z (.inr rfl) (.inr (.inr rfl)),
    bad.three x y z t hc x x (.inl rfl) (.inl rfl)⟩

lemma Forbidden.path (bad : Forbidden P L) (h : P = {a,b,c,d}) :
    2 * L < Real.sqrt 3 * (dist a b + dist b c + dist c d) := (bad.both h).1

lemma Forbidden.star (bad : Forbidden P L) (h : P = {a,b,c,d}) :
    2 * L < Real.sqrt 3 * (dist a b + dist a c + dist a d) := (bad.both h).2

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

open OMA.S_wp_gilbert_pollak_conjecture

namespace Quadrilateral

lemma compare_network {P : Finset E} {a b c d : E} {L : ℝ}
    (hp : P = {a,b,c,d}) (h : Network a b c d L) :
    ∃ M : SimpleGraph P, M.IsTree ∧ Real.sqrt 3 / 2 * treeLength P M ≤ L := by
  obtain ⟨i,j,k,l,x,y,hm,hmin,hl⟩ := optimize hp h
  by_contra! hn
  have hf : Forbidden P (length i j k l x y) := by
    intro M hM
    linarith only [hn M hM,hl]
  have hs : Opt P (length i j k l x y) i j k l x y := ⟨hm,rfl,hmin,hf⟩
  exact hs.impossible

/-- The comparison holds for every connected network on a finite superset. -/
theorem four (P : Finset E) (hp : P.card = 4) (Q : Finset E)
    (hs : P ⊆ Q) (T : SimpleGraph Q) (ht : T.Connected) :
    ∃ M : SimpleGraph P, M.IsTree ∧ Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T := by
  obtain ⟨a,b,c,d,_,_,_,_,_,_,h⟩ := Finset.card_eq_four.mp hp
  have ha : a ∈ Q := hs (by rw [h];simp)
  have hb : b ∈ Q := hs (by rw [h];simp)
  have hc : c ∈ Q := hs (by rw [h];simp)
  have hd : d ∈ Q := hs (by rw [h];simp)
  rcases compress ht ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ with H|H|H
  · exact compare_network h H
  · apply compare_network _ H
    change P = {a,d,b,c}
    rw [h]
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · apply compare_network _ H
    change P = {b,d,a,c}
    rw [h]
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

end Quadrilateral

theorem OMA.solution : OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1.H2 := by
  intro P hp Q hs T ht
  exact Quadrilateral.four P hp Q hs T ht.connected

