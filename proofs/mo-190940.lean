import OMAStatements.S_mo_190940
import Mathlib

/-!
# Capturing cycles of the marked orbit

For the fixed-point overlay, a quadratic Schur identity converts the
two multiplier inequalities into a simple condition on the real part
of s. Compare the unit-disk estimate in @timlantin's MO 353110 proof.
We use an exact identity for general complex trace and determinant.

For all periods, the two-orbit linear recurrence carries differences
exactly. A compact family of tests on the unit ball certifies a strict
contraction, and the fixed point theorem gives convergence. Conversely
the derivative condition on the diagonal persists on a small ball.
The same compactness argument allows perturbations of the parameter.
Finally, compactness in parameter space proves eventual correctness
on a closed disk. To handle tangencies use smaller disks inside the
open pixel.
-/

namespace Capture
open Complex
open scoped ComplexConjugate
noncomputable section

lemma schur_id (u v : ℂ) :
    (1-normSq (u*v))^2 - normSq ((u+v)-u*v*conj (u+v)) =
      (1-normSq u)*(1-normSq v)*normSq (1-u*conj v) := by
  simp only [normSq_apply,sub_re,sub_im,add_re,add_im,mul_re,mul_im,conj_re,conj_im,one_re,one_im]
  ring

lemma schur (u v : ℂ) :
    (‖u‖ < 1 ∧ ‖v‖ < 1) ↔ normSq (u*v)<1 ∧
      normSq ((u+v)-u*v*conj (u+v)) < (1-normSq (u*v))^2 := by
  have small (z : ℂ) : ‖z‖ < 1 ↔ normSq z < 1 := by
    rw [normSq_eq_norm_sq]
    exact ⟨fun h => by nlinarith [norm_nonneg z],fun h => by nlinarith⟩
  rw [small,small]
  conv_rhs => rhs;rw [←sub_pos,schur_id]
  have n := normSq_nonneg u
  have m := normSq_nonneg v
  constructor
  · rintro ⟨a,b⟩
    have p : normSq (u*v) < 1 := by
      rw [normSq_mul]
      nlinarith
    have w : 0 < normSq (1-u*conj v) := by
      rw [normSq_pos,sub_ne_zero]
      intro h
      have k := congrArg normSq h
      rw [normSq_one,normSq_mul,normSq_conj,←normSq_mul] at k
      linarith
    exact ⟨p,mul_pos (mul_pos (sub_pos.mpr a) (sub_pos.mpr b)) w⟩
  rintro ⟨p,h⟩
  have e := pos_of_mul_pos_left h (normSq_nonneg _)
  rcases mul_pos_iff.mp e with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨by linarith,by linarith⟩
  rw [normSq_mul] at p
  nlinarith

end
end Capture

namespace Capture
open Complex
open scoped ComplexConjugate
noncomputable section

lemma fixed_test (a s u v : ℂ) (ha : s^2 = a)
    (e : (1+s)*(u+v)=1) (p : (1+s)*(u*v)=s) :
    (‖u‖ < 1 ∧ ‖v‖ < 1) ↔ 0 < s.re ∧ 0 < a.re+s.re := by
  let d := normSq (1+s)
  have dn : 0 < d := normSq_pos.mpr (left_ne_zero_of_mul_eq_one e)
  have A : d*(1-normSq (u*v)) = 1+2*s.re := by
    unfold d
    rw [mul_sub,mul_one,←normSq_mul,p]
    simp only [normSq_apply,add_re,add_im,one_re,one_im]
    ring
  have C : (1+s)*conj (1+s)*((u+v) - u*v*conj (u+v)) = conj (1+s)-s := by
    have ec := congrArg (starRingEnd ℂ) e
    rw [map_mul,map_one] at ec
    calc
      _ = (1+s)*(u+v)*conj (1+s)-(1+s)*(u*v)*(conj (1+s)*conj (u+v)) := by ring
      _ = _ := by rw [e,ec,p,mul_one,one_mul]
  have B := congrArg normSq C
  rw [normSq_mul,normSq_mul,normSq_conj,←sq] at B
  have b : d^2*normSq ((u+v)-u*v*conj (u+v)) = 1+4*s.im^2 := by
    rw [show d=normSq (1+s) from rfl,B]
    simp only [normSq_apply,sub_re,sub_im,conj_re,conj_im,add_re,add_im,one_re,one_im]
    ring
  rw [schur]
  have X : normSq (u*v) < 1 ↔ 0 < 1+2*s.re := by
    rw [←A,mul_pos_iff_of_pos_left dn,sub_pos]
  have r : a.re=s.re^2-s.im^2 := by rw [←ha,sq,mul_re];ring
  have Y : normSq ((u+v)-u*v*conj (u+v)) < (1-normSq (u*v))^2 ↔
      0 < a.re+s.re := by
    rw [←mul_lt_mul_iff_right₀ (pow_pos dn 2),b,←mul_pow,A,r]
    constructor <;> intro h <;> linarith
  rw [X,Y]
  constructor
  · rintro ⟨x,y⟩
    refine ⟨?_,y⟩
    by_contra! h
    nlinarith [sq_nonneg s.im]
  rintro ⟨x,y⟩
  exact ⟨by linarith,y⟩

lemma fixed_curve (a s : ℂ) (ha : s^2 = a) :
    0 < a.re + |s.re| ↔ 0 < a.re ∨ 4*a.re^3*(a.re-1) < a.im^2 := by
  by_cases h : 0 < a.re
  · exact iff_of_true (by linarith [abs_nonneg s.re]) (Or.inl h)
  have l := le_of_not_gt h
  have r : a.re=s.re^2-s.im^2 := by rw [←ha,sq,mul_re];ring
  have t : a.im=2*s.re*s.im := by rw [←ha,sq,mul_im];ring
  have k : a.im^2-4*a.re^3*(a.re-1) =
      4*(s.re^2-a.re^2)*(s.re^2+a.re^2-a.re) := by
    rw [t]
    linear_combination 4*s.re^2*r
  rw [or_iff_right h,←sub_pos (b:=4*a.re^3*(a.re-1)) (a:=a.im^2),k]
  have q : 0 < a.re + |s.re| ↔ 0 < s.re^2-a.re^2 := by
    constructor <;> intro z <;> nlinarith [sq_abs s.re,abs_nonneg s.re]
  rw [q]
  exact ⟨fun v => mul_pos (by linarith) (by nlinarith),
    fun v => by nlinarith [pos_of_mul_pos_left v (show 0 ≤ s.re^2+a.re^2-a.re by nlinarith)]⟩

end
end Capture

namespace Capture
open OMA.S_mo_190940 Set Metric Filter
open scoped Topology
noncomputable section

lemma fewer {a : ℂ} {x : State} {p : ℕ} (h : clear a (p+1) x) : clear a p x :=
  fun j hj => h j (by omega)

lemma step_diff (a : ℂ) (x y : State) (u : 1+x.2 ≠ 0) (v : 1+y.2 ≠ 0) :
    step a x y (x-y) = F a x - F a y := by
  apply Prod.ext
  · change ((x.1-y.1)-(a+y.1)/(1+y.2)*(x.2-y.2))/(1+x.2) =
      (a+x.1)/(1+x.2)-(a+y.1)/(1+y.2)
    field_simp
    ring
  rfl

lemma difference {a : ℂ} {x y : State} {p : ℕ} (hx : clear a p x) (hy : clear a p y) :
    linearPart a x y (x-y) p = (F a)^[p] x - (F a)^[p] y := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [linearPart,ih (fewer hx) (fewer hy),step_diff _ _ _ (hx p (by omega)) (hy p (by omega)),
      Function.iterate_succ_apply',Function.iterate_succ_apply']

lemma scale (a : ℂ) (x y v : State) (c : ℂ) (p : ℕ) :
    linearPart a x y (c • v) p = c • linearPart a x y v p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [linearPart,ih,linearPart]
    ext <;> simp only [step,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring

lemma short {a : ℂ} {x y : State} {p : ℕ} (hx : clear a p x) (hy : clear a p y)
    (s : shrinks a p x y) :
    dist ((F a)^[p] x) ((F a)^[p] y) ≤ 1/2 * dist x y := by
  by_cases h : x = y
  · simp [h]
  let d := ‖x-y‖
  have dp : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have n : ‖((d:ℂ)⁻¹)‖ = d⁻¹ := by rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp]
  have u : (d:ℂ)⁻¹ • (x-y) ∈ closedBall (0:State) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,n,inv_mul_cancel₀ dp.ne']
  have v := s _ u
  rw [scale,difference hx hy,norm_smul,n,inv_mul_lt_iff₀ dp,mul_comm d] at v
  rw [dist_eq_norm,dist_eq_norm]
  exact v.le

lemma caught {a : ℂ} {c : State} {n p : ℕ} {r : ℝ} (hp : 0 < p)
    (h : trap a n p c r) : a ∈ captured := by
  obtain ⟨hr,v,enter,e,w,u⟩ := h
  let f := (F a)^[p]
  let y := (F a)^[n] (mark a)
  let B := closedBall c r
  have cm : c ∈ B := mem_closedBall_self hr.le
  have ym : y ∈ B := mem_closedBall.mpr enter.le
  have invar : MapsTo f B B := by
    intro x hx
    have d : dist (f x) (f c) ≤ 1/2*dist x c := short (w _ hx) (w _ cm) (u x hx c cm)
    have m : dist (f c) c < r/4 := e
    rw [mem_closedBall]
    linarith [dist_triangle (f x) (f c) c, mem_closedBall.mp hx]
  have z : ContractingWith (1/2) (MapsTo.restrict f B B invar) := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro i j
    push_cast
    exact short (w _ i.property) (w _ j.property) (u _ i.property _ j.property)
  obtain ⟨b,bm,bf,lim,-⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete invar z ym (edist_ne_top _ _)
  refine ⟨n,p,hp,v,b,w _ bm,bf,u b bm b bm,?_,lim⟩
  intro i
  exact w _ (invar.iterate i ym)
end
end Capture

namespace Capture
open OMA.S_mo_190940 Set Metric Filter
open scoped Topology
noncomputable section
variable {Z : Type} [TopologicalSpace Z] {z : Z} {a : Z → ℂ} {x y v : Z → State}

lemma orbit (ha : ContinuousAt a z) (hx : ContinuousAt x z)
    (p : ℕ) (h : clear (a z) p (x z)) :
    ContinuousAt (fun i => (F (a i))^[p] (x i)) z ∧ ∀ᶠ i in 𝓝 z, clear (a i) p (x i) := by
  induction p with
  | zero => exact ⟨hx,Eventually.of_forall fun i j hj => by omega⟩
  | succ p ih =>
    obtain ⟨c,hh⟩ := ih (fewer h)
    have d := continuousAt_const (y:=(1:ℂ)) |>.add c.snd
    have nz := h p (by omega)
    constructor
    · simp only [Function.iterate_succ_apply',F]
      exact ((ha.add c.fst).div d nz).prodMk c.fst
    · filter_upwards [hh,d.eventually_ne nz] with i u w
      intro j hj
      by_cases e : j = p
      · subst j;exact w
      exact u j (by omega)

lemma moves (ha : ContinuousAt a z) (hx : ContinuousAt x z) (hy : ContinuousAt y z)
    (hv : ContinuousAt v z) (p : ℕ) (u : clear (a z) p (x z)) (w : clear (a z) p (y z)) :
    ContinuousAt (fun i => linearPart (a i) (x i) (y i) (v i) p) z := by
  induction p with
  | zero => exact hv
  | succ p ih =>
    have d := (orbit ha hx p (fewer u)).1
    have e := (orbit ha hy (p+1) w).1
    simp only [Function.iterate_succ_apply'] at e
    have c := ih (fewer u) (fewer w)
    simp only [linearPart,step]
    exact ((c.fst.sub (e.fst.mul c.snd)).div
      ((continuousAt_const (y:=(1:ℂ))).add d.snd) (u p (by omega))).prodMk c.fst

lemma tube {Y : Type} [TopologicalSpace Y] {A : Set Y} (compact : IsCompact A)
    {P : Z → Y → Prop} (h : ∀ y ∈ A, ∀ᶠ w : Z × Y in 𝓝 (z,y), P w.1 w.2) :
    ∀ᶠ b in 𝓝 z, ∀ y ∈ A, P b y := by
  let S := {w : Z × Y | P w.1 w.2}
  have q : ({z}:Set Z) ×ˢ A ⊆ interior S := by
    rintro ⟨a,y⟩ ⟨rfl,hy⟩
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨U,V,hU,_,u,v,b⟩ := generalized_tube_lemma isCompact_singleton compact isOpen_interior q
  filter_upwards [hU.mem_nhds (u rfl)] with a ha
  exact fun y hy => show (a,y) ∈ S from interior_subset (b (show (a,y) ∈ U ×ˢ V from ⟨ha,v hy⟩))

lemma opens (ha : ContinuousAt a z) (hx : ContinuousAt x z) (hy : ContinuousAt y z)
    {p : ℕ} (u : clear (a z) p (x z)) (w : clear (a z) p (y z))
    (s : shrinks (a z) p (x z) (y z)) :
    ∀ᶠ i in 𝓝 z, shrinks (a i) p (x i) (y i) := by
  apply tube (P:=fun i v => ‖linearPart (a i) (x i) (y i) v p‖ < 1/2)
    (isCompact_closedBall (0:State) 1)
  intro v hv
  have c := moves (z:=(z,v)) (ha.comp continuousAt_fst) (hx.comp continuousAt_fst)
    (hy.comp continuousAt_fst) continuousAt_snd p u w
  exact c.norm.eventually (gt_mem_nhds (s v hv))

end
end Capture

namespace Capture
open OMA.S_mo_190940 Set Metric Filter
open scoped Topology
noncomputable section

lemma nested : Monotone paint := by
  rintro m n h a ⟨i,hi,p,hp,w,t⟩
  exact ⟨i,hi.trans h,p,hp.trans h,w,t⟩

lemma shiftable {a : ℂ} {n p : ℕ} {c : State} {r : ℝ} (h : trap a n p c r) :
    ∀ᶠ b in 𝓝 a, trap b n p c r := by
  obtain ⟨hr,hn,enter,center,hp,u⟩ := h
  have ce := hp c (mem_closedBall_self hr.le)
  have ma : ContinuousAt mark a := continuousAt_id.neg.prodMk continuousAt_const
  obtain ⟨co,cd⟩ := orbit continuousAt_id ma n hn
  have cp := (orbit (a:=id) (x:=fun _ => c) (z:=a) continuousAt_id continuousAt_const p ce).1
  let B := closedBall c r
  have both : ∀ᶠ b in 𝓝 a, ∀ t ∈ B ×ˢ B, clear b p t.1 ∧ shrinks b p t.1 t.2 := by
    apply tube (P:=fun b t => clear b p t.1 ∧ shrinks b p t.1 t.2)
      ((isCompact_closedBall c r).prod (isCompact_closedBall c r))
    intro t ht
    have h1 := hp t.1 ht.1
    have h2 := hp t.2 ht.2
    exact ((orbit (z:=(a,t)) continuousAt_fst continuousAt_snd.fst p h1).2).and
      (opens (z:=(a,t)) continuousAt_fst continuousAt_snd.fst continuousAt_snd.snd h1 h2
        (u _ ht.1 _ ht.2))
  have ea := co.eventually (isOpen_ball.mem_nhds (show (F a)^[n] (mark a) ∈ ball c r from enter))
  have eb := cp.eventually (isOpen_ball.mem_nhds (show (F a)^[p] c ∈ ball c (r/4) from center))
  filter_upwards [cd,ea,eb,both] with b v w z d
  exact ⟨hr,v,w,z,fun x hx => (d (x,x) ⟨hx,hx⟩).1,
    fun x hx y hy => (d (x,y) ⟨hx,hy⟩).2⟩

lemma opened (N : ℕ) : IsOpen (paint N) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨n,hn,p,hp,q,c,r,h⟩
  filter_upwards [shiftable h] with b t
  exact ⟨n,hn,p,hp,q,c,r,t⟩

lemma segment {a : ℂ} {x : State} {n p : ℕ} (h : clear a n x)
    (h' : clear a p ((F a)^[n] x)) : clear a (p+n) x := by
  intro j hj
  by_cases e : j < n
  · exact h j e
  rw [show j = j-n+n by omega,Function.iterate_add_apply]
  exact h' (j-n) (by omega)

lemma reaches {a : ℂ} {x : State} {n p : ℕ} (hn : clear a n x)
    (e : ∀ i, clear a p (((F a)^[p])^[i] ((F a)^[n] x))) (i : ℕ) :
    clear a (p*i+n) x := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm (p*i),Nat.add_assoc]
    apply segment ih
    rw [Function.iterate_add_apply,Function.iterate_mul]
    exact e _

lemma exact_set : (⋃ N, paint N) = captured := by
  ext a
  constructor
  · intro x
    obtain ⟨_,n,_,p,_,hp,c,r,h⟩ := mem_iUnion.mp x
    exact caught hp h
  rintro ⟨n,p,hp,hn,c,hc,fix,s,ok,lim⟩
  have k : ∀ᶠ z : State × State in 𝓝 (c,c), clear a p z.1 ∧ shrinks a p z.1 z.2 := by
    exact ((orbit (z:=(c,c)) (a:=fun _ => a) continuousAt_const continuousAt_fst p hc).2).and
      (opens (z:=(c,c)) (a:=fun _ => a) continuousAt_const continuousAt_fst continuousAt_snd hc hc s)
  obtain ⟨r,hr,v⟩ := Metric.nhds_basis_closedBall.mem_iff.mp k
  have box (x : State) (hx : x ∈ closedBall c r) (y : State) (hy : y ∈ closedBall c r) :=
    v (show (x,y) ∈ closedBall (c,c) r by
      rw [mem_closedBall,Prod.dist_eq];exact max_le hx hy)
  obtain ⟨i,hi⟩ := (lim.eventually (ball_mem_nhds c hr)).exists
  refine mem_iUnion.mpr ⟨max (p*i+n) p,p*i+n,le_max_left _ _,p,le_max_right _ _,hp,c,r,
    hr,reaches hn ok i,?_,?_,fun x hx => (box x hx x hx).1,
    fun x hx y hy => (box x hx y hy).2⟩
  · rw [Function.iterate_add_apply,Function.iterate_mul]
    exact hi
  rw [fix,dist_self]
  positivity
end
end Capture

namespace Capture
open OMA.S_mo_190940 Set Metric Filter
open scoped Topology
noncomputable section

lemma settles (x : ℂ) (r : ℝ) :
    ∀ᶠ N in atTop, mixed (paint N) x r ↔ mixed captured x r := by
  let B := closedBall x r
  have inc (N : ℕ) : paint N ⊆ captured := by
    rw [←exact_set]
    exact subset_iUnion paint N
  by_cases empty : ∃ z ∈ B, z ∈ captured
  · obtain ⟨z,b,c⟩ := empty
    rw [← exact_set] at c
    obtain ⟨i,u⟩ := mem_iUnion.mp c
    by_cases all : B ⊆ captured
    · rw [←exact_set] at all
      have dir : Directed (fun A C => A ⊆ C) paint :=
        fun a b => ⟨max a b,nested (le_max_left _ _),nested (le_max_right _ _)⟩
      obtain ⟨j,t⟩ := (isCompact_closedBall x r).elim_directed_cover paint opened all dir
      filter_upwards [eventually_ge_atTop j] with k hk
      constructor
      · rintro ⟨_,w,hw,v⟩
        exact (v (nested hk (t hw))).elim
      rintro ⟨_,w,hw,v⟩
      exact (v (inc j (t hw))).elim
    obtain ⟨w,hw,v⟩ := Set.not_subset.mp all
    filter_upwards [eventually_ge_atTop i] with k hk
    exact iff_of_true ⟨⟨z,b,nested hk u⟩,w,hw,fun a => v (inc k a)⟩
      ⟨⟨z,b,inc i u⟩,w,hw,v⟩
  exact Eventually.of_forall fun k => iff_of_false
    (fun h => by obtain ⟨z,b,p⟩ := h.1; exact empty ⟨z,b,inc k p⟩)
    (fun h => empty h.1)

lemma two_colors (S : Set ℂ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    (ball x r ∩ frontier S).Nonempty ↔ ∃ s : ℝ, 0 < s ∧ s < r ∧ mixed S x s := by
  rw [frontier_eq_closure_inter_closure]
  constructor
  · rintro ⟨z,h,a,b⟩
    obtain ⟨s,u,v⟩ := exists_between (mem_ball.mp h)
    have e := sub_pos.mpr u
    obtain ⟨y,hy,dy⟩ := Metric.mem_closure_iff.mp a (s-dist z x) e
    obtain ⟨w,hw,dw⟩ := Metric.mem_closure_iff.mp b (s-dist z x) e
    rw [dist_comm] at dy dw
    refine ⟨s,dist_nonneg.trans_lt u,v,⟨y,mem_closedBall.mpr ?_,hy⟩,w,mem_closedBall.mpr ?_,hw⟩
    · linarith [dist_triangle y z x]
    · linarith [dist_triangle w z x]
  rintro ⟨s,_,v,⟨y,hy,ay⟩,w,hw,aw⟩
  by_contra bad
  have h : ball x r ⊆ (closure S)ᶜ ∪ (closure Sᶜ)ᶜ := by
    intro z hz
    by_cases a : z ∈ closure S
    · exact Or.inr fun b => bad ⟨z,hz,a,b⟩
    exact Or.inl a
  have d : Disjoint (closure S)ᶜ (closure Sᶜ)ᶜ := by
    rw [Set.disjoint_left]
    exact fun z a b => b (subset_closure (show z ∈ Sᶜ from fun p => a (subset_closure p)))
  rcases (isConnected_ball hr).2.subset_or_subset isClosed_closure.isOpen_compl
    isClosed_closure.isOpen_compl d h with l|l
  · exact l (closedBall_subset_ball v hy) (subset_closure ay)
  exact l (closedBall_subset_ball v hw) (subset_closure (show w ∈ Sᶜ from aw))

end
end Capture
open OMA.S_mo_190940 Set Metric Filter Capture
theorem OMA.solution : type_of% @OMA.S_mo_190940.main := by
  refine ⟨fun a => by simp [F,mark],fixed_test,fixed_curve,nested,opened,exact_set,?_⟩
  intro x r hr
  refine ⟨settles x r,?_⟩
  rw [two_colors _ _ hr]
  constructor
  · rintro ⟨s,h,u,v⟩
    exact ⟨s,h,u,(settles x s).mono fun _ g => g.mpr v⟩
  rintro ⟨s,h,u,v⟩
  obtain ⟨N,e,b⟩ := ((settles x s).and v).exists
  exact ⟨s,h,u,e.mp b⟩
