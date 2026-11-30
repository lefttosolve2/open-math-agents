import OMAStatements.S_mo_448544
/- MathOverflow 448544, statement by @max-otc. The convex disproof follows the self-contraction route of A. Böhm and A. Daniilidis, cited by the MO answer. Lean implementation by Hermes for my-other-github-account; Apache-2.0. -/
open scoped RealInnerProductSpace BigOperators
namespace Path448544
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- At the first point of a self-contracted triple the future rays make an acute angle. -/
theorem rays (a b c : E) (h : dist b c ≤ dist a c) :
    ‖b-a‖^2 ≤ 2 * inner ℝ (b-a) (c-a) := by
  rw [dist_eq_norm, dist_comm a c, dist_eq_norm] at h
  have he : (b-a)-(c-a) = b-c := by abel
  have hh := norm_sub_sq_real (b-a) (c-a)
  rw [he] at hh
  nlinarith [sq_le_sq' (by linarith [norm_nonneg (b-c),norm_nonneg (c-a)]) h]
/-- Every future point is at least half the current step away. -/
theorem halfstep (a b c : E) (h : dist b c ≤ dist a c) : dist a b ≤ 2 * dist a c := by
  have := dist_triangle a c b
  rw [dist_comm c b] at this
  linarith
/-- A family of valid support gains pays for all steps by telescoping. -/
theorem pay {ι : Type*} [Fintype ι] (p : ℕ → ι → ℝ) (l : ℕ → ℝ) (c : ℝ)
    (mono : ∀ k i, p k i ≤ p (k+1) i)
    (gain : ∀ k, ∃ i, c*l k ≤ p (k+1) i - p k i) (N : ℕ) :
    c * ∑ k ∈ Finset.range N, l k ≤ ∑ i, (p N i - p 0 i) := by
  classical
  induction N with
  | zero => simp
  | succ k ih =>
    obtain ⟨i,hi⟩ := gain k
    have h := Finset.single_le_sum (f := fun j => p (k+1) j - p k j)
      (fun j _ => sub_nonneg.mpr (mono k j)) (Finset.mem_univ i)
    rw [Finset.sum_range_succ, mul_add]
    calc
      _ ≤ (∑ j, (p k j - p 0 j)) + ∑ j, (p (k+1) j - p k j) := add_le_add ih (hi.trans h)
      _ = _ := by rw [← Finset.sum_add_distrib]; congr 1; ext j; ring

open Metric Set
variable [FiniteDimensional ℝ E]
/-- A fixed finite family of directions separates every acute family of unit vectors. -/
theorem netSep : ∃ T : Finset E, (0:E) ∈ T ∧ ∀ S : Set E,
    (∀ x ∈ S, ‖x‖ = 1) → (∀ x ∈ S, ∀ y ∈ S, 0 ≤ inner ℝ x y) →
    ∃ v ∈ T, ∀ x ∈ S, 1/4 ≤ inner ℝ v x := by
  classical
  obtain ⟨A, _, hA, hcov⟩ := (isCompact_closedBall (0:E) 1).finite_cover_balls (by norm_num : (0:ℝ)<1/4)
  let F := hA.toFinset
  obtain ⟨B, _, hB, hnet⟩ := (isCompact_closedBall (0:E) (F.card:ℝ)).finite_cover_balls (by norm_num : (0:ℝ)<1/4)
  refine ⟨insert 0 hB.toFinset, Finset.mem_insert_self .., ?_⟩
  intro S unit acute
  let r (a:E) := if h : ∃ x ∈ S, dist x a < 1/4 then Classical.choose h else 0
  have spec (a:E) (h : ∃ x ∈ S, dist x a < 1/4) : r a ∈ S ∧ dist (r a) a < 1/4 := by
    simpa only [r,dif_pos h] using Classical.choose_spec h
  have rnorm (a:E) : ‖r a‖ ≤ 1 := by
    by_cases h : ∃ x ∈ S, dist x a < 1/4
    · exact (unit _ (spec a h).1).le
    · simp only [r,dif_neg h]; simp
  let w := ∑ a ∈ F, r a
  have wn : ‖w‖ ≤ (F.card:ℝ) := calc
    _ ≤ ∑ a ∈ F, ‖r a‖ := norm_sum_le ..
    _ ≤ ∑ _a ∈ F, (1:ℝ) := Finset.sum_le_sum fun i _ => rnorm i
    _ = _ := by simp
  have hc := hnet (show w ∈ closedBall 0 (F.card:ℝ) by simpa using wn)
  simp only [mem_iUnion, mem_ball] at hc
  obtain ⟨v,hv,hd⟩ := hc
  refine ⟨v,Finset.mem_insert_of_mem (hB.mem_toFinset.mpr hv),?_⟩
  intro x hx
  have ux := unit x hx
  have hc := hcov (show x ∈ closedBall 0 1 by simpa using ux.le)
  simp only [mem_iUnion, mem_ball] at hc
  obtain ⟨a,ha,hdx⟩ := hc
  have hr := spec a ⟨x,hx,hdx⟩
  have close : ‖r a - x‖ < 1/2 := by
    rw [← dist_eq_norm]; linarith [dist_triangle (r a) a x, dist_comm a x, hr.2]
  have good : 1/2 ≤ inner ℝ (r a) x := by
    have := norm_sub_sq_real (r a) x
    rw [unit _ hr.1, ux] at this
    nlinarith [sq_nonneg (‖r a-x‖ - 1/2),mul_self_lt_mul_self (norm_nonneg _) close]
  have nonneg (b:E) : 0 ≤ inner ℝ (r b) x := by
    by_cases h : ∃ y ∈ S, dist y b < 1/4
    · exact acute _ (spec b h).1 _ hx
    · simp only [r,dif_neg h]; simp
  have tot : 1/2 ≤ inner ℝ w x := by
    dsimp [w]; rw [sum_inner]
    exact good.trans (Finset.single_le_sum (fun b _ => nonneg b) (hA.mem_toFinset.mpr ha))
  have e := real_inner_le_norm (w-v) x
  rw [inner_sub_left, ux, mul_one, ← dist_eq_norm] at e
  linarith

open NormedSpace
/-- Each step has a direction which pays for its length against every later point. -/
theorem stepSep : ∃ T : Finset E, (0:E) ∈ T ∧ ∀ (x : ℕ → E),
    (∀ i j k, i ≤ j → j ≤ k → dist (x j) (x k) ≤ dist (x i) (x k)) →
    ∀ i, ∃ v ∈ T, ∀ j, i < j → dist (x i) (x (i+1))/8 ≤ inner ℝ v (x j - x i) := by
  obtain ⟨T,h0,hs⟩ := netSep (E:=E)
  refine ⟨T,h0,?_⟩
  intro x sc i
  by_cases eq : x i = x (i+1)
  · exact ⟨0,h0,fun j _ => by simp [eq]⟩
  let S : Set E := {y | ∃ j, i < j ∧ y = normalize (x j - x i)}
  have half (j) (hj : i < j) := halfstep _ _ _ (sc i (i+1) j (by omega) hj)
  have ne (j) (hj : i < j) : x j - x i ≠ 0 := by
    intro h; have := half j hj; rw [sub_eq_zero.mp h, dist_self] at this
    linarith [dist_pos.mpr eq]
  have unit : ∀ y ∈ S, ‖y‖=1 := by
    rintro _ ⟨j,hj,rfl⟩; exact norm_normalize (ne j hj)
  have ac (j k) (hj : i < j) (hjk : j ≤ k) : 0 ≤ inner ℝ (x j-x i) (x k-x i) := by
    linarith [rays _ _ _ (sc i j k hj.le hjk),sq_nonneg ‖x j-x i‖]
  obtain ⟨w,hw,hsep⟩ := hs S unit (by
    rintro _ ⟨j,hj,rfl⟩ _ ⟨k,hk,rfl⟩
    simp only [NormedSpace.normalize,real_inner_smul_left,real_inner_smul_right]
    apply mul_nonneg (by positivity); apply mul_nonneg (by positivity)
    rcases le_total j k with h|h
    · exact ac j k hj h
    · rw [real_inner_comm]; exact ac k j hk h)
  refine ⟨w,hw,?_⟩
  intro j hj
  have hh := mul_le_mul_of_nonneg_left (hsep _ ⟨j,hj,rfl⟩) (norm_nonneg (x j-x i))
  rw [← real_inner_smul_right, norm_smul_normalize] at hh
  have h := half j hj; rw [dist_comm (x i) (x j),dist_eq_norm (x j)] at h
  linarith

/-- Uniform rectifiability for self-contracted sequences in a common ball. -/
theorem lengthBound (R : ℝ) : ∃ C : ℝ, ∀ (x : ℕ → E), (∀ k, ‖x k‖ ≤ R) →
    (∀ i j k, i ≤ j → j ≤ k → dist (x j) (x k) ≤ dist (x i) (x k)) →
    ∀ N, ∑ k ∈ Finset.range N, dist (x k) (x (k+1)) ≤ C := by
  classical
  obtain ⟨T,_,sep⟩ := stepSep (E:=E)
  refine ⟨8 * ∑ v : T, (2*‖(v:E)‖*R),?_⟩
  intro x bd sc N
  let f (v:T) (j:ℕ) := inner ℝ (v:E) (x j)
  let p (k:ℕ) (v:T) := ⨅ m : ℕ, f v (k+m)
  have bound (v:T) (k:ℕ) : |f v k| ≤ ‖(v:E)‖*R :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (bd k) (norm_nonneg _))
  have bdd (v:T) (k:ℕ) : BddBelow (Set.range (fun m : ℕ => f v (k+m))) := by
    refine ⟨-(‖(v:E)‖*R),?_⟩; rintro _ ⟨m,rfl⟩; exact (abs_le.mp (bound ..)).1
  have low (k:ℕ) (v:T) (m:ℕ) : p k v ≤ f v (k+m) := ciInf_le (bdd v k) m
  have base (k:ℕ) (v:T) : p k v ≤ f v k := by simpa using low k v 0
  have mono (k:ℕ) (v:T) : p k v ≤ p (k+1) v := by
    apply le_ciInf; intro m; simpa [Nat.add_assoc,Nat.add_comm 1 m] using low k v (m+1)
  have gain (k:ℕ) : ∃ v:T, (1/8:ℝ)*dist (x k) (x (k+1)) ≤ p (k+1) v - p k v := by
    obtain ⟨v,hv,h⟩ := sep x sc k
    let q : T := ⟨v,hv⟩
    refine ⟨q,?_⟩; apply le_sub_iff_add_le.mpr; apply le_ciInf; intro m
    have := h (k+1+m) (by omega)
    rw [inner_sub_right] at this
    have hb := base k q; change p k q ≤ inner ℝ v (x k) at hb
    change _ ≤ inner ℝ v (x (k+1+m)); linarith
  have hp := pay p (fun k => dist (x k) (x (k+1))) _ mono gain N
  have ub : ∑ v:T, (p N v-p 0 v) ≤ ∑ v:T, (2*‖(v:E)‖*R) := by
    apply Finset.sum_le_sum; intro v _
    have lo : -(‖(v:E)‖*R) ≤ p 0 v := le_ciInf fun m => (abs_le.mp (bound v (0+m))).1
    linarith [(base N v).trans (abs_le.mp (bound v N)).2]
  linarith

end Path448544


open scoped RealInnerProductSpace
open Set Metric
namespace Path448544
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
theorem support {f : E → ℝ} (cv : ConvexOn ℝ univ f) (df : Differentiable ℝ f) (x y:E) :
    inner ℝ (gradient f x) (y-x) ≤ f y - f x := by
  let g := AffineMap.lineMap (k:=ℝ) x y
  have c : ConvexOn ℝ univ (f ∘ g) := cv.comp_affineMap g
  have hd := (df (g 0)).hasFDerivAt.comp_hasDerivAt (x:=0) (AffineMap.hasDerivAt_lineMap (a:=x) (b:=y))
  have := c.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  simpa [g,slope,inner_gradient_left,Function.comp_def] using this

theorem descend {f : E → ℝ} (cv : ConvexOn ℝ univ f) (df : Differentiable ℝ f) (x:E) {t:ℝ} (ht:0≤t)
    (y:E) (hy : y = x-t • gradient f x)
    (h : ‖gradient f x-gradient f y‖ ≤ ‖gradient f x‖/2) :
    t*‖gradient f x‖^2/2 ≤ f x-f y := by
  have hs := support cv df y x
  have he : x-y = t • gradient f x := by rw [hy]; abel
  rw [he,real_inner_smul_right] at hs
  have hi := real_inner_le_norm (gradient f x-gradient f y) (gradient f x)
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hi
  have hc := mul_le_mul_of_nonneg_right h (norm_nonneg (gradient f x))
  have hh : ‖gradient f x‖^2/2 ≤ inner ℝ (gradient f y) (gradient f x) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hh ht]

theorem closer {f : E → ℝ} (cv : ConvexOn ℝ univ f) (df : Differentiable ℝ f) (x y z:E) {t:ℝ} (ht:0≤t)
    (hy : y = x-t • gradient f x) (h : t*‖gradient f x‖^2/2 ≤ f x-f y) (hz : f z ≤ f y) :
    dist y z ≤ dist x z := by
  have hs := support cv df x z
  have he : y-z = (x-z)-t • gradient f x := by rw [hy]; abel
  have hi : inner ℝ (x-z) (gradient f x) = -inner ℝ (gradient f x) (z-x) := by
    rw [real_inner_comm,← inner_neg_right]; congr 1; abel
  have sq := norm_sub_sq_real (x-z) (t • gradient f x)
  rw [← he,real_inner_smul_right,hi,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at sq
  have hb : t*‖gradient f x‖^2/2 ≤ -inner ℝ (gradient f x) (z-x) := by linarith
  rw [dist_eq_norm,dist_eq_norm]; nlinarith [mul_le_mul_of_nonneg_left hb ht,norm_nonneg (y-z),norm_nonneg (x-z)]

theorem halfLip {g:E → E} {K:NNReal} {S:Set E} (hk:LipschitzOnWith K g S) {x y:E} (hx:x∈S) (hy:y∈S)
    {t:ℝ} (ht:0≤t) (cap:t ≤ 1/(2*((K:ℝ)+1))) (step:y=x-t • g x) : ‖g x-g y‖ ≤ ‖g x‖/2 := by
  have H := hk.dist_le_mul x hx y hy
  have he : x-y = t • g x := by rw [step]; abel
  rw [dist_eq_norm,dist_eq_norm,he,norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at H
  have ct := (le_div_iff₀ (by positivity : 0<2*((K:ℝ)+1))).mp cap
  have : (K:ℝ)*t ≤ 1/2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right this (norm_nonneg (g x))]

end Path448544

namespace Mo448544
open Path448544 OMA.S_mo_448544

variable {n:ℕ} {f:EuclideanSpace ℝ (Fin n) → ℝ}
theorem minimum (cv : ConvexOn ℝ univ f) (df : Differentiable ℝ f) (ll : LocallyLipschitz (gradient f))
    (hb:Stmt1 f) : ∃ z, ∀ x, f z ≤ f x := by
  obtain ⟨A,hA,R,_,HB⟩ := hb 0
  let S := closedBall (0:EuclideanSpace ℝ (Fin n)) R
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R) ll.locallyLipschitzOn
  let t := min A (1/(2*((K:ℝ)+1)))
  have ht : 0<t := lt_min hA (by positivity)
  let F (x:EuclideanSpace ℝ (Fin n)) := x-t • gradient f x
  let x (k:ℕ) := F^[k] 0
  have step (k:ℕ) : x (k+1) = F (x k) := Function.iterate_succ_apply' ..
  have bound := HB x (fun _ => t) rfl ⟨fun _ => ⟨ht.le,min_le_left ..⟩,step⟩
  have sub : range x ⊆ S := by rintro _ ⟨k,rfl⟩; simpa [S] using bound k
  have cs : closure (range x) ⊆ S := closure_minimal sub isClosed_closedBall
  have compact := (isBounded_closedBall.subset sub).isCompact_closure
  obtain ⟨z,hz,m⟩ := compact.exists_isMinOn ⟨x 0,subset_closure (mem_range_self _)⟩ df.continuous.continuousOn
  have maps : MapsTo F (range x) (range x) := by rintro _ ⟨k,rfl⟩; exact ⟨k+1,step k⟩
  have hz' := maps.closure (show Continuous F by unfold F; exact continuous_id.sub (ll.continuous.const_smul t)) hz
  have de := descend cv df z ht.le (F z) rfl (halfLip hK (cs hz) (cs hz') ht.le (min_le_right ..) rfl)
  have mm : f z ≤ f (F z) := m hz'
  have gz : gradient f z = 0 := by
    by_contra hn
    have hp : 0 < t*‖gradient f z‖^2/2 := by have := norm_pos_iff.mpr hn; positivity
    linarith
  refine ⟨z,fun y => ?_⟩; have := support cv df z y; rw [gz,inner_zero_left] at this; linarith

theorem uniform (cv : ConvexOn ℝ univ f) (df : Differentiable ℝ f) (ll : LocallyLipschitz (gradient f))
    (hb:Stmt1 f) : Stmt3 f := by
  obtain ⟨z,minim⟩ := minimum cv df ll hb
  intro X HX
  obtain ⟨R,hR,hX⟩ := HX.subset_closedBall_lt 0 z
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall z (R+1)) ll.locallyLipschitzOn
  obtain ⟨M,hM,hm⟩ := ((isCompact_closedBall z R).image ll.continuous).isBounded.subset_closedBall_lt 0 0
  let A := min (1/(2*((K:ℝ)+1))) (1/(M+1))
  obtain ⟨C,hC⟩ := lengthBound (E:=EuclideanSpace ℝ (Fin n)) (R+‖z‖)
  refine ⟨A,lt_min (by positivity) (by positivity),max C 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),?_⟩
  intro x α hx H
  have run (k:ℕ) (hk:x k ∈ closedBall z R) : α k*‖gradient f (x k)‖^2/2 ≤ f (x k)-f (x (k+1)) := by
    have m := hm (mem_image_of_mem _ hk); rw [mem_closedBall,dist_zero_right] at m
    have ha := (H.1 k).1
    have cap := (H.1 k).2.trans (min_le_right ..)
    have slid : α k*‖gradient f (x k)‖ ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0<M+1)).mp cap
      nlinarith [mul_le_mul_of_nonneg_left m ha]
    have diststep : dist (x (k+1)) (x k) = α k * ‖gradient f (x k)‖ := by
      rw [dist_eq_norm,H.2 k]; simp [sub_sub_eq_add_sub,sub_eq_add_neg,add_assoc,add_left_comm,add_comm,norm_smul,Real.norm_eq_abs, abs_of_nonneg ha]
    have next : x (k+1) ∈ closedBall z (R+1) := by
      have hh := dist_triangle (x (k+1)) (x k) z; rw [mem_closedBall] at hk ⊢; linarith
    exact descend cv df _ ha _ (H.2 k) (halfLip hK (closedBall_subset_closedBall (by linarith) hk) next ha ((H.1 k).2.trans (min_le_left ..)) (H.2 k))
  have ball (k:ℕ) : x k ∈ closedBall z R := by
    induction k with
    | zero => exact hX hx
    | succ k ih => exact (closer cv df _ _ _ (H.1 k).1 (H.2 k) (run k ih) (minim _)).trans ih
  have down : Antitone (f ∘ x) := antitone_nat_of_succ_le fun k => by
    have := run k (ball k); have := (H.1 k).1; change f _ ≤ f _; nlinarith [mul_nonneg this (sq_nonneg ‖gradient f (x k)‖)]
  have sc (i j k:ℕ) (ij:i≤j) (jk:j≤k) : dist (x j) (x k) ≤ dist (x i) (x k) := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (closer cv df _ _ _ (H.1 j).1 (H.2 j) (run j (ball j)) (down jk)).trans (ih (by omega))
  have bd (k:ℕ) : ‖x k‖ ≤ R + ‖z‖ := by
    have := dist_triangle (x k) z 0; simp at this; have hk : dist (x k) z ≤ R := ball k; linarith
  intro N
  have h := hC x bd sc (N+1)
  simp_rw [← dist_eq_norm,dist_comm (x (_+1))] 
  apply le_trans _ ((h.trans (le_max_left ..)))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp at hk ⊢; omega
  · intro; intros; positivity

end Mo448544

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448544.main) := by
  rintro ⟨n,f,cv,df,ll,hb,hn⟩
  exact hn (Mo448544.uniform cv df ll hb)
