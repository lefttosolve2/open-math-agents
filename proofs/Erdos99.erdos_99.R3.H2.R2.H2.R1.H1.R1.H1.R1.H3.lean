import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1

/-
# A polynomial arc criterion for strict quadratic feasibility

A solution of Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.R1.H3.
Uses the formulation from the parent reduction, PR 266215.

If every nonnegative equilibrium stress gives a nonnegative quadratic
form and every fully stressed subsystem detects some infinitesimal motion,
one polynomial arc through zero makes all constraints strictly positive.
For m inequalities its degree is at most 2^(m+1)-2. Symmetry and continuity
of the forms are unnecessary.

Maintain a partial arc with positive leading coefficients off an active
set T, vanishing to order n on T. Every stress on T pairs nonnegatively
with the coefficient of order n, so weak affine feasibility supplies a
correction of degree n. If T never shrinks through order 2n, a homogeneous
alternative shows that T is fully stressed. Take a detected infinitesimal
motion and add it to the correction. Extend both choices through order
2n. Positivity and the parallelogram identity force their discrepancy of
order n to have zero energy, contradicting detection. Hence each block
of corrections removes a constraint and at most doubles n+1.
-/

/- A coordinate version of the Stiemke alternative and an inhomogeneous
weak alternative. No topological assumption on the unknown space. -/
namespace ArcStress
open Filter Finset Topology
variable {V E : Type} [AddCommGroup V] [Module ℝ V] [Fintype E]

def Stress (R : V →ₗ[ℝ] (E → ℝ)) (T : Finset E) (w : E → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ T → w i = 0) ∧ ∀ x, ∑ i, w i * R x i = 0

/-- Strictly positive multipliers when no nonnegative direction in the
restricted range has even one nonzero entry. -/
lemma positive_stress (R : V →ₗ[ℝ] (E → ℝ)) (T : Finset E)
    (h : ∀ x, (∀ i ∈ T, 0 ≤ R x i) → ∀ i ∈ T, R x i = 0) :
    ∃ w, Stress R T w ∧ ∀ i ∈ T, 0 < w i := by
  classical
  let e (i : E) : E → ℝ := if i ∈ T then Pi.single i 1 else 0
  let S := e '' (T : Set E)
  let A : V →ₗ[ℝ] (E → ℝ) :=
    LinearMap.pi fun i => if i ∈ T then (LinearMap.proj i).comp R else 0
  have ha (x : V) (i : E) : A x i = if i ∈ T then R x i else 0 := by
    by_cases hi : i ∈ T <;> simp [A,hi]
  have no : Disjoint (LinearMap.range A : Set (E → ℝ)) (convexHull ℝ S) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ hx
    have pos (i : E) : 0 ≤ A x i := by
      let F : (E → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
      suffices (A x) ∈ {y | 0 ≤ F y} from this
      refine convexHull_min ?_ (convex_halfSpace_ge F.isLinear 0) hx
      rintro _ ⟨j,hj,rfl⟩
      change 0 ≤ e j i
      simp only [e, if_pos (show j ∈ T from hj), Pi.single_apply]
      split <;> norm_num
    have H := h x fun i hi => by simpa [ha,hi] using pos i
    have zero : A x = 0 := by
      ext i
      by_cases hi : i ∈ T
      · simp [ha,hi,H i hi]
      · simp [ha,hi]
    let F : (E → ℝ) →ₗ[ℝ] ℝ := ∑ i : E, LinearMap.proj i
    have hF : (A x) ∈ {y | 0 < F y} := by
      refine convexHull_min ?_ (convex_halfSpace_gt F.isLinear 0) hx
      rintro _ ⟨j,hj,rfl⟩
      change 0 < F (e j)
      simp [F, LinearMap.sum_apply, e, (show j ∈ T from hj), Pi.single_apply]
    change 0 < F (A x) at hF
    simp [zero] at hF
  obtain ⟨f,u,v,hf,hu,hv⟩ := geometric_hahn_banach_closed_compact
    (LinearMap.range A).convex (LinearMap.range A).closed_of_finiteDimensional
    (convex_convexHull ℝ S) ((T.finite_toSet.image e).isCompact_convexHull ℝ) no
  have hu' : 0 < u := by simpa using hf 0 (Submodule.zero_mem _)
  have he (i) (hi : i ∈ T) : 0 < f (e i) :=
    (hu'.trans hu).trans (hv _ (subset_convexHull ℝ S ⟨i,hi,rfl⟩))
  have hz (x : V) : f (A x) = 0 := by
    by_contra hn
    have H := hf ((u / f (A x)) • A x) (Submodule.smul_mem _ _ ⟨x,rfl⟩)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at H
    exact (lt_irrefl _) H
  refine ⟨fun i => f (e i),⟨?_,?_,?_⟩,he⟩
  · intro i
    by_cases hi : i ∈ T
    · exact (he i hi).le
    · simp [e, hi]
  · intro i hi
    simp [e,hi]
  · intro x
    have hx : ∑ i, R x i • e i = A x := by
      ext j
      by_cases hj : j ∈ T <;> simp [Finset.sum_apply, e, Pi.single_apply, ha, ite_apply, apply_ite, hj]
    have H := hz x
    rw [← hx,map_sum] at H
    simpa [smul_eq_mul, mul_comm] using H

/-- An inequality forced to equality in the homogeneous system has
a nonnegative equilibrium vector which sees that coordinate. -/
theorem expose_zero (R : V →ₗ[ℝ] (E → ℝ)) (T : Finset E) (i : E) (hi : i ∈ T)
    (h : ∀ v, (∀ j ∈ T, 0 ≤ R v j) → R v i = 0) : ∃ w, Stress R T w ∧ 0 < w i := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hz : ∀ v, (∀ j ∈ T, 0 ≤ R v j) → ∀ j ∈ T, R v j = 0
    · obtain ⟨w,hw,hw'⟩ := positive_stress R T hz
      exact ⟨w,hw,hw' i hi⟩
    push Not at hz
    obtain ⟨v,hv,a,ha,ha'⟩ := hz
    let U := T.filter (fun j => R v j = 0)
    have hU : U ⊂ T := ⟨filter_subset _ _,fun h' => ha' (mem_filter.mp (h' ha)).2⟩
    have hu : i ∈ U := mem_filter.mpr ⟨hi,h v hv⟩
    have force (x : V) (hx : ∀ j ∈ U, 0 ≤ R x j) : R x i = 0 := by
      have hh : ∀ᶠ c : ℝ in atTop, ∀ j ∈ T, 0 ≤ R x j + c * R v j := by
        refine (eventually_all_finset T).mpr (fun j hj => ?_)
        rcases (hv j hj).eq_or_lt with he|he
        · exact Eventually.of_forall fun c => by
            simpa [← he] using hx j (mem_filter.mpr ⟨hj, he.symm⟩)
        filter_upwards [eventually_ge_atTop (-(R x j) / R v j)] with c hc
        linarith [(div_le_iff₀ he).mp hc]
      obtain ⟨c,hc⟩ := hh.exists
      have hh' := h (x+c • v) (fun j hj => by simpa using hc j hj)
      simpa [h v hv] using hh'
    obtain ⟨w,hw,hw'⟩ := ih U hU hu force
    exact ⟨w,⟨hw.1,fun j hj => hw.2.1 j fun hj' => hj (hU.1 hj'), hw.2.2⟩,hw'⟩

/-- Farkas alternative for extending an arbitrary affine offset to
the positive orthant, allowing equality on the boundary. -/
theorem weak_lift (R : V →ₗ[ℝ] (E → ℝ)) (T : Finset E) (b : E → ℝ)
    (h : ∀ w, Stress R T w → 0 ≤ ∑ e, w e * b e) :
    ∃ v, ∀ e ∈ T, 0 ≤ b e + R v e := by
  classical
  let A : V × ℝ →ₗ[ℝ] (Option E → ℝ) :=
    { toFun := fun x j => Option.elim j x.2 (fun i => x.2*b i + R x.1 i)
      map_add' := by
        intro x y
        ext j
        cases j <;> simp [add_mul]
        ring
      map_smul' := by
        intro c x
        ext j
        cases j <;> simp [mul_add,mul_assoc] }
  let U := insert none (T.image some)
  have he (v : V) (t : ℝ) (i : E) : A (v,t) (some i) = t*b i + R v i := rfl
  by_contra hn
  have force (x : V × ℝ) (hx : ∀ j ∈ U, 0 ≤ A x j) : A x none = 0 := by
    rcases x with ⟨v,t⟩
    have ht : 0 ≤ t := hx none (mem_insert_self ..)
    rcases ht.eq_or_lt with h'|h'
    · exact h'.symm
    refine False.elim (hn ⟨t⁻¹ • v,?_⟩)
    intro i hi
    have H := hx (some i) (mem_insert_of_mem (mem_image_of_mem some hi))
    rw [he] at H
    simpa [mul_add,← mul_assoc,h'.ne'] using mul_nonneg (inv_nonneg.mpr ht) H
  obtain ⟨z,hz,hz'⟩ := expose_zero A U none (mem_insert_self ..) force
  let w (e : E) := z (some e)
  have hw : Stress R T w := by
    refine ⟨fun i => hz.1 _,fun i hi => hz.2.1 (some i) ?_,?_⟩
    · simp [U,hi]
    intro x
    have H := hz.2.2 (x,0)
    rw [Fintype.sum_option] at H
    simpa [A,w] using H
  have H := hz.2.2 (0,1)
  rw [Fintype.sum_option] at H
  have he' : z none + ∑ e, w e * b e = 0 := by simpa [A,w] using H
  linarith [h w hw]

end ArcStress

/- Polynomial arcs and finitely many strict quadratic inequalities.
The linear and bilinear forms need not be continuous. -/
namespace ArcStress
open Filter Finset Topology Polynomial
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A finite expression in fixed vectors and monomials. -/
inductive Arc : (ℝ → V) → Prop
  | fixed (v : V) : Arc (fun _ => v)
  | add {x y : ℝ → V} (hx : Arc x) (hy : Arc y) : Arc (fun t => x t + y t)
  | monomial {x : ℝ → V} (hx : Arc x) (m : ℕ) : Arc (fun t => t^m • x t)

variable {x y : ℝ → V}

lemma Arc.cont (hx : Arc x) : Continuous x := by
  induction hx with
  | fixed v => exact continuous_const
  | add _ _ h h' => exact h.add h'
  | monomial _ m h => exact (continuous_id.pow m).smul h

lemma Arc.neg (hx : Arc x) : Arc (fun t => -x t) := by
  induction hx with
  | fixed v => exact .fixed (-v)
  | add _ _ h h' => simpa only [neg_add] using h.add h'
  | monomial _ m h => simpa only [smul_neg] using h.monomial m

lemma Arc.linear (hx : Arc x) (L : V →ₗ[ℝ] ℝ) :
    ∃ p : ℝ[X], ∀ t, L (x t) = p.eval t := by
  induction hx with
  | fixed v => exact ⟨C (L v),fun t => by simp⟩
  | add _ _ h h' =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := h'
    exact ⟨p+q,fun t => by simp [hp,hq]⟩
  | monomial _ m h =>
    obtain ⟨p,hp⟩ := h
    exact ⟨X^m*p,fun t => by simp [hp]⟩

lemma Arc.bilin (hx : Arc x) (hy : Arc y) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∃ p : ℝ[X], ∀ t, B (x t) (y t) = p.eval t := by
  induction hx with
  | fixed v => exact hy.linear (B v)
  | add _ _ h h' =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := h'
    exact ⟨p+q,fun t => by simp [hp,hq]⟩
  | monomial _ m h =>
    obtain ⟨p,hp⟩ := h
    exact ⟨X^m*p,fun t => by simp [hp]⟩

lemma Arc.bilin_cont (hx : Arc x) (hy : Arc y) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    Continuous (fun t => B (x t) (y t)) := by
  obtain ⟨p,hp⟩ := hx.bilin hy B
  exact p.continuous.congr (fun t => (hp t).symm)

variable (R : V →ₗ[ℝ] (E → ℝ)) (B : E → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

noncomputable def val (i : E) (z : V) := B i z z + R z i

/-- A representation with degree strictly below n. -/
def DegreeLT (n : ℕ) (x : ℝ → V) : Prop :=
  ∃ a : ℕ → V, ∀ t, x t = ∑ i ∈ range n, t^i • a i

lemma DegreeLT.extend {n : ℕ} (h : DegreeLT n x) (v : V) :
    DegreeLT (n+1) (fun t => x t + t^n • v) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun i => if i = n then v else a i,fun t => ?_⟩
  dsimp only
  rw [ha,sum_range_succ,if_pos rfl]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [if_neg (mem_range.mp hi).ne]

/-- Constraints outside T have a strictly positive leading coefficient
of order less than n. Those in T vanish to order at least n. -/
def Jet (n : ℕ) (T : Finset E) (x : ℝ → V) : Prop :=
  Arc x ∧ x 0 = 0 ∧
  (∀ i ∈ T, ∃ p : ℝ[X], ∀ t, val R B i (x t) = t^n * p.eval t) ∧
  DegreeLT n x ∧
  (∀ i, i ∉ T → ∃ k < n, ∃ p : ℝ[X], 0 < p.eval 0 ∧
    ∀ t, val R B i (x t) = t^k * p.eval t)

lemma factor_out {p : ℝ[X]} (hp : p.eval 0 = 0) :
    ∃ q : ℝ[X], ∀ t, p.eval t = t * q.eval t := by
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero p).trans hp)
  exact ⟨q,fun t => by simp [hq]⟩

lemma adjust {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hx : Arc x) (h0 : x 0 = 0) (v : V) {i : E} {p : ℝ[X]}
    (hp : ∀ t, val R B i (x t) = t^k * p.eval t) :
    ∃ q : ℝ[X], q.eval 0 = p.eval 0 + (0:ℝ)^(n-k) * R v i ∧
      ∀ t, val R B i (x t + t^n • v) = t^k * q.eval t := by
  obtain ⟨a,ha⟩ := hx.bilin (.fixed v) (B i)
  obtain ⟨b,hb⟩ := hx.linear (B i v)
  let c : ℝ[X] := a + b + X^n * C (B i v v) + C (R v i)
  have hc (t : ℝ) : c.eval t = B i (x t) v + B i v (x t) + t^n * B i v v + R v i := by
    simp [c,ha,hb]
    ring
  refine ⟨p + X^(n-k)*c,?_,?_⟩
  · simp [hc,h0,zero_pow hn.ne']
  intro t
  rw [eval_add,eval_mul,eval_pow,eval_X,hc,mul_add,← mul_assoc,← pow_add,
    Nat.add_sub_of_le hk, ← hp]
  simp [val,smul_eq_mul]
  ring

lemma advance {T : Finset E} {n : ℕ} (hn : 0 < n) (jet : Jet R B n T x)
    (p : E → ℝ[X]) (hp : ∀ i ∈ T, ∀ t, val R B i (x t) = t^n * (p i).eval t)
    (v : V) (hv : ∀ i ∈ T, 0 ≤ (p i).eval 0 + R v i) :
    ∃ U ⊆ T, (∀ i ∈ U, (p i).eval 0 + R v i = 0) ∧
      Jet R B (n+1) U (fun t => x t + t^n • v) := by
  classical
  let U := T.filter (fun i => (p i).eval 0 + R v i = 0)
  have he (i) (hi : i ∈ T) :
      ∃ q : ℝ[X], q.eval 0 = (p i).eval 0 + R v i ∧
        ∀ t, val R B i (x t + t^n • v) = t^n * q.eval t := by
    simpa using adjust R B hn le_rfl jet.1 jet.2.1 v (hp i hi)
  refine ⟨U,filter_subset _ _,fun i hi => (mem_filter.mp hi).2,
    jet.1.add ((Arc.fixed v).monomial n),by simp [jet.2.1,zero_pow hn.ne'],?_,jet.2.2.2.1.extend v,?_⟩
  · intro i hi
    obtain ⟨hi',h⟩ := mem_filter.mp hi
    obtain ⟨q,hq,hq'⟩ := he i hi'
    obtain ⟨g,hg⟩ := factor_out (hq.trans h)
    exact ⟨g,fun t => by rw [hq',hg t,pow_succ,mul_assoc]⟩
  intro i hi
  by_cases h : i ∈ T
  · obtain ⟨q,hq,hq'⟩ := he i h
    have hh := lt_of_le_of_ne (hv i h) fun eq => hi (mem_filter.mpr ⟨h,eq.symm⟩)
    exact ⟨n,by omega,q,by rwa [hq],hq'⟩
  obtain ⟨k,hk,p',hp',he'⟩ := jet.2.2.2.2 i h
  obtain ⟨q,hq,hq'⟩ := adjust R B hn hk.le jet.1 jet.2.1 v he'
  refine ⟨k,by omega,q,?_,hq'⟩
  simpa [hq,zero_pow (show n-k ≠ 0 by omega)] using hp'

end ArcStress

namespace ArcStress
open Filter Finset Topology Polynomial
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype E]
    {R : V →ₗ[ℝ] (E → ℝ)} {B : E → V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {T : Finset E} {n m : ℕ} {x y : ℝ → V} {w : E → ℝ}

noncomputable def quad (B : E → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w : E → ℝ) (v : V) :=
  ∑ e, w e * B e v v

def Positive (R : V →ₗ[ℝ] (E → ℝ)) (B : E → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  ∀ T w, Stress R T w → ∀ v, 0 ≤ quad B w v

def Detects (R : V →ₗ[ℝ] (E → ℝ)) (B : E → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  ∀ T : Finset E, T.Nonempty → (∀ i ∈ T, ∃ w, Stress R T w ∧ 0 < w i) →
    ∃ w v, Stress R T w ∧ (∀ i ∈ T, R v i = 0) ∧ 0 < quad B w v

lemma q_smul (v : V) (w : E → ℝ) (c : ℝ) :
    quad B w (c • v) = c^2 * quad B w v := by
  unfold quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

lemma q_sub (h : Positive R B) (hw : Stress R T w) (a b : V) :
    quad B w (a-b) ≤ 2 * (quad B w a + quad B w b) := by
  have he : quad B w (a-b) + quad B w (a+b) = 2 * (quad B w a + quad B w b) := by
    unfold quad
    rw [← sum_add_distrib,← sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  linarith [h T w hw (a+b)]

lemma q_cont (hx : Arc x) : Continuous (fun t => quad B w (x t)) := by
  exact continuous_finsetSum _ fun e _ => continuous_const.mul (hx.bilin_cont hx (B e))

lemma q_factor (hw : Stress R T w) (p : E → ℝ[X])
    (hp : ∀ i ∈ T, ∀ t, val R B i (x t) = t^n * (p i).eval t) (t : ℝ) :
    quad B w (x t) = t^n * ∑ e, w e * (p e).eval t := by
  calc
    _ = ∑ e, w e * val R B e (x t) := by
      simp only [val,mul_add,sum_add_distrib,hw.2.2,add_zero,quad]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ T
      · rw [hp e he t]
        ring
      · simp [hw.2.1 e he]

lemma q_jet (hw : Stress R T w) (hx : Jet R B n T x) :
    ∃ c : ℝ → ℝ, Continuous c ∧ ∀ t, quad B w (x t) = t^n * c t := by
  choose! p hp using hx.2.2.1
  refine ⟨fun t => ∑ e, w e * (p e).eval t,?_,q_factor hw p hp⟩
  exact continuous_finsetSum _ fun e _ => continuous_const.mul (p e).continuous

/-- At the next order, positivity on all stresses is precisely the
inequality needed by the affine alternative. -/
lemma correct (h : Positive R B) (p : E → ℝ[X])
    (hp : ∀ i ∈ T, ∀ t, val R B i (x t) = t^n * (p i).eval t) :
    ∃ v, ∀ i ∈ T, 0 ≤ (p i).eval 0 + R v i := by
  refine weak_lift R T (fun i => (p i).eval 0) ?_
  intro w hw
  have hc : Continuous (fun t => ∑ e, w e * (p e).eval t) :=
    continuous_finsetSum _ fun e _ => continuous_const.mul (p e).continuous
  refine ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hz := h T w hw (x t)
  rw [q_factor hw p hp t] at hz
  exact nonneg_of_mul_nonneg_right hz (pow_pos ht' n)

/-- No strict decrease of the active set through the last coefficient
of order 2n. We show below that this is impossible for a nonempty T. -/
def Locked (R : V →ₗ[ℝ] (E → ℝ)) (B : E → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (n : ℕ) (T : Finset E) : Prop :=
  ∀ U ⊆ T, ∀ k : ℕ, n < k → k ≤ 2*n+1 → ∀ y, Jet R B k U y → U = T

omit [Fintype E] in
lemma locked_step (lock : Locked R B n T) (hn : 0 < n) (hm : n ≤ m) (hm' : m ≤ 2*n)
    (hx : Jet R B m T x) (p : E → ℝ[X])
    (hp : ∀ i ∈ T, ∀ t, val R B i (x t) = t^m * (p i).eval t) {v : V}
    (hv : ∀ i ∈ T, 0 ≤ (p i).eval 0 + R v i) :
    (∀ i ∈ T, (p i).eval 0 + R v i = 0) ∧
      Jet R B (m+1) T (fun t => x t + t^m • v) := by
  obtain ⟨U,hU,hu,hjet⟩ := advance R B (hn.trans_le hm) hx p hp v hv
  obtain rfl := lock U hU _ (by omega) (by omega) _ hjet
  exact ⟨hu,hjet⟩

/-- While no constraint leaves T we can continue either choice of
coefficient v to order 2n and keep track of the initial discrepancy. -/
lemma continue_arc (h : Positive R B) (lock : Locked R B n T) (hn : 0 < n) {v : V}
    (hv : Jet R B (n+1) T (fun t => x t + t^n • v))
    (hm : n+1 ≤ m) (hm' : m ≤ 2*n+1) :
    ∃ z d : ℝ → V, Jet R B m T z ∧ Arc d ∧ d 0 = v ∧
      ∀ t, z t = x t + t^n • d t := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨_,_,hv,.fixed v,rfl,fun _ => rfl⟩
  | succ k hk ih =>
    obtain ⟨y,d,hy,hd,h0,he⟩ := ih (by omega)
    choose! p hp using hy.2.2.1
    obtain ⟨u,hu⟩ := correct h p hp
    have H := (locked_step lock hn (by omega) (by omega) hy p hp hu).2
    refine ⟨_,_,H,hd.add ((Arc.fixed u).monomial (k-n)),?_,?_⟩
    · simp [h0,zero_pow (show k-n ≠ 0 by omega)]
    intro t
    rw [he,smul_add,smul_smul,← pow_add,Nat.add_sub_of_le (show n ≤ k by omega),add_assoc]

/-- Two arcs agreeing below order n and vanishing through order 2n on
the same active set have discrepancy invisible to every active stress. -/
lemma invisible (h : Positive R B) (hw : Stress R T w)
    (hx : Jet R B (2*n+1) T x) (hy : Jet R B (2*n+1) T y)
    (d : ℝ → V) (hd : Arc d) (he : ∀ t, x t - y t = t^n • d t) :
    quad B w (d 0) ≤ 0 := by
  obtain ⟨a,ha,ha'⟩ := q_jet hw hx
  obtain ⟨b,hb,hb'⟩ := q_jet hw hy
  have hc : Continuous (fun t => 2 * t * (a t + b t)) := by fun_prop
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, quad B w (d t) ≤ 2 * t * (a t + b t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have H := q_sub h hw (x t) (y t)
    rw [he, q_smul, ha', hb', pow_succ t (2*n), Nat.mul_comm 2 n, pow_mul t n 2] at H
    apply le_of_mul_le_mul_left _ (show 0 < (t^n)^2 by positivity)
    linarith
  have ht := le_of_tendsto_of_tendsto
    ((q_cont (B := B) (w := w) hd).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) hh
  simpa using ht

/-- A nonempty active set must shrink before the next order would
exceed 2n+1. The proof uses two compatible lifts of the same jet. -/
theorem unlock (h : Positive R B) (hd : Detects R B) (ht : T.Nonempty)
    (hn : 0 < n) (hx : Jet R B n T x) :
    ∃ U ⊂ T, ∃ k : ℕ, n < k ∧ k ≤ 2*n+1 ∧ ∃ y, Jet R B k U y := by
  by_contra hnxt
  have lock : Locked R B n T := by
    intro U hU k hk hk' y hy
    by_contra hne
    exact hnxt ⟨U,ssubset_of_subset_of_ne hU hne,k,hk,hk',y,hy⟩
  choose! p hp using hx.2.2.1
  obtain ⟨v,hv⟩ := correct h p hp
  have step (u) (hu : ∀ i ∈ T, 0 ≤ R u i) :
      (∀ i ∈ T, (p i).eval 0 + R (v+u) i = 0) ∧
        Jet R B (n+1) T (fun t => x t + t^n • (v+u)) := by
    refine locked_step lock hn le_rfl (by omega) hx p hp ?_
    intro i hi
    rw [map_add,Pi.add_apply,← add_assoc]
    exact add_nonneg (hv i hi) (hu i hi)
  obtain ⟨h0,hv'⟩ := locked_step lock hn le_rfl (by omega) hx p hp hv
  have force (u) (hu : ∀ i ∈ T, 0 ≤ R u i) : ∀ i ∈ T, R u i = 0 := by
    intro i hi
    have H := (step u hu).1 i hi
    rw [map_add,Pi.add_apply,← add_assoc,h0 i hi,zero_add] at H
    exact H
  obtain ⟨w,u,hw,hu,hq⟩ := hd T ht (fun i hi =>
    expose_zero R T i hi (fun a ha => force a ha i hi))
  have hu' := (step u fun i hi => (hu i hi).ge).2
  obtain ⟨z,d,hz,hD,hD0,he⟩ :=
    continue_arc h lock hn hu' (show n+1 ≤ 2*n+1 by omega) le_rfl
  obtain ⟨z',d',hz',hD',hD0',he'⟩ :=
    continue_arc h lock hn hv' (show n+1 ≤ 2*n+1 by omega) le_rfl
  have hdiff : ∀ t, z t - z' t = t^n • (d t + -d' t) := by
    intro t
    rw [he,he',smul_add,smul_neg]
    abel
  have H := invisible h hw hz hz' _ (hD.add hD'.neg) hdiff
  exact hq.not_ge (by simpa [hD0,hD0',add_right_comm] using H)

/-- Elimination terminates. The degree bound comes from doubling
n+1 each time at least one active constraint is removed. -/
theorem finish_arc (h : Positive R B) (hd : Detects R B) (hn : 0 < n)
    (hx : Jet R B n T x) :
    ∃ k : ℕ, k+1 ≤ (n+1)*2^T.card ∧ ∃ y, Jet R B k ∅ y := by
  classical
  induction T using Finset.strongInductionOn generalizing n x with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with ht|ht
    · subst T
      exact ⟨n,by simp,x,hx⟩
    obtain ⟨U,hU,m,hm,hm',z,hz⟩ := unlock h hd ht hn hx
    obtain ⟨k,hk,y,hy⟩ := ih U hU (hn.trans hm) hz
    refine ⟨k,hk.trans ?_,y,hy⟩
    calc
      _ ≤ ((n+1)*2)*2^U.card := Nat.mul_le_mul_right _ (by omega)
      _ = (n+1)*2^(U.card+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (Finset.card_lt_card hU)))

/-- The strict feasible points lie on one polynomial arc through zero,
of degree at most 2^(|E|+1)-2. Symmetry of the forms is unnecessary. -/
theorem polynomial_arc (h : Positive R B) (hd : Detects R B) :
    ∃ k : ℕ, k+1 ≤ 2^(Fintype.card E+1) ∧ ∃ x : ℝ → V,
      DegreeLT k x ∧ Continuous x ∧ x 0 = 0 ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < B i (x t) (x t) + R (x t) i := by
  have init : Jet R B 1 univ (fun _ => 0) := by
    refine ⟨.fixed _,rfl,?_,⟨fun _ => 0,by simp⟩,?_⟩
    · intro i _
      exact ⟨0,fun t => by simp [val]⟩
    · simp
  obtain ⟨k,hk,x,hx⟩ := finish_arc h hd zero_lt_one init
  refine ⟨k,by simpa [pow_succ, Nat.mul_comm] using hk,x,hx.2.2.2.1,hx.1.cont,hx.2.1,?_⟩
  refine eventually_all.mpr fun i => ?_
  obtain ⟨d,_,p,hp,he⟩ := hx.2.2.2.2 i (notMem_empty _)
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < p.eval t :=
    ((p.continuous.tendsto 0).eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hh,self_mem_nhdsWithin] with t h' ht
  change 0 < val R B i (x t)
  rw [he t]
  exact mul_pos (pow_pos (show 0 < t from ht) d) h'

theorem strict_feasibility (h : Positive R B) (hd : Detects R B) :
    ∀ U ∈ 𝓝 (0 : V), ∃ x ∈ U, ∀ i, 0 < B i x x + R x i := by
  obtain ⟨_,_,x,_,hc,h0,hx⟩ := polynomial_arc h hd
  intro U hU
  have ht : Tendsto x (𝓝[>] 0) (𝓝 (0 : V)) :=
    h0 ▸ ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  obtain ⟨t,ht',ht''⟩ := ((ht.eventually (eventually_mem_set.mpr hU)).and hx).exists
  exact ⟨x t,ht',ht''⟩

end ArcStress

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1.H3 := by
  intro V E _ _ _ R B stress _ hpos hdet
  exact ArcStress.strict_feasibility (R := R) (B := B) hpos hdet
