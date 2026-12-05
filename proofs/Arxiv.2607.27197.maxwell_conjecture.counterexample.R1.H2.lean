import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_counterexample_R1
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Persistence of the central Maxwell equilibria

Following the rescaling of Arathoon, Ball and Kvalheim (arXiv:2607.27197),
we extend the rescaled potential smoothly across ε = 0. A rationalized
remainder for each inverse distance makes the extension an exact identity.
The implicit function theorem then continues the zeros of the spatial
differential, and finite separation preserves their number.
-/

namespace OMA.Center
open Arxiv.«2607.27197» Filter InnerProductSpace
open scoped Topology Gradient

abbrev E := EuclideanSpace ℝ (Fin 3)

def q1 (t a b : ℝ) := 1 + t * (-2*a + t*b)
noncomputable def c2 (a b : ℝ) := (3*a^2 - b)/2
noncomputable def c3 (a b : ℝ) := (5*a^3 - 3*a*b)/2
noncomputable def c4 (a b : ℝ) := (35*a^4 - 30*a^2*b + 3*b^2)/8

/-- Remainder after degree four in the expansion of the reciprocal square root at one. -/
noncomputable def q2 (s : ℝ) :=
  -(35*s^4 + 175*s^3 + 345*s^2 + 325*s + 128) / (128*s*(s+1)^5)

lemma q3 {u : ℝ} (hu : 0 < 1+u) :
    1 / Real.sqrt (1+u) =
    1-u/2+3*u^2/8-5*u^3/16+35*u^4/128+u^5*q2 (Real.sqrt (1+u)) := by
  let s := Real.sqrt (1+u)
  have hs : 0 < s := Real.sqrt_pos.2 hu
  have he : u = s^2 - 1 := by linarith [Real.sq_sqrt hu.le]
  change 1/s = 1-u/2+3*u^2/8-5*u^3/16+35*u^4/128+u^5*q2 s
  rw [he]
  unfold q2
  field_simp [hs.ne', show s+1 ≠ 0 by positivity]
  ring

noncomputable def q4 (t a b : ℝ) :=
  -5*a*b*(14*a^2-3*b)/8 + t*(5*b^2*(21*a^2-b)/16 +
    t*(-35*a*b^3/16+t*(35*b^4/128))) +
    (-2*a+t*b)^5*q2 (Real.sqrt (q1 t a b))

lemma q5 {t a b : ℝ} (h : 0 < q1 t a b) :
    1 / Real.sqrt (q1 t a b) = 1+t*a+t^2*c2 a b+t^3*c3 a b+
      t^4*c4 a b+t^5*q4 t a b := by
  unfold q1
  rw [q3 (u := t*(-2*a+t*b)) h]
  unfold c2 c3 c4 q4 q1
  ring

def q6 (x : E) := x.ofLp 0^2 + x.ofLp 1^2 + x.ofLp 2^2
noncomputable def q7 (x : E) := -x.ofLp 0/2 + Real.sqrt 3*x.ofLp 1/2
noncomputable def q8 (x : E) := -x.ofLp 0/2 - Real.sqrt 3*x.ofLp 1/2
noncomputable def q9 (e : ℝ) := 3/4 - 5/32*e^2
noncomputable def q10 (e a b : ℝ) := c4 a b + e^2*q4 (e^2) a b

/-- The extension after scaling space by ε² and potential by ε⁶. -/
noncomputable def q11 (e : ℝ) (x : E) :=
  phiZero x + e^2*(q10 e (x.ofLp 0) (q6 x) +
    q10 e (q7 x) (q6 x) + q10 e (q8 x) (q6 x) -
    5/16*c4 (x.ofLp 2) (q6 x)) +
    e*q9 e*(q4 e (x.ofLp 2) (q6 x) + q4 e (-x.ofLp 2) (q6 x))

lemma q12 : q11 0 = phiZero := by
  funext x
  simp [q11]

noncomputable abbrev proj (i : Fin 3) : E →L[ℝ] ℝ :=
  (EuclideanSpace.proj i)

lemma q13 {t a b : ℝ × E → ℝ} {p : ℝ × E}
    (ht : ContDiffAt ℝ ⊤ t p) (ha : ContDiffAt ℝ ⊤ a p) (hb : ContDiffAt ℝ ⊤ b p)
    (hz : t p = 0) : ContDiffAt ℝ ⊤ (fun q => q4 (t q) (a q) (b q)) p := by
  have hh : q1 (t p) (a p) (b p) = 1 := by simp [q1, hz]
  have hs : ContDiffAt ℝ ⊤ (fun q => Real.sqrt (q1 (t q) (a q) (b q))) p := by
    apply ContDiffAt.sqrt
    · unfold q1
      fun_prop
    · rw [hh]; norm_num
  unfold q4 q2
  fun_prop (disch := simp [hh])

lemma q14 (x : E) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × E => q11 p.1 p.2) (0,x) := by
  have h (i : Fin 3) : ContDiffAt ℝ ⊤ (fun p : ℝ × E => p.2.ofLp i) (0,x) :=
    (proj i).contDiff.contDiffAt.comp _ contDiffAt_snd
  have hb : ContDiffAt ℝ ⊤ (fun p : ℝ × E => q6 p.2) (0,x) := by
    unfold q6
    fun_prop
  have hp : ContDiffAt ℝ ⊤ (fun p : ℝ × E => q7 p.2) (0,x) := by unfold q7; fun_prop
  have hm : ContDiffAt ℝ ⊤ (fun p : ℝ × E => q8 p.2) (0,x) := by unfold q8; fun_prop
  have hr0 : ContDiffAt ℝ ⊤ (fun p : ℝ × E => q4 (p.1^2) (p.2.ofLp 0) (q6 p.2)) (0,x) := by
    apply q13 <;> first | fun_prop | norm_num
  have hr1 : ContDiffAt ℝ ⊤ (fun p : ℝ × E => q4 (p.1^2) (q7 p.2) (q6 p.2)) (0,x) := by
    apply q13 <;> first | fun_prop | norm_num
  have hr2 : ContDiffAt ℝ ⊤ (fun p : ℝ × E => q4 (p.1^2) (q8 p.2) (q6 p.2)) (0,x) := by
    apply q13 <;> first | fun_prop | norm_num
  have hr3 : ContDiffAt ℝ ⊤ (fun p : ℝ × E => q4 (p.1) (p.2.ofLp 2) (q6 p.2)) (0,x) := by
    apply q13 <;> first | fun_prop | norm_num
  have hr4 : ContDiffAt ℝ ⊤ (fun p : ℝ × E => q4 (p.1) (-p.2.ofLp 2) (q6 p.2)) (0,x) := by
    apply q13 <;> first | fun_prop | norm_num
  unfold q11 phiZero q10 q9 c4
  dsimp only
  fun_prop

def q15 (e : ℝ) (x : E) : Prop :=
  0 < q1 (e^2) (x.ofLp 0) (q6 x) ∧
  0 < q1 (e^2) (q7 x) (q6 x) ∧
  0 < q1 (e^2) (q8 x) (q6 x) ∧
  0 < q1 e (x.ofLp 2) (q6 x) ∧
  0 < q1 e (-x.ofLp 2) (q6 x)

lemma q16 : IsOpen {p : ℝ × E | q15 p.1 p.2} := by
  have h (i : Fin 3) : Continuous (fun p : ℝ × E => p.2.ofLp i) :=
    (proj i).continuous.comp continuous_snd
  have posOpen (t a : ℝ × E → ℝ) (ht : Continuous t) (ha : Continuous a) :
      IsOpen {p : ℝ × E | 0 < q1 (t p) (a p) (q6 p.2)} := by
    apply isOpen_lt (f := fun _ => (0 : ℝ)) continuous_const
    unfold q1 q6
    fun_prop
  unfold q15
  refine IsOpen.inter (posOpen _ _ ?_ ?_) (IsOpen.inter (posOpen _ _ ?_ ?_)
    (IsOpen.inter (posOpen _ _ ?_ ?_) (IsOpen.inter (posOpen _ _ ?_ ?_) (posOpen _ _ ?_ ?_))))
  all_goals first | fun_prop | unfold q7; fun_prop | unfold q8; fun_prop

lemma q17 (x : E) : q15 0 x := by simp [q15, q1]

noncomputable def q18 (e : ℝ) (x : E) : Fin 5 → ℝ :=
  ![Real.sqrt (q1 (e^2) (x.ofLp 0) (q6 x)),
    Real.sqrt (q1 (e^2) (q7 x) (q6 x)),
    Real.sqrt (q1 (e^2) (q8 x) (q6 x)),
    e * Real.sqrt (q1 e (x.ofLp 2) (q6 x)),
    e * Real.sqrt (q1 e (-x.ofLp 2) (q6 x))]

lemma q19 {e : ℝ} (he : 0 < e) (x : E) (j : Fin 5) :
    dist (e^2 • x) (counterexamplePositions e j) = q18 e x j := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have pull (u : ℝ) : e * Real.sqrt u = Real.sqrt (e^2 * u) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he.le]
  fin_cases j <;>
    simp [q18, counterexamplePositions, EuclideanSpace.dist_eq, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Real.dist_eq, q1, q6, q7, q8, pull] <;>
    congr 1 <;> ring_nf <;> norm_num [hs] <;> ring

lemma q20 {e : ℝ} {x : E} (he : 0 < e) (h : q15 e x) :
    e^2 • x ∉ Set.range (counterexamplePositions e) := by
  rintro ⟨j, hj⟩
  have hpos : 0 < q18 e x j := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := h
    fin_cases j <;> simp [q18, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] <;> positivity
  rw [← q19 he, hj, dist_self] at hpos
  exact lt_irrefl _ hpos

noncomputable def base (e : ℝ) := 3 + 2*e^2*q9 e

set_option maxHeartbeats 1500000 in
lemma q21 {e : ℝ} {x : E} (he : 0 < e) (h : q15 e x) :
    potential (counterexampleCharges e) (counterexamplePositions e) (e^2 • x) =
      base e + e^6 * q11 e x := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  unfold potential
  simp only [q19 he]
  simp [counterexampleCharges, q18, Fin.sum_univ_succ, -one_div]
  have axial (u : ℝ) : (3/4*e^3-5/32*e^5)/(e*u) = (e^2*q9 e)*(1/u) := by
    unfold q9
    rw [mul_comm e u, ← div_div, div_eq_mul_inv _ e]
    field_simp [he.ne']
  rw [axial, axial, q5 h0, q5 h1, q5 h2, q5 h3, q5 h4]
  unfold base q11 q10 phiZero q9 c2 c3 c4
  dsimp only
  unfold q7 q8 q6
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

abbrev q22 := E →L[ℝ] ℝ

lemma q23 {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma q24 (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ q22 :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] q22) v = 0
    rw [hA]
    ext w
    exact h w

noncomputable def q25 (V : ℝ → E → ℝ) (p : ℝ × E) :=
  fderiv ℝ (V p.1) p.2

lemma q26 {V : ℝ → E → ℝ} {p : ℝ × E}
    (h : ContDiffAt ℝ ⊤ (Function.uncurry V) p) :
    ContDiffAt ℝ ⊤ (q25 V) p := by
  rcases p with ⟨e,x⟩
  apply ContDiffAt.fderiv (n := ⊤) (f := fun q : ℝ × E => V q.1) (g := Prod.snd)
  · have hh : ContDiffAt ℝ ⊤ (fun q : (ℝ × E) × E => (q.1.1,q.2)) ((e,x),x) := by fun_prop
    exact h.comp ((e,x),x) hh
  · exact contDiffAt_snd
  · simp

lemma q27 {V : ℝ → E → ℝ} {p : ℝ × E}
    (h : DifferentiableAt ℝ (q25 V) p) :
    fderiv ℝ (fderiv ℝ (V p.1)) p.2 =
    (fderiv ℝ (q25 V) p).comp (.inr ℝ ℝ E) := by
  rcases p with ⟨e,x⟩
  have h' := (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) e x)).fderiv
  exact h'

/-- The implicit function for the spatial differential preserves nondegeneracy. -/
lemma q28 {V : ℝ → E → ℝ} {x : E}
    (hs : ContDiffAt ℝ ⊤ (Function.uncurry V) (0,x))
    (hc : fderiv ℝ (V 0) x = 0) (hn : HasNondegenerateHessianAt (V 0) x) :
    ∃ g : ℝ → E, Tendsto g (𝓝 0) (𝓝 x) ∧
      ∀ᶠ e in 𝓝 0, fderiv ℝ (V e) (g e) = 0 ∧ HasNondegenerateHessianAt (V e) (g e) := by
  let p : ℝ × E := (0,x)
  have h := q26 hs
  have h1 : ContDiffAt ℝ 1 (q25 V) p := h.of_le (by simp)
  have hi := (q24 _ _).mp hn
  change (fderiv ℝ (fderiv ℝ (V p.1)) p.2).IsInvertible at hi
  rw [q27 (h1.differentiableAt (by simp))] at hi
  let g := h1.implicitFunction one_ne_zero hi
  have hg : Tendsto g (𝓝 0) (𝓝 x) :=
    (h1.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hi
  refine ⟨g, hg, ?_⟩
  have hh : ContinuousAt (fun q : ℝ × E =>
      (fderiv ℝ (q25 V) q).comp (.inr ℝ ℝ E)) p := by
    have hf := (h.fderiv_right (m := 1) (by simp)).continuousAt
    fun_prop
  have hopen : IsOpen {L : E →L[ℝ] q22 | L.IsInvertible} :=
    ContinuousLinearEquiv.isOpen
  have hinv := hh.tendsto (hopen.mem_nhds hi)
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (q25 V) q :=
    (h1.eventually (by norm_num)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hp : Tendsto (fun e => (e,g e)) (𝓝 0) (𝓝 p) :=
    tendsto_id.prodMk_nhds hg
  filter_upwards [h1.eventually_apply_implicitFunction one_ne_zero hi, hp hinv, hp hd] with e he hei hed
  refine ⟨he.trans hc, (q24 _ _).mpr ?_⟩
  rw [q27 hed]
  exact hei

lemma q29 {V W : E → ℝ} {x : E} (A : E ≃L[ℝ] E) {b c : ℝ} (hc : c ≠ 0)
    (he : V ∘ A =ᶠ[𝓝 x] fun y => b + c*W y)
    (hs : ContDiffAt ℝ 2 W x) (hg : fderiv ℝ W x = 0) (hn : HasNondegenerateHessianAt W x) :
    fderiv ℝ V (A x) = 0 ∧ HasNondegenerateHessianAt V (A x) := by
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [A.comp_right_fderiv] at hd
  have hdW := hs.differentiableAt (by norm_num)
  have hright : fderiv ℝ (fun y => b + c*W y) x = 0 := by
    have h := (hdW.hasFDerivAt.const_mul c).const_add b
    rw [h.fderiv, hg]
    simp
  rw [hright] at hd
  constructor
  · ext v
    obtain ⟨w, rfl⟩ := A.surjective v
    exact congrArg (fun L : E →L[ℝ] ℝ => L w) hd
  · intro v hv
    obtain ⟨u,rfl⟩ := A.surjective v
    obtain ⟨w,hw⟩ := hn u (fun h => hv (by simp [h]))
    refine ⟨A w, ?_⟩
    have hsrc := (he.iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds
    have ha := A.iteratedFDerivWithin_comp_right V uniqueDiffOn_univ (Set.mem_univ (A x)) 2
    simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at ha
    have htwo : ContDiffAt ℝ (2 : ℕ) (fun y => c • W y) x := by
      change ContDiffAt ℝ 2 (fun y => c * W y) x
      fun_prop
    change iteratedFDeriv ℝ 2 (V ∘ A) x =
      iteratedFDeriv ℝ 2 (fun y => b + c • W y) x at hsrc
    rw [fun_iteratedFDeriv_add_apply contDiffAt_const htwo,
      iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0), iteratedFDeriv_const_smul_apply' hs] at hsrc
    simp only [Pi.zero_apply, zero_add] at hsrc
    rw [ha] at hsrc
    have hh := congrArg (fun L : E [×2]→L[ℝ] ℝ => L ![u,w]) hsrc
    change iteratedFDeriv ℝ 2 V (A x) (fun i => A (![u,w] i)) =
      c * iteratedFDeriv ℝ 2 W x ![u,w] at hh
    have hvec : (fun i => A (![u,w] i)) = ![A u,A w] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec] at hh
    exact hh.trans_ne (mul_ne_zero hc hw)

lemma q30 {e : ℝ} {x : E} (he : 0 < e) (hr : q15 e x)
    (hs : ContDiffAt ℝ 2 (q11 e) x) (hg : fderiv ℝ (q11 e) x = 0)
    (hn : HasNondegenerateHessianAt (q11 e) x) :
    e^2 • x ∈ nondegenerateEquilibria (counterexampleCharges e) (counterexamplePositions e) := by
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (G := ℝˣ) (Units.mk0 (e^2) (pow_ne_zero _ he.ne'))
  let V := potential (counterexampleCharges e) (counterexamplePositions e)
  have heq : V ∘ A =ᶠ[𝓝 x] fun y => base e + e^6 * q11 e y := by
    have ht : ContinuousAt (fun y : E => (e,y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht.tendsto (q16.mem_nhds hr)] with y hy
    exact q21 he hy
  obtain ⟨hg',hn'⟩ := q29 A (pow_ne_zero 6 he.ne') heq hs hg hn
  exact ⟨⟨q20 he hr, q23.mpr hg'⟩,hn'⟩

/-- Finitely many branches with distinct limits remain pairwise distinct. -/
lemma q31 {ι : Type*} [Finite ι] {a : ι → E} (ha : Function.Injective a)
    {g : ι → ℝ → E} (hg : ∀ i, Tendsto (g i) (𝓝 0) (𝓝 (a i))) :
    ∀ᶠ e in 𝓝 0, Function.Injective (fun i => g i e) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  · have hn : (a i,a j) ∈ (Set.diagonal E)ᶜ := fun he => h (ha he)
    have hu := (hg i).prodMk_nhds (hg j)
    filter_upwards [hu (isClosed_diagonal.isOpen_compl.mem_nhds hn)] with e he
    exact fun hij => (he hij).elim

lemma q32 {x : E} (hc : ∇ phiZero x = 0) (hn : HasNondegenerateHessianAt phiZero x)
    {r : ℝ} (hr : 0 < r) :
    ∃ g : ℝ → E, Tendsto g (𝓝 0) (𝓝 x) ∧ ∀ᶠ e in 𝓝 0, 0 < e →
      e^2 • g e ∈ nondegenerateEquilibria (counterexampleCharges e) (counterexamplePositions e) ∩
        Metric.ball 0 r := by
  have hs : ContDiffAt ℝ ⊤ (Function.uncurry q11) (0,x) := q14 x
  obtain ⟨g,hg,hc'⟩ := q28 hs (by rw [q12]; exact q23.mp hc) (by rwa [q12])
  refine ⟨g,hg,?_⟩
  have hp : Tendsto (fun e => (e,g e)) (𝓝 0) (𝓝 (0,x)) := tendsto_id.prodMk_nhds hg
  have hreg := hp (q16.mem_nhds (q17 x))
  have h2 : ContDiffAt ℝ 2 (Function.uncurry q11) (0,x) := hs.of_le (by simp)
  have hs' := hp (h2.eventually (by norm_num))
  have hball : Tendsto (fun e => e^2 • g e) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).pow 2 |>.smul hg
  filter_upwards [hc', hreg, hs', hball (Metric.ball_mem_nhds _ hr)] with e h he hdiff hb
  intro hepos
  change ContDiffAt ℝ 2 (Function.uncurry q11) (e,g e) at hdiff
  have slice : ContDiffAt ℝ 2 (fun y : E => (e,y)) (g e) := by fun_prop
  exact ⟨q30 hepos he (hdiff.comp (g e) slice)
    h.1 h.2, hb⟩

end OMA.Center

open Arxiv.«2607.27197» Filter OMA.Center
open scoped Topology Gradient

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_counterexample_R1.H2 := by
  classical
  intro s hs r hr
  choose g hg hmem using (fun i : s => q32 (hs i i.property).1 (hs i i.property).2 hr)
  have hi := q31 (a := fun i : s => (i : E)) Subtype.val_injective hg
  have h := hi.and (eventually_all.mpr hmem)
  obtain ⟨δ,hδ,hbound⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,?_⟩
  intro e he
  obtain ⟨hinj,hinside⟩ := hbound (y := e) (by simpa [Real.dist_eq, abs_of_pos he.1] using he.2)
  have heinj : Function.Injective (fun i : s => e^2 • g i e) := by
    intro i j hij
    apply hinj
    exact (smul_right_injective _ (pow_ne_zero 2 he.1.ne')) hij
  have hle := heinj.encard_range.trans (Set.encard_le_encard (Set.range_subset_iff.mpr
    (fun i => hinside i he.1)))
  simpa using hle
