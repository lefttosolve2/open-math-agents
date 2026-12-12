import OMAStatements.S_mo_153420
open Set MeasureTheory Filter Topology
namespace OMA.S_mo_153420
noncomputable section
variable {A : ℝ → V →L[ℝ] V}

private lemma primitive {f : ℝ → V} (h : Continuous f) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

private lemma tc (h : Continuous A) (v : V) (n : ℕ) : Continuous (term A v n) := by
  induction n with
  | zero => rw [term]; exact continuous_const
  | succ n ih =>
    rw [term]
    exact continuous_iff_continuousAt.mpr fun x => (primitive (h.clm_apply ih) x).continuousAt

private lemma estimate {R M C : ℝ} (hM : 0 ≤ M) (_hC : 0 ≤ C)
    (h : Continuous A) (hb : ∀ t : ℝ, |t| ≤ R → ‖A t‖ ≤ M)
    (g : ℕ → ℝ → V) (hc : ∀ n, Continuous (g n))
    (h0 : ∀ t : ℝ, |t| ≤ R → ‖g 0 t‖ ≤ C)
    (hs : ∀ n x, g (n+1) x = ∫ t in (0 : ℝ)..x, A t (g n t))
    (n : ℕ) (x : ℝ) (hx : |x| ≤ R) :
    ‖g n x‖ ≤ C * ((M * |x|)^n / n.factorial) := by
  induction n generalizing x with
  | zero => simpa using h0 x hx
  | succ n ih =>
    rw [hs]
    let F := fun t => A t (g n t)
    have hf : Continuous F := h.clm_apply (hc n)
    have aux (f : ℝ → V) (cf : Continuous f)
        (bf : ∀ t ∈ Icc 0 |x|, ‖f t‖ ≤ M * (C * ((M * t)^n / n.factorial))) :
        ‖∫ t in (0 : ℝ)..|x|, f t‖ ≤ C * ((M * |x|)^(n+1) / (n+1).factorial) := by
      let D := M * C * M^n / n.factorial
      refine (intervalIntegral.norm_integral_le_integral_norm (abs_nonneg x)).trans ?_
      refine (intervalIntegral.integral_mono_on (abs_nonneg x)
        (cf.norm.intervalIntegrable _ _) (g := fun t => D * t^n)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_).trans ?_
      · intro t ht
        refine (bf t ht).trans (le_of_eq ?_)
        dsimp [D]
        ring
      · rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
        push_cast
        rw [zero_pow (by omega : n + 1 ≠ 0)]
        dsimp [D]
        exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)
    have bound (t : ℝ) (ht : |t| ≤ |x|) :
        ‖F t‖ ≤ M * (C * ((M * |t|)^n / n.factorial)) :=
      ((A t).le_opNorm _).trans (mul_le_mul (hb t (ht.trans hx)) (ih t (ht.trans hx))
        (norm_nonneg _) hM)
    change ‖∫ t in (0 : ℝ)..x, F t‖ ≤ _
    rcases le_total 0 x with pos | neg
    · have H := aux F hf fun t ht => by
        simpa [abs_of_nonneg ht.1] using bound t (by rw [abs_of_nonneg ht.1]; exact ht.2)
      simpa only [abs_of_nonneg pos] using H
    · have H := aux (fun t => F (-t)) (hf.comp continuous_neg) fun t ht => by
        simpa [abs_of_nonneg ht.1] using bound (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2)
      rw [intervalIntegral.integral_comp_neg, neg_zero, abs_of_nonpos neg, neg_neg,
        intervalIntegral.integral_symm, norm_neg] at H
      rwa [abs_of_nonpos neg]

private lemma bounds (h : Continuous A) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ R → ‖A t‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨|M|, abs_nonneg _, fun t ht => (hM t (abs_le.mp ht)).trans (le_abs_self _)⟩


private lemma waveDeriv (h : Continuous A) (v : V) (x : ℝ) :
    HasDerivAt (wave A v) (A x (wave A v x)) x := by
  let R := |x| + 1
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨M,hm,hb⟩ := bounds h R
  let u := fun n : ℕ => ‖v‖ * ((M * R)^n / n.factorial)
  have su : Summable u := (Real.summable_pow_div_factorial (M * R)).mul_left _
  have bd (n : ℕ) (y : ℝ) (hy : |y| ≤ R) : ‖term A v n y‖ ≤ u n := by
    refine (estimate hm (norm_nonneg v) h hb (term A v) (tc h v)
      (fun _ _ => by simp [term]) (fun _ _ => by rw [term]) n y hy).trans ?_
    unfold u
    gcongr
  have st (y : ℝ) : Summable (fun n => term A v n y) := by
    obtain ⟨L,hl,bl⟩ := bounds h |y|
    exact ((Real.summable_pow_div_factorial (L * |y|)).mul_left ‖v‖).of_norm_bounded
      (fun n => estimate hl (norm_nonneg v) h bl (term A v) (tc h v)
        (fun _ _ => by simp [term]) (fun _ _ => by rw [term]) n y le_rfl)
  have eq : wave A v = fun y => v + ∑' n, term A v (n+1) y := by
    funext y
    unfold wave
    rw [(st y).tsum_eq_zero_add, term]
  have d := hasDerivAt_tsum_of_isPreconnected
    (g := fun n => term A v (n+1)) (g' := fun n y => A y (term A v n y))
    (su.mul_left M) (isOpen_Ioo (a := -R) (b := R)) (convex_Ioo _ _).isPreconnected
    (fun n y _ => by rw [term]; exact primitive (h.clm_apply (tc h v n)) y)
    (fun n y hy => ((A y).le_opNorm _).trans
      (mul_le_mul (hb y (abs_lt.mpr hy).le) (bd n y (abs_lt.mpr hy).le) (norm_nonneg _) hm))
    (show (0 : ℝ) ∈ Ioo (-R) R from ⟨by linarith,hr⟩)
    ((summable_nat_add_iff 1).mpr (st 0)) (show x ∈ Ioo (-R) R from abs_lt.mp (by dsimp [R]; linarith))
  rw [← (A x).map_tsum (st x)] at d
  rw [eq] -- Rewrite the function and its value together.
  have dv := d.const_add v
  change HasDerivAt _ (A x (wave A v x)) x at dv
  rw [eq] at dv
  exact dv

private lemma init (A : ℝ → V →L[ℝ] V) (v : V) : wave A v 0 = v := by
  unfold wave
  rw [tsum_eq_single 0, term]
  intro n hn
  cases n with
  | zero => contradiction
  | succ n => simp [term]


private lemma unique (h : Continuous A) {f g : ℝ → V}
    (df : ∀ x, HasDerivAt f (A x (f x)) x) (dg : ∀ x, HasDerivAt g (A x (g x)) x)
    (e : f 0 = g 0) : f = g := by
  let w := f - g
  have dw (x : ℝ) : HasDerivAt w (A x (w x)) x := by
    simp only [w, Pi.sub_apply, map_sub]
    exact (df x).sub (dg x)
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (dw x).continuousAt
  have iw (x : ℝ) : w x = ∫ t in (0 : ℝ)..x, A t (w t) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dw t)
      ((h.clm_apply cw).intervalIntegrable _ _)]
    simp [w,e]
  funext x
  obtain ⟨M,hm,hb⟩ := bounds h |x|
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -|x|) (b := |x|)).exists_bound_of_continuousOn cw.continuousOn
  have lim := ((Real.summable_pow_div_factorial (M * |x|)).mul_left |C|).tendsto_atTop_zero
  have hz : ‖w x‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds lim
    (Eventually.of_forall fun n => estimate hm (abs_nonneg C) h hb (fun _ => w) (fun _ => cw)
      (fun t ht => (hC t (abs_le.mp ht)).trans (le_abs_self _)) (fun _ => iw) n x le_rfl)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz : f x - g x = 0)


private lemma finiteTest (h : Continuous A) (v : V) {p : ℝ} (hp : 0 ≤ p) :
    test A p v ↔ Summable fun k : ℤ =>
      ∫ x in Ico (k : ℝ) (k + 1 : ℝ), ‖(wave A v x).1‖ ^ p := by
  let L := fun k : ℤ => ∫ x in Ico (k : ℝ) (k + 1 : ℝ), ‖(wave A v x).1‖ ^ p
  have pos (k : ℤ) : 0 ≤ L k := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have lim (k : ℤ) : Tendsto (mass A p v k) atTop (𝓝 (L k)) := by
    let R := |(k : ℝ)| + 1
    obtain ⟨M,hm,hb⟩ := bounds h R
    let u := fun n : ℕ => ‖v‖ * ((M * R)^n / n.factorial)
    have su : Summable u := (Real.summable_pow_div_factorial (M * R)).mul_left _
    have hu (n : ℕ) : 0 ≤ u n := by unfold u R; positivity
    let P := fun (m : ℕ) (x : ℝ) => ∑ n ∈ Finset.range m, term A v n x
    have cp (m : ℕ) : Continuous (P m) := continuous_finsetSum _ fun n _ => tc h v n
    have bd (x : ℝ) (hx : x ∈ Ico (k : ℝ) (k + 1 : ℝ)) (n : ℕ) :
        ‖term A v n x‖ ≤ u n := by
      have hr : |x| ≤ R := by
        unfold R
        exact abs_le.mpr ⟨by linarith [neg_abs_le (k : ℝ),hx.1],
          by linarith [le_abs_self (k : ℝ),hx.2]⟩
      refine (estimate hm (norm_nonneg v) h hb (term A v) (tc h v)
        (fun _ _ => by simp [term]) (fun _ _ => by rw [term]) n x hr).trans ?_
      unfold u
      gcongr
    refine tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Ico (k : ℝ) (k + 1 : ℝ)))
      (F := fun m x => ‖(P m x).1‖ ^ p) (f := fun x => ‖(wave A v x).1‖ ^ p)
      (fun _ => (∑' n, u n) ^ p)
      (fun m => ((cp m).fst.norm.rpow_const fun _ => Or.inr hp).aestronglyMeasurable)
      (integrableOn_const measure_Ico_lt_top.ne) ?_ ?_
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      apply Real.rpow_le_rpow (norm_nonneg _) _ hp
      exact (norm_fst_le _).trans ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun n _ => bd x hx n).trans (su.sum_le_tsum _ fun n _ => hu n)))
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      have st : Summable (fun n => term A v n x) := su.of_norm_bounded (bd x hx)
      exact (continuous_fst.continuousAt.tendsto.comp st.hasSum.tendsto_sum_nat).norm.rpow_const (Or.inr hp)
  have ls (s : Finset ℤ) : Tendsto (fun m => ∑ k ∈ s, mass A p v k m) atTop
      (𝓝 (∑ k ∈ s, L k)) := tendsto_finsetSum s fun k _ => lim k
  change test A p v ↔ Summable L
  constructor
  · rintro ⟨B,hB⟩
    exact summable_of_sum_le (c := B) pos fun s => le_of_tendsto (ls s) (hB s)
  · intro hs
    refine ⟨(∑' k, L k) + 1, fun s => ?_⟩
    exact ((ls s).eventually (gt_mem_nhds
      ((hs.sum_le_tsum s fun k _ => pos k).trans_lt (lt_add_one _)))).mono
      fun _ he => he.le

private lemma criterion (h : Continuous A) (v : V) {p : ℝ} (hp : 1 < p) :
    test A p v ↔ MemLp (fun x => (wave A v x).1) (ENNReal.ofReal p) volume := by
  let f := fun x => (wave A v x).1
  have cf : Continuous f :=
    (continuous_iff_continuousAt.mpr fun x => (waveDeriv h v x).continuousAt).fst
  have pp : 0 < p := by linarith
  rw [finiteTest h v pp.le]
  rw [← integrable_norm_rpow_iff cf.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr pp) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal pp.le]
  let F := fun x => ‖f x‖ ^ p
  let S := fun k : ℤ => Ico (k : ℝ) (k + 1 : ℝ)
  have mem (k : ℤ) (x : ℝ) : x ∈ S k ↔ ⌊x⌋ = k := Int.floor_eq_iff.symm
  have cover : ⋃ k, S k = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨⌊x⌋,(mem _ _).mpr rfl⟩
  have dis : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (((mem i x).mp hi).symm.trans ((mem j x).mp hj))
  change (Summable fun k => ∫ x in S k, F x) ↔ Integrable F volume
  constructor
  · intro hs
    have cF : Continuous F := cf.norm.rpow_const fun _ => Or.inr pp.le
    have e : (fun x => ‖F x‖) = F := by
      funext x
      exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    have hi : IntegrableOn F (⋃ k, S k) volume :=
      integrableOn_iUnion_of_summable_integral_norm
        (fun _ => cF.integrableOn_Icc.mono_set Ico_subset_Icc_self)
        (by simp_rw [show ∀ x, ‖F x‖ = F x from congrFun e]; exact hs)
    simpa [cover] using hi
  · intro hi
    exact (hasSum_integral_iUnion (s := S) (fun _ => measurableSet_Ico) dis hi.integrableOn).summable

private lemma nz (x : ℝ) : 1 + (x : ℂ)^2 ≠ 0 := by
  exact_mod_cast (show 1 + x^2 ≠ 0 by positivity)

variable {a z : ℂ} {b : ℝ}

private lemma mc (a : ℂ) (b : ℝ) (z : ℂ) : Continuous (matrix a b z) := by
  let P := ContinuousLinearMap.fst ℝ ℂ ℂ
  let Q := ContinuousLinearMap.snd ℝ ℂ ℂ
  have cd : Continuous fun x : ℝ => 1 + (x : ℂ)^2 := by fun_prop
  have cf : Continuous fun x : ℝ => (b : ℂ) * x^2 - z := by fun_prop
  have cg : Continuous fun x : ℝ => a * x := by fun_prop
  exact (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := V) (F := ℂ) (G := ℂ) ℝ).continuous.comp
    ((continuous_const (y := Q)).prodMk (((cf.div cd nz).smul (continuous_const (y := P))).add
      ((cg.div cd nz).smul (continuous_const (y := Q)))))

private lemma action (x : ℝ) (u w : ℂ) :
    matrix a b z x (u,w) = (w, ((b : ℂ)*x^2-z)/(1+(x : ℂ)^2)*u +
      (a*x)/(1+(x : ℂ)^2)*w) := rfl

private lemma algebraic (x : ℝ) (u w d : ℂ) :
    -(1 + (x : ℂ)^2) * d + a * x * w + b * (x : ℂ)^2 * u - z * u = 0 ↔
    d = ((b : ℂ)*x^2-z)/(1+(x : ℂ)^2)*u + (a*x)/(1+(x : ℂ)^2)*w := by
  field_simp [nz x]
  constructor <;> intro h <;> linear_combination -h

private lemma first {f : ℝ → V} (df : ∀ x, HasDerivAt f (matrix a b z x (f x)) x)
    (x : ℝ) : HasDerivAt (fun t => (f t).1) (f x).2 x :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (df x)

private lemma second {f : ℝ → V} (df : ∀ x, HasDerivAt f (matrix a b z x (f x)) x)
    (x : ℝ) : HasDerivAt (fun t => (f t).2) (matrix a b z x (f x)).2 x :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (df x)

private lemma reflect {f : ℝ → V} (df : ∀ x, HasDerivAt f (matrix a b z x (f x)) x)
    (x : ℝ) : HasDerivAt (fun t => ((f (-t)).1, -(f (-t)).2))
      (matrix a b z x ((f (-x)).1, -(f (-x)).2)) x := by
  have d := ((first df (-x)).scomp x (hasDerivAt_id' x).neg).prodMk
    ((second df (-x)).scomp x (hasDerivAt_id' x).neg).neg
  convert d using 1
  all_goals simp [matrix, Function.comp_def]
  <;> ring


private lemma scaleState {f : ℝ → V} (df : ∀ x, HasDerivAt f (matrix a b z x (f x)) x)
    (c : ℂ) (x : ℝ) : HasDerivAt (c • f) (matrix a b z x ((c • f) x)) x := by
  have e : matrix a b z x (c • f x) = c • matrix a b z x (f x) := by
    simp [matrix]
    ring
  rw [Pi.smul_apply, e]
  exact (df x).const_smul c

private lemma normalized {f : ℝ → V} (df : ∀ x, HasDerivAt f (matrix a b z x (f x)) x)
    {p : ℝ} (hp : 1 < p) (hf : MemLp (fun x => (f x).1) (ENNReal.ofReal p) volume)
    (c : ℂ) (v : V) (hv : c • f 0 = v) : test (matrix a b z) p v := by
  have d := scaleState df c
  rw [criterion (mc a b z) v hp, unique (mc a b z) (waveDeriv (mc a b z) v) d
    ((init _ _).trans hv.symm)]
  exact hf.const_smul c

private lemma state {f : ℝ → ℂ} (hf : solves a b z f) (x : ℝ) :
    HasDerivAt (fun t => (f t, deriv f t)) (matrix a b z x (f x, deriv f x)) x := by
  rw [action, ← (algebraic x _ _ _).mp (hf.2.2 x)]
  exact (hf.1 x).hasDerivAt.prodMk (hf.2.1 x).hasDerivAt

private lemma canonical (a : ℂ) (b : ℝ) (z : ℂ) (v : V) :
    let f := fun x => (wave (matrix a b z) v x).1
    solves a b z f ∧ (f 0, deriv f 0) = v := by
  let W := wave (matrix a b z) v
  have d := waveDeriv (mc a b z) v
  have e : deriv (fun x => (W x).1) = fun x => (W x).2 :=
    funext fun x => (first d x).deriv
  change solves a b z (fun x => (W x).1) ∧ ((W 0).1, deriv (fun x => (W x).1) 0) = v
  refine ⟨⟨fun x => (first d x).differentiableAt, ?_, ?_⟩, ?_⟩
  · rw [e]
    exact fun x => (second d x).differentiableAt
  · intro x
    rw [e, algebraic]
    exact (second d x).deriv
  · rw [e]
    exact init _ _

private lemma same {f g : ℝ → ℂ} (hf : solves a b z f) (hg : solves a b z g)
    (e : (f 0, deriv f 0) = (g 0, deriv g 0)) : f = g := by
  have he := unique (mc a b z) (state hf) (state hg) e
  exact funext fun x => congrArg Prod.fst (congrFun he x)

private lemma dataTest {f : ℝ → ℂ} (hf : solves a b z f) {p : ℝ} (hp : 1 < p) :
    MemLp f (ENNReal.ofReal p) volume ↔
      (f 0 ≠ 0 → test (matrix a b z) p (1,0)) ∧
      (deriv f 0 ≠ 0 → test (matrix a b z) p (0,1)) := by
  let F := fun x => (f x, deriv f x)
  have d : ∀ x, HasDerivAt F (matrix a b z x (F x)) x := state hf
  constructor
  · intro hl
    let G := fun x => ((F (-x)).1, -(F (-x)).2)
    have dg : ∀ x, HasDerivAt G (matrix a b z x (G x)) x := reflect d
    have hg := hl.comp_measurePreserving (Measure.measurePreserving_neg volume)
    constructor
    · intro h0
      have ds (x : ℝ) : HasDerivAt (F + G) (matrix a b z x ((F + G) x)) x := by
        rw [Pi.add_apply, map_add]
        exact (d x).add (dg x)
      apply normalized ds hp (hl.add hg) (2 * f 0)⁻¹
      ext1 <;> simp [F,G, ← two_mul]
      rw [← mul_inv_rev, inv_mul_cancel₀ (mul_ne_zero (by norm_num) h0)]
    · intro h0
      have ds (x : ℝ) : HasDerivAt (F - G) (matrix a b z x ((F - G) x)) x := by
        rw [Pi.sub_apply, map_sub]
        exact (d x).sub (dg x)
      apply normalized ds hp (hl.sub hg) (2 * deriv f 0)⁻¹
      ext1 <;> simp [F,G, ← two_mul]
      rw [← mul_inv_rev, inv_mul_cancel₀ (mul_ne_zero (by norm_num) h0)]
  · rintro ⟨he,ho⟩
    let W := wave (matrix a b z)
    let H := f 0 • W (1,0) + deriv f 0 • W (0,1)
    have h := mc a b z
    have dh (x : ℝ) : HasDerivAt H (matrix a b z x (H x)) x := by
      unfold H W
      rw [Pi.add_apply, map_add]
      exact (scaleState (waveDeriv h (1,0)) (f 0) x).add
        (scaleState (waveDeriv h (0,1)) (deriv f 0) x)
    have eq := unique h d dh (by ext1 <;> simp [F,H,W,init])
    have aux (c : ℂ) (v : V) (ht : c ≠ 0 → test (matrix a b z) p v) :
        MemLp (c • fun x => (W v x).1) (ENNReal.ofReal p) volume := by
      by_cases hc : c = 0
      · rw [hc, zero_smul]
        exact MemLp.zero
      exact ((criterion h v hp).mp (ht hc)).const_smul c
    change MemLp (fun x => (F x).1) _ _
    rw [eq]
    exact (aux _ _ he).add (aux _ _ ho)

end
end OMA.S_mo_153420

open OMA.S_mo_153420

theorem OMA.solution : type_of% @OMA.S_mo_153420.main := by
  intro a b p z _ _ hp
  refine ⟨?_, ?_, fun _ hf => dataTest hf hp⟩
  · constructor
    · rintro ⟨f,hn,hl,hf⟩
      obtain ⟨he,ho⟩ := (dataTest hf hp).mp hl
      by_cases h0 : f 0 = 0
      · right
        apply ho
        intro hd
        have dz (x : ℝ) : HasDerivAt (fun _ => (0 : V))
            (OMA.S_mo_153420.matrix a b z x 0) x := by
          rw [map_zero]
          exact hasDerivAt_const _ _
        have e := unique (mc a b z) (state hf) dz (by simp [h0,hd])
        exact hn (funext fun x => congrArg Prod.fst (congrFun e x))
      exact Or.inl (he h0)
    · intro ht
      obtain ⟨v,hv,tv⟩ : ∃ v : V, v ≠ 0 ∧ test (OMA.S_mo_153420.matrix a b z) p v := by
        rcases ht with ht | ht
        · exact ⟨(1,0),by simp,ht⟩
        · exact ⟨(0,1),by simp,ht⟩
      obtain ⟨hf,hi⟩ := canonical a b z v
      refine ⟨_, ?_, (criterion (mc a b z) v hp).mp tv, hf⟩
      intro hz
      apply hv
      rw [← hi, hz]
      simp
  · intro v
    obtain ⟨hf,hi⟩ := canonical a b z v
    exact ⟨_, ⟨hf,hi⟩, fun _ hg => same hg.1 hf (hg.2.trans hi.symm)⟩
