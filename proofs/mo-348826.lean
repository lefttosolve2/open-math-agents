import OMAStatements.S_mo_348826

namespace MO348826

open MeasureTheory Set Filter Topology
open OMA.S_mo_348826

abbrev CInf : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ## Part 1: Coordinates, Directional Derivatives, Commutativity, and Leibniz Rule -/

/-- Construct a point in `Plane = EuclideanSpace ℝ (Fin 2)` from real coordinates `(x, y)`. -/
noncomputable def mkP (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

/-- Closed square `[-r, r] × [-r, r]` in `Plane`. -/
def sqSet (r : ℝ) : Set Plane := {p | |p.ofLp 0| ≤ r ∧ |p.ofLp 1| ≤ r}

lemma mkP_ofLp_zero (x y : ℝ) : (mkP x y).ofLp 0 = x := rfl
lemma mkP_ofLp_one (x y : ℝ) : (mkP x y).ofLp 1 = y := rfl

lemma mkP_zero_zero : mkP 0 0 = (0 : Plane) := by
  ext i; fin_cases i <;> rfl

lemma norm_sq_mkP (x y : ℝ) : ‖mkP x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [mkP]

lemma sqSet_subset_ball {r R : ℝ} (hr : 0 ≤ r) (h : 2 * r ≤ R) (hR : 0 < R) :
    sqSet r ⊆ Metric.ball (0 : Plane) R := by
  intro p hp
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖p‖ ^ 2 ≤ 2 * r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : (p.ofLp 0) ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hp.1]
    have h1 : (p.ofLp 1) ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hp.2]
    linarith
  have hlt : 2 * r ^ 2 < R ^ 2 := by nlinarith
  nlinarith [norm_nonneg p]

lemma mem_sqSet_mkP {r x y : ℝ} (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r) :
    mkP x y ∈ sqSet r :=
  ⟨abs_le.mpr hx, abs_le.mpr hy⟩

lemma continuous_mkP : Continuous (fun p : ℝ × ℝ => mkP p.1 p.2) := by
  unfold mkP
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

lemma hasDerivAt_mkP_left (x y : ℝ) :
    HasDerivAt (fun t : ℝ => mkP t y) (axis 0) x := by
  have hL : (fun t : ℝ => mkP t y) = fun t => t • axis 0 + y • axis 1 := by
    ext t i; fin_cases i <;> simp [mkP, axis]
  rw [hL]
  simpa using ((hasDerivAt_id x).smul_const (axis 0)).add_const (y • axis 1)

lemma hasDerivAt_mkP_right (x y : ℝ) :
    HasDerivAt (fun t : ℝ => mkP x t) (axis 1) y := by
  have hL : (fun t : ℝ => mkP x t) = fun t => x • axis 0 + t • axis 1 := by
    ext t i; fin_cases i <;> simp [mkP, axis]
  rw [hL]
  simpa using (((hasDerivAt_id y).smul_const (axis 1)).const_add (x • axis 0))

/-- Derivative along coordinate axis `i : Fin 2`. -/
noncomputable def pD (i : Fin 2) (f : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ f p (axis i)

/-- Iterated coordinate derivative along a list of coordinate axes. -/
noncomputable def derivSeq : List (Fin 2) → (Plane → ℝ) → (Plane → ℝ)
  | [], f => f
  | i :: l, f => pD i (derivSeq l f)

lemma lap_eq_pD (f : Plane → ℝ) (p : Plane) :
    lap f p = pD 0 (pD 0 f) p + pD 1 (pD 1 f) p := by
  unfold lap pD
  exact Fin.sum_univ_two _

lemma contDiffOn_pD {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ CInf f U) (i : Fin 2) :
    ContDiffOn ℝ CInf (pD i f) U := by
  have hfd : ContDiffOn ℝ CInf (fderiv ℝ f) U := by
    have h1 := hf.fderiv_of_isOpen hU (m := CInf) (by simp [CInf])
    simpa [CInf] using h1
  exact ((ContinuousLinearMap.apply ℝ ℝ (axis i)).contDiff.of_le le_top).comp_contDiffOn hfd

lemma contDiffOn_derivSeq {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ CInf f U) (l : List (Fin 2)) :
    ContDiffOn ℝ CInf (derivSeq l f) U := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact contDiffOn_pD hU ih i

lemma pD_add {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 2) :
    pD i (fun q => f q + g q) p = pD i f p + pD i g p := by
  unfold pD
  rw [fderiv_fun_add hf hg]
  rfl

lemma pD_neg {f : Plane → ℝ} {p : Plane} (i : Fin 2) :
    pD i (fun q => -f q) p = -pD i f p := by
  unfold pD
  rw [fderiv_fun_neg]
  rfl

lemma pD_mul {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 2) :
    pD i (fun q => f q * g q) p = pD i f p * g p + f p * pD i g p := by
  unfold pD
  rw [fderiv_fun_mul hf hg]
  change f p * fderiv ℝ g p (axis i) + g p * fderiv ℝ f p (axis i) = _
  ring

lemma pD_congr_of_eqOn {f g : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hfg : EqOn f g U) {p : Plane} (hp : p ∈ U) (i : Fin 2) :
    pD i f p = pD i g p := by
  unfold pD
  have hev : f =ᶠ[𝓝 p] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hp, hfg⟩
  rw [hev.fderiv_eq]

lemma derivSeq_congr_of_eqOn {f g : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hfg : EqOn f g U) (l : List (Fin 2)) :
    EqOn (derivSeq l f) (derivSeq l g) U := by
  induction l with
  | nil => exact hfg
  | cons i l ih =>
    intro p hp
    exact pD_congr_of_eqOn hU ih hp i

lemma pD_comm {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ CInf f U) {p : Plane} (hp : p ∈ U) (i j : Fin 2) :
    pD i (pD j f) p = pD j (pD i f) p := by
  have hca : ContDiffAt ℝ CInf f p := hf.contDiffAt (hU.mem_nhds hp)
  have hsymm := hca.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf.fderiv_of_isOpen hU (m := CInf) (by simp [CInf])).contDiffAt
      (hU.mem_nhds hp)).differentiableAt (by simp [CInf])
  have h1 : ∀ a b : Fin 2, pD a (pD b f) p = fderiv ℝ (fderiv ℝ f) p (axis a) (axis b) := by
    intro a b
    unfold pD
    have hcomp : HasFDerivAt (fun q => (ContinuousLinearMap.apply ℝ ℝ (axis b)) (fderiv ℝ f q))
        ((ContinuousLinearMap.apply ℝ ℝ (axis b)).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ (axis b)).hasFDerivAt.comp p hfd.hasFDerivAt
    change (fderiv ℝ (fun q => (ContinuousLinearMap.apply ℝ ℝ (axis b)) (fderiv ℝ f q)) p) (axis a) = _
    rw [hcomp.fderiv]
    rfl
  rw [h1 i j, h1 j i]
  exact hsymm.eq (axis i) (axis j)

lemma pD_lap {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ CInf f U) {p : Plane} (hp : p ∈ U) (i : Fin 2) :
    pD i (lap f) p = lap (pD i f) p := by
  have h00 : ContDiffOn ℝ CInf (pD 0 (pD 0 f)) U := contDiffOn_pD hU (contDiffOn_pD hU hf 0) 0
  have h11 : ContDiffOn ℝ CInf (pD 1 (pD 1 f)) U := contDiffOn_pD hU (contDiffOn_pD hU hf 1) 1
  have heq : EqOn (lap f) (fun q => pD 0 (pD 0 f) q + pD 1 (pD 1 f) q) U :=
    fun q _ => lap_eq_pD f q
  rw [pD_congr_of_eqOn hU heq hp i,
      pD_add (h00.differentiableOn (by simp [CInf]) p hp |>.differentiableAt (hU.mem_nhds hp))
             (h11.differentiableOn (by simp [CInf]) p hp |>.differentiableAt (hU.mem_nhds hp)) i,
      lap_eq_pD]
  have hc0 : pD i (pD 0 (pD 0 f)) p = pD 0 (pD 0 (pD i f)) p := by
    rw [pD_comm hU (contDiffOn_pD hU hf 0) hp i 0]
    have hcongr : EqOn (pD i (pD 0 f)) (pD 0 (pD i f)) U := fun q hq => pD_comm hU hf hq i 0
    rw [pD_congr_of_eqOn hU hcongr hp 0]
  have hc1 : pD i (pD 1 (pD 1 f)) p = pD 1 (pD 1 (pD i f)) p := by
    rw [pD_comm hU (contDiffOn_pD hU hf 1) hp i 1]
    have hcongr : EqOn (pD i (pD 1 f)) (pD 1 (pD i f)) U := fun q hq => pD_comm hU hf hq i 1
    rw [pD_congr_of_eqOn hU hcongr hp 1]
  rw [hc0, hc1]

lemma derivSeq_lap {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ CInf f U) (l : List (Fin 2)) :
    EqOn (derivSeq l (lap f)) (lap (derivSeq l f)) U := by
  induction l with
  | nil => intro p _; rfl
  | cons i l ih =>
    intro p hp
    change pD i (derivSeq l (lap f)) p = lap (pD i (derivSeq l f)) p
    rw [pD_congr_of_eqOn hU ih hp i, pD_lap hU (contDiffOn_derivSeq hU hf l) hp i]

/-- List of pairs of multi-indices for the Leibniz expansion of `derivSeq l (v * g)`. -/
def leibnizPairs : List (Fin 2) → List (List (Fin 2) × List (Fin 2))
  | [] => [([], [])]
  | i :: l =>
    (leibnizPairs l).flatMap (fun pq => [(i :: pq.1, pq.2), (pq.1, i :: pq.2)])

lemma leibnizPairs_length (l : List (Fin 2)) :
    (leibnizPairs l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp [leibnizPairs, List.length_flatMap, ih, pow_succ, mul_comm]

lemma leibnizPairs_mem_length {l : List (Fin 2)} {pq : List (Fin 2) × List (Fin 2)}
    (hpq : pq ∈ leibnizPairs l) :
    pq.1.length + pq.2.length = l.length := by
  induction l generalizing pq with
  | nil =>
    simp [leibnizPairs] at hpq
    rw [hpq]; rfl
  | cons i l ih =>
    simp only [leibnizPairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with ⟨⟨a, b⟩, hab, rfl | rfl⟩
    · have h := ih hab; dsimp only at h; simp only [List.length_cons]; omega
    · have h := ih hab; dsimp only at h; simp only [List.length_cons]; omega

lemma derivSeq_mul_eq {U : Set Plane} (hU : IsOpen U) {v g : Plane → ℝ}
    (hv : ContDiffOn ℝ CInf v U) (hg : ContDiffOn ℝ CInf g U) (l : List (Fin 2)) :
    EqOn (derivSeq l (fun q => v q * g q))
      (fun q => ((leibnizPairs l).map (fun pq => derivSeq pq.1 v q * derivSeq pq.2 g q)).sum) U := by
  induction l with
  | nil =>
    intro p _; simp [derivSeq, leibnizPairs]
  | cons i l ih =>
    intro p hp
    change pD i (derivSeq l (fun q => v q * g q)) p = _
    rw [pD_congr_of_eqOn hU ih hp i]
    have hsum_deriv : ∀ (T : List (List (Fin 2) × List (Fin 2))),
        pD i (fun q => (T.map (fun pq => derivSeq pq.1 v q * derivSeq pq.2 g q)).sum) p =
        (T.flatMap (fun pq => [(i :: pq.1, pq.2), (pq.1, i :: pq.2)])
          |>.map (fun pq => derivSeq pq.1 v p * derivSeq pq.2 g p)).sum := by
      intro T
      induction T with
      | nil => simp [pD]
      | cons pq ts iht =>
        have hd1 : DifferentiableAt ℝ (fun q => derivSeq pq.1 v q * derivSeq pq.2 g q) p :=
          ((contDiffOn_derivSeq hU hv pq.1).contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp [CInf])).mul
          ((contDiffOn_derivSeq hU hg pq.2).contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp [CInf]))
        have hd2 : DifferentiableAt ℝ (fun q => (ts.map (fun ab => derivSeq ab.1 v q * derivSeq ab.2 g q)).sum) p := by
          clear iht hd1 pq
          induction ts with
          | nil => exact differentiableAt_const 0
          | cons ab rs ihr =>
            simp only [List.map_cons, List.sum_cons]
            exact (((contDiffOn_derivSeq hU hv ab.1).contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp [CInf])).mul
              ((contDiffOn_derivSeq hU hg ab.2).contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp [CInf]))).add ihr
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
          List.map_nil, List.sum_nil, add_zero]
        rw [pD_add hd1 hd2 i, iht,
            pD_mul ((contDiffOn_derivSeq hU hv pq.1).contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp [CInf]))
                   ((contDiffOn_derivSeq hU hg pq.2).contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp [CInf])) i]
        rfl
    exact hsum_deriv (leibnizPairs l)

/-- Bound on `‖iteratedFDeriv ℝ j f x‖` in terms of coordinate derivatives `derivSeq`. -/
lemma iteratedFDeriv_apply_axis {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ CInf f U) (j : ℕ) :
    ∀ (s : Fin j → Fin 2), EqOn (fun x => iteratedFDeriv ℝ j f x (fun r => axis (s r)))
      (derivSeq (List.ofFn s) f) U := by
  induction j with
  | zero =>
    intro s x _
    simp [derivSeq]
  | succ j ih =>
    intro s x hx
    dsimp only
    rw [iteratedFDeriv_succ_apply_left]
    have hfun : (fun y => iteratedFDeriv ℝ j f y (fun r : Fin j => axis (s r.succ))) =ᶠ[𝓝 x]
        derivSeq (List.ofFn (fun r : Fin j => s r.succ)) f :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, ih (fun r => s r.succ)⟩
    have hfd : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
      ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := 1)
        (by change (((1 : ℕ∞) + (j : ℕ∞) : ℕ∞) : WithTop ℕ∞) ≤ CInf; exact WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
    let ev : (Plane [×j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Plane) ℝ (fun r : Fin j => axis (s r.succ))
    have hcomp : HasFDerivAt (fun y => ev (iteratedFDeriv ℝ j f y))
        (ev.comp (fderiv ℝ (iteratedFDeriv ℝ j f) x)) x :=
      ev.hasFDerivAt.comp x hfd.hasFDerivAt
    have hval : (fderiv ℝ (iteratedFDeriv ℝ j f) x (axis (s 0))) (fun r : Fin j => axis (s r.succ)) =
        fderiv ℝ (fun y => iteratedFDeriv ℝ j f y (fun r : Fin j => axis (s r.succ))) x (axis (s 0)) := by
      change _ = (fderiv ℝ (fun y => ev (iteratedFDeriv ℝ j f y)) x) (axis (s 0))
      rw [hcomp.fderiv]; rfl
    have htail : (Fin.tail (fun r : Fin (j + 1) => axis (s r))) = fun r : Fin j => axis (s r.succ) := rfl
    rw [htail, hval, hfun.fderiv_eq, List.ofFn_succ]
    rfl

lemma norm_iteratedFDeriv_le_sum_derivSeq {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ CInf f U) (j : ℕ) {x : Plane} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ ∑ s : Fin j → Fin 2, |derivSeq (List.ofFn s) f x| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ?_
  intro v
  have hdecomp : ∀ (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Plane) ℝ) (v : Fin j → Plane),
      |L v| ≤ (∑ s : Fin j → Fin 2, |L (fun r => axis (s r))|) * ∏ r : Fin j, ‖v r‖ := by
    intro L v
    have hv_eq : ∀ r : Fin j, v r = ∑ c : Fin 2, (v r).ofLp c • axis c := by
      intro r; ext i; fin_cases i <;> simp [axis, Fin.sum_univ_two]
    have hL_eq : L v = ∑ s : Fin j → Fin 2, (∏ r : Fin j, (v r).ofLp (s r)) * L (fun r => axis (s r)) := by
      conv_lhs => rw [show v = fun r => ∑ c : Fin 2, (v r).ofLp c • axis c from funext hv_eq]
      rw [L.map_sum_finset]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [L.map_smul_univ, smul_eq_mul]
    rw [hL_eq]
    calc |∑ s : Fin j → Fin 2, (∏ r : Fin j, (v r).ofLp (s r)) * L (fun r => axis (s r))|
        ≤ ∑ s : Fin j → Fin 2, |(∏ r : Fin j, (v r).ofLp (s r)) * L (fun r => axis (s r))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin j → Fin 2, (∏ r : Fin j, ‖v r‖) * |L (fun r => axis (s r))| := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          rw [abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun r _ => ?_)
          exact PiLp.norm_apply_le (v r) (s r)
      _ = (∑ s : Fin j → Fin 2, |L (fun r => axis (s r))|) * ∏ r : Fin j, ‖v r‖ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun s _ => mul_comm _ _)
  have h1 := hdecomp (iteratedFDeriv ℝ j f x) v
  simp_rw [iteratedFDeriv_apply_axis hU hf j _ hx] at h1
  simpa [Real.norm_eq_abs] using h1

/-! ## Part 2: Elementary 2D Calculus on Squares (IBP, Caccioppoli, Pointwise Bound) -/

/-- Iterated Riemann/Bochner integral over the square `[-r, r] × [-r, r]`. -/
noncomputable def sqInt (r : ℝ) (f : Plane → ℝ) : ℝ :=
  ∫ x in (-r)..r, ∫ y in (-r)..r, f (mkP x y)

lemma intervalIntegrable_slice_y {r : ℝ} (hr : 0 ≤ r) {f : Plane → ℝ}
    (hf : ContinuousOn f (sqSet r)) {x : ℝ} (hx : x ∈ uIcc (-r) r) :
    IntervalIntegrable (fun y => f (mkP x y)) volume (-r) r := by
  rw [uIcc_of_le (by linarith)] at hx
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by linarith)]
  exact hf.comp (continuous_mkP.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun y hy => mem_sqSet_mkP hx hy)

lemma continuousOn_slice_y_integral {r : ℝ} (hr : 0 ≤ r) {f : Plane → ℝ}
    (hf : ContinuousOn f (sqSet r)) :
    ContinuousOn (fun x => ∫ y in (-r)..r, f (mkP x y)) (Icc (-r) r) := by
  have hcont_g : ContinuousOn (fun p : ℝ × ℝ => f (mkP p.1 p.2)) (Icc (-r) r ×ˢ Icc (-r) r) :=
    hf.comp continuous_mkP.continuousOn (fun p hp => mem_sqSet_mkP hp.1 hp.2)
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => f (mkP p.1 p.2)) (Icc (-r) r ×ˢ Icc (-r) r) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont_g
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hden : 0 < 2 * r + 1 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * r + 1)) (div_pos hε hden)
  refine ⟨δ, hδ_pos, fun x' hx' hxx' => ?_⟩
  have hx_u : x ∈ uIcc (-r) r := by rwa [uIcc_of_le (by linarith)]
  have hx'_u : x' ∈ uIcc (-r) r := by rwa [uIcc_of_le (by linarith)]
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (intervalIntegrable_slice_y hr hf hx'_u) (intervalIntegrable_slice_y hr hf hx_u)]
  have hle : ‖∫ y in (-r)..r, (f (mkP x' y) - f (mkP x y))‖ ≤ (ε / (2 * r + 1)) * |r - (-r)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => ?_)
    rw [uIoc_of_le (by linarith)] at hy
    have hyI : y ∈ Icc (-r) r := ⟨le_of_lt hy.1, hy.2⟩
    have hdist : dist (x', y) (x, y) < δ := by
      rw [Prod.dist_eq, dist_self]
      simpa [max_eq_left (dist_nonneg)] using hxx'
    have h1 := hδ (x', y) ⟨hx', hyI⟩ (x, y) ⟨hx, hyI⟩ hdist
    rw [Real.dist_eq] at h1
    exact le_of_lt (by simpa [Real.norm_eq_abs] using h1)
  rw [Real.norm_eq_abs] at hle
  have habs : |r - (-r)| = 2 * r := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
  rw [habs] at hle
  have hlt : (ε / (2 * r + 1)) * (2 * r) < ε := by
    have : (ε / (2 * r + 1)) * (2 * r) < (ε / (2 * r + 1)) * (2 * r + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden)
    rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at this
  exact lt_of_le_of_lt hle hlt

lemma sqInt_add {r : ℝ} (hr : 0 ≤ r) {f g : Plane → ℝ}
    (hf : ContinuousOn f (sqSet r)) (hg : ContinuousOn g (sqSet r)) :
    sqInt r (fun p => f p + g p) = sqInt r f + sqInt r g := by
  unfold sqInt
  have hinner : ∀ x ∈ uIcc (-r) r,
      ∫ y in (-r)..r, (f (mkP x y) + g (mkP x y)) =
        (∫ y in (-r)..r, f (mkP x y)) + (∫ y in (-r)..r, g (mkP x y)) := fun x hx =>
    intervalIntegral.integral_add (intervalIntegrable_slice_y hr hf hx)
      (intervalIntegrable_slice_y hr hg hx)
  rw [intervalIntegral.integral_congr hinner]
  refine intervalIntegral.integral_add ?_ ?_
  · exact (continuousOn_slice_y_integral hr hf).intervalIntegrable_of_Icc (by linarith)
  · exact (continuousOn_slice_y_integral hr hg).intervalIntegrable_of_Icc (by linarith)

lemma sqInt_const_mul {r : ℝ} (c : ℝ) (f : Plane → ℝ) :
    sqInt r (fun p => c * f p) = c * sqInt r f := by
  unfold sqInt
  simp_rw [intervalIntegral.integral_const_mul]

lemma sqInt_neg {r : ℝ} (f : Plane → ℝ) :
    sqInt r (fun p => -f p) = -sqInt r f := by
  unfold sqInt
  simp_rw [intervalIntegral.integral_neg]

lemma sqInt_nonneg {r : ℝ} (hr : 0 ≤ r) {f : Plane → ℝ} (hf : ∀ p ∈ sqSet r, 0 ≤ f p) :
    0 ≤ sqInt r f := by
  unfold sqInt
  refine intervalIntegral.integral_nonneg (by linarith) (fun x hx => ?_)
  exact intervalIntegral.integral_nonneg (by linarith) (fun y hy => hf _ (mem_sqSet_mkP hx hy))

lemma sqInt_mono_fun {r : ℝ} (hr : 0 ≤ r) {f g : Plane → ℝ}
    (hf : ContinuousOn f (sqSet r)) (hg : ContinuousOn g (sqSet r))
    (hfg : ∀ p ∈ sqSet r, f p ≤ g p) :
    sqInt r f ≤ sqInt r g := by
  unfold sqInt
  refine intervalIntegral.integral_mono_on (by linarith)
    ((continuousOn_slice_y_integral hr hf).intervalIntegrable_of_Icc (by linarith))
    ((continuousOn_slice_y_integral hr hg).intervalIntegrable_of_Icc (by linarith)) (fun x hx => ?_)
  have hxu : x ∈ uIcc (-r) r := by rwa [uIcc_of_le (by linarith)]
  exact intervalIntegral.integral_mono_on (by linarith)
    (intervalIntegrable_slice_y hr hf hxu) (intervalIntegrable_slice_y hr hg hxu)
    (fun y hy => hfg _ (mem_sqSet_mkP hx hy))

lemma sqInt_mono_radius {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) {f : Plane → ℝ}
    (hf : ContinuousOn f (sqSet r₂)) (hnn : ∀ p ∈ sqSet r₂, 0 ≤ f p) :
    sqInt r₁ f ≤ sqInt r₂ f := by
  have hr₂ : 0 ≤ r₂ := le_trans hr₁ h12
  have hsub : sqSet r₁ ⊆ sqSet r₂ := fun p hp => ⟨le_trans hp.1 h12, le_trans hp.2 h12⟩
  unfold sqInt
  have h1 : ∫ x in (-r₁)..r₁, ∫ y in (-r₁)..r₁, f (mkP x y) ≤
      ∫ x in (-r₁)..r₁, ∫ y in (-r₂)..r₂, f (mkP x y) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuousOn_slice_y_integral hr₁ (hf.mono hsub)).intervalIntegrable_of_Icc (by linarith))
      (((continuousOn_slice_y_integral hr₂ hf).mono (Icc_subset_Icc (by linarith) h12)).intervalIntegrable_of_Icc (by linarith))
      (fun x hx => ?_)
    have hx2 : x ∈ Icc (-r₂) r₂ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx2u : x ∈ uIcc (-r₂) r₂ := by rwa [uIcc_of_le (by linarith)]
    have hint2 : IntervalIntegrable (fun y => f (mkP x y)) volume (-r₂) r₂ :=
      intervalIntegrable_slice_y hr₂ hf hx2u
    have hint_l : IntervalIntegrable (fun y => f (mkP x y)) volume (-r₂) (-r₁) :=
      hint2.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
        (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
    have hint_m : IntervalIntegrable (fun y => f (mkP x y)) volume (-r₁) r₁ :=
      intervalIntegrable_slice_y hr₁ (hf.mono hsub) (by rwa [uIcc_of_le (by linarith)])
    have hint_r : IntervalIntegrable (fun y => f (mkP x y)) volume r₁ r₂ :=
      hint2.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
        (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))
    have hsplit : (∫ y in (-r₂)..r₂, f (mkP x y)) =
        (∫ y in (-r₂)..(-r₁), f (mkP x y)) + (∫ y in (-r₁)..r₁, f (mkP x y)) +
        (∫ y in r₁..r₂, f (mkP x y)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint_l hint_m,
          intervalIntegral.integral_add_adjacent_intervals (hint_l.trans hint_m) hint_r]
    have hnl : 0 ≤ ∫ y in (-r₂)..(-r₁), f (mkP x y) :=
      intervalIntegral.integral_nonneg (by linarith) (fun y hy =>
        hnn _ (mem_sqSet_mkP hx2 ⟨hy.1, by linarith [hy.2]⟩))
    have hnr : 0 ≤ ∫ y in r₁..r₂, f (mkP x y) :=
      intervalIntegral.integral_nonneg (by linarith) (fun y hy =>
        hnn _ (mem_sqSet_mkP hx2 ⟨by linarith [hy.1], hy.2⟩))
    linarith
  have h2 : ∫ x in (-r₁)..r₁, ∫ y in (-r₂)..r₂, f (mkP x y) ≤
      ∫ x in (-r₂)..r₂, ∫ y in (-r₂)..r₂, f (mkP x y) := by
    have hF := continuousOn_slice_y_integral hr₂ hf
    have hint_l : IntervalIntegrable (fun x => ∫ y in (-r₂)..r₂, f (mkP x y)) volume (-r₂) (-r₁) :=
      (hF.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hint_m : IntervalIntegrable (fun x => ∫ y in (-r₂)..r₂, f (mkP x y)) volume (-r₁) r₁ :=
      (hF.mono (Icc_subset_Icc (by linarith) h12)).intervalIntegrable_of_Icc (by linarith)
    have hint_r : IntervalIntegrable (fun x => ∫ y in (-r₂)..r₂, f (mkP x y)) volume r₁ r₂ :=
      (hF.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
    have hsplit : (∫ x in (-r₂)..r₂, ∫ y in (-r₂)..r₂, f (mkP x y)) =
        (∫ x in (-r₂)..(-r₁), ∫ y in (-r₂)..r₂, f (mkP x y)) +
        (∫ x in (-r₁)..r₁, ∫ y in (-r₂)..r₂, f (mkP x y)) +
        (∫ x in r₁..r₂, ∫ y in (-r₂)..r₂, f (mkP x y)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint_l hint_m,
          intervalIntegral.integral_add_adjacent_intervals (hint_l.trans hint_m) hint_r]
    have hnl : 0 ≤ ∫ x in (-r₂)..(-r₁), ∫ y in (-r₂)..r₂, f (mkP x y) :=
      intervalIntegral.integral_nonneg (by linarith) (fun x hx =>
        intervalIntegral.integral_nonneg (by linarith) (fun y hy =>
          hnn _ (mem_sqSet_mkP ⟨hx.1, by linarith [hx.2]⟩ hy)))
    have hnr : 0 ≤ ∫ x in r₁..r₂, ∫ y in (-r₂)..r₂, f (mkP x y) :=
      intervalIntegral.integral_nonneg (by linarith) (fun x hx =>
        intervalIntegral.integral_nonneg (by linarith) (fun y hy =>
          hnn _ (mem_sqSet_mkP ⟨by linarith [hx.1], hx.2⟩ hy)))
    linarith
  exact le_trans h1 h2

lemma sqInt_swap {r : ℝ} (hr : 0 ≤ r) {f : Plane → ℝ} (hf : ContinuousOn f (sqSet r)) :
    sqInt r f = ∫ y in (-r)..r, ∫ x in (-r)..r, f (mkP x y) := by
  unfold sqInt
  simp_rw [intervalIntegral.integral_of_le (show -r ≤ r by linarith)]
  refine MeasureTheory.integral_integral_swap ?_
  have hcont : ContinuousOn (fun p : ℝ × ℝ => f (mkP p.1 p.2)) (Icc (-r) r ×ˢ Icc (-r) r) :=
    hf.comp continuous_mkP.continuousOn (fun p hp => mem_sqSet_mkP hp.1 hp.2)
  have hint : IntegrableOn (fun p : ℝ × ℝ => f (mkP p.1 p.2)) (Ioc (-r) r ×ˢ Ioc (-r) r) volume :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [Measure.prod_restrict]
  exact hint

lemma sqInt_pD0_eq_zero {r : ℝ} (hr : 0 ≤ r) {U : Set Plane} (hU : IsOpen U) (hsub : sqSet r ⊆ U)
    {u : Plane → ℝ} (hu : ContDiffOn ℝ CInf u U)
    (hbdry : ∀ y ∈ Icc (-r) r, u (mkP r y) = 0 ∧ u (mkP (-r) y) = 0) :
    sqInt r (pD 0 u) = 0 := by
  have hcont : ContinuousOn (pD 0 u) (sqSet r) :=
    (contDiffOn_pD hU hu 0).continuousOn.mono hsub
  rw [sqInt_swap hr hcont]
  have hzero : ∀ y ∈ uIcc (-r) r, ∫ x in (-r)..r, pD 0 u (mkP x y) = 0 := by
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    have hderiv : ∀ x ∈ uIcc (-r) r,
        HasDerivAt (fun t : ℝ => u (mkP t y)) (pD 0 u (mkP x y)) x := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      have hdiff : DifferentiableAt ℝ u (mkP x y) :=
        (hu.contDiffAt (hU.mem_nhds (hsub (mem_sqSet_mkP hx hy)))).differentiableAt (by simp [CInf])
      exact hdiff.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_mkP_left x y)
    have hint : IntervalIntegrable (fun x => pD 0 u (mkP x y)) volume (-r) r := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      exact hcont.comp (continuous_mkP.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun x hx => mem_sqSet_mkP hx hy)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        (hbdry y hy).1, (hbdry y hy).2, sub_self]
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

lemma sqInt_pD1_eq_zero {r : ℝ} (hr : 0 ≤ r) {U : Set Plane} (hU : IsOpen U) (hsub : sqSet r ⊆ U)
    {u : Plane → ℝ} (hu : ContDiffOn ℝ CInf u U)
    (hbdry : ∀ x ∈ Icc (-r) r, u (mkP x r) = 0 ∧ u (mkP x (-r)) = 0) :
    sqInt r (pD 1 u) = 0 := by
  have hcont : ContinuousOn (pD 1 u) (sqSet r) :=
    (contDiffOn_pD hU hu 1).continuousOn.mono hsub
  unfold sqInt
  have hzero : ∀ x ∈ uIcc (-r) r, ∫ y in (-r)..r, pD 1 u (mkP x y) = 0 := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hderiv : ∀ y ∈ uIcc (-r) r,
        HasDerivAt (fun t : ℝ => u (mkP x t)) (pD 1 u (mkP x y)) y := by
      intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      have hdiff : DifferentiableAt ℝ u (mkP x y) :=
        (hu.contDiffAt (hU.mem_nhds (hsub (mem_sqSet_mkP hx hy)))).differentiableAt (by simp [CInf])
      exact hdiff.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_mkP_right x y)
    have hint := intervalIntegrable_slice_y hr hcont (by rwa [uIcc_of_le (by linarith)])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        (hbdry x hx).1, (hbdry x hx).2, sub_self]
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- Tensor-product smooth cutoff `φ(x, y) = χ(x) * χ(y)` equal to `1` on `sqSet r₁`, supported inside `sqSet r₂`. -/
lemma exists_sqCutoff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    ∃ φ : Plane → ℝ,
      ContDiff ℝ CInf φ ∧
      (∀ p, 0 ≤ φ p ∧ φ p ≤ 1) ∧
      (∀ p ∈ sqSet r₁, φ p = 1) ∧
      (∀ p, r₂ ≤ |p.ofLp 0| ∨ r₂ ≤ |p.ofLp 1| → φ p = 0) ∧
      (∀ p, r₂ ≤ |p.ofLp 0| ∨ r₂ ≤ |p.ofLp 1| → pD 0 φ p = 0 ∧ pD 1 φ p = 0) := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := r₁
      rOut := (r₁ + r₂) / 2
      rIn_pos := hr₁
      rIn_lt_rOut := by linarith }
  let φ : Plane → ℝ := fun p => b (p.ofLp 0) * b (p.ofLp 1)
  have hφ_cd : ContDiff ℝ CInf φ :=
    ((b.contDiff (n := (⊤ : ℕ∞))).comp
      ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.of_le le_top)).mul
    ((b.contDiff (n := (⊤ : ℕ∞))).comp
      ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.of_le le_top))
  have hzero_open : ∀ p : Plane, (r₁ + r₂) / 2 < |p.ofLp 0| ∨ (r₁ + r₂) / 2 < |p.ofLp 1| → φ p = 0 := by
    intro p hp
    rcases hp with h0 | h1
    · have : b (p.ofLp 0) = 0 := b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact le_of_lt h0)
      simp [φ, this]
    · have : b (p.ofLp 1) = 0 := b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact le_of_lt h1)
      simp [φ, this]
  refine ⟨φ, hφ_cd, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨mul_nonneg b.nonneg b.nonneg, mul_le_one₀ b.le_one b.nonneg b.le_one⟩
  · intro p hp
    have h0 : b (p.ofLp 0) = 1 := b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hp.1)
    have h1 : b (p.ofLp 1) = 1 := b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hp.2)
    simp [φ, h0, h1]
  · intro p hp
    apply hzero_open
    rcases hp with h0 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro p hp
    let V : Set Plane := {q | (r₁ + r₂) / 2 < |q.ofLp 0| ∨ (r₁ + r₂) / 2 < |q.ofLp 1|}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const (continuous_abs.comp (PiLp.continuous_apply 2 _ 0))).union
      (isOpen_lt continuous_const (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)))
    have hpV : p ∈ V := by
      rcases hp with h0 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hEq : EqOn φ (fun _ => 0) V := fun q hq => hzero_open q hq
    exact ⟨by rw [pD_congr_of_eqOn hV_open hEq hpV 0]; simp [pD],
           by rw [pD_congr_of_eqOn hV_open hEq hpV 1]; simp [pD]⟩

/-- Caccioppoli gradient estimate on nested squares `sqSet r₁ ⊂ sqSet r₂`. -/
lemma sqInt_grad_le {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set Plane} (_hU : IsOpen U) (_hsub : sqSet r₂ ⊆ U)
      {h : Plane → ℝ} (_hh : ContDiffOn ℝ CInf h U),
      sqInt r₁ (fun p => (pD 0 h p) ^ 2 + (pD 1 h p) ^ 2) ≤
        C * (sqInt r₂ (fun p => (h p) ^ 2) + sqInt r₂ (fun p => (lap h p) ^ 2)) := by
  obtain ⟨φ, hφ_cd, hφ_bd, hφ_one, hφ_zero, _⟩ := exists_sqCutoff hr₁ h12
  have hr₂ : 0 ≤ r₂ := by linarith
  have hcomp : IsCompact (sqSet r₂) := by
    have heq : sqSet r₂ = (fun p : ℝ × ℝ => mkP p.1 p.2) '' (Icc (-r₂) r₂ ×ˢ Icc (-r₂) r₂) := by
      ext p; constructor
      · intro hp; exact ⟨(p.ofLp 0, p.ofLp 1), ⟨abs_le.mp hp.1, abs_le.mp hp.2⟩, by ext i; fin_cases i <;> rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact mem_sqSet_mkP hx hy
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image continuous_mkP
  have hgrad_cont : Continuous (fun p => (pD 0 φ p) ^ 2 + (pD 1 φ p) ^ 2) := by
    have c0 : Continuous (pD 0 φ) :=
      continuousOn_univ.mp (contDiffOn_pD isOpen_univ hφ_cd.contDiffOn 0).continuousOn
    have c1 : Continuous (pD 1 φ) :=
      continuousOn_univ.mp (contDiffOn_pD isOpen_univ hφ_cd.contDiffOn 1).continuousOn
    fun_prop
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hgrad_cont.continuousOn
  set C : ℝ := 2 * (4 * max M 1 + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {U} hU hsub {h} hh => ?_⟩
  have hh0 : ContDiffOn ℝ CInf (pD 0 h) U := contDiffOn_pD hU hh 0
  have hh1 : ContDiffOn ℝ CInf (pD 1 h) U := contDiffOn_pD hU hh 1
  have hφ0 : ContDiffOn ℝ CInf (pD 0 φ) U := contDiffOn_pD hU hφ_cd.contDiffOn 0
  have hφ1 : ContDiffOn ℝ CInf (pD 1 φ) U := contDiffOn_pD hU hφ_cd.contDiffOn 1
  have hφ2h : ContDiffOn ℝ CInf (fun p => (φ p) ^ 2 * h p) U :=
    (hφ_cd.contDiffOn.pow 2).mul hh
  have hu0 : ContDiffOn ℝ CInf (fun p => (φ p) ^ 2 * h p * pD 0 h p) U := hφ2h.mul hh0
  have hu1 : ContDiffOn ℝ CInf (fun p => (φ p) ^ 2 * h p * pD 1 h p) U := hφ2h.mul hh1
  have hibp0 : sqInt r₂ (pD 0 (fun p => (φ p) ^ 2 * h p * pD 0 h p)) = 0 := by
    refine sqInt_pD0_eq_zero hr₂ hU hsub hu0 (fun y _ => ?_)
    have hz1 : φ (mkP r₂ y) = 0 := hφ_zero _ (Or.inl (by simp [mkP, abs_of_nonneg hr₂]))
    have hz2 : φ (mkP (-r₂) y) = 0 := hφ_zero _ (Or.inl (by simp [mkP, abs_of_nonneg hr₂]))
    simp [hz1, hz2]
  have hibp1 : sqInt r₂ (pD 1 (fun p => (φ p) ^ 2 * h p * pD 1 h p)) = 0 := by
    refine sqInt_pD1_eq_zero hr₂ hU hsub hu1 (fun x _ => ?_)
    have hz1 : φ (mkP x r₂) = 0 := hφ_zero _ (Or.inr (by simp [mkP, abs_of_nonneg hr₂]))
    have hz2 : φ (mkP x (-r₂)) = 0 := hφ_zero _ (Or.inr (by simp [mkP, abs_of_nonneg hr₂]))
    simp [hz1, hz2]
  have hpt : ∀ p ∈ sqSet r₂,
      pD 0 (fun q => (φ q) ^ 2 * h q * pD 0 h q) p +
      pD 1 (fun q => (φ q) ^ 2 * h q * pD 1 h q) p =
      (φ p) ^ 2 * ((pD 0 h p) ^ 2 + (pD 1 h p) ^ 2) +
      2 * φ p * h p * (pD 0 φ p * pD 0 h p + pD 1 φ p * pD 1 h p) +
      (φ p) ^ 2 * h p * lap h p := by
    intro p hp
    have hpU : p ∈ U := hsub hp
    have hdφ : DifferentiableAt ℝ φ p := hφ_cd.differentiable (by simp [CInf]) p
    have hdh : DifferentiableAt ℝ h p := (hh.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp [CInf])
    have hdh0 : DifferentiableAt ℝ (pD 0 h) p := (hh0.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp [CInf])
    have hdh1 : DifferentiableAt ℝ (pD 1 h) p := (hh1.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp [CInf])
    have hdφ2 : DifferentiableAt ℝ (fun q => (φ q) ^ 2) p := hdφ.pow 2
    have hdpφ2 : ∀ i : Fin 2, pD i (fun q => (φ q) ^ 2) p = 2 * φ p * pD i φ p := by
      intro i
      have heq : (fun q => (φ q) ^ 2) = fun q => φ q * φ q := by ext q; ring
      rw [heq, pD_mul hdφ hdφ i]; ring
    rw [pD_mul (hdφ2.fun_mul hdh) hdh0 0, pD_mul hdφ2 hdh 0, hdpφ2 0,
        pD_mul (hdφ2.fun_mul hdh) hdh1 1, pD_mul hdφ2 hdh 1, hdpφ2 1, lap_eq_pD]
    ring
  have hident : sqInt r₂ (fun p =>
      (φ p) ^ 2 * ((pD 0 h p) ^ 2 + (pD 1 h p) ^ 2) +
      2 * φ p * h p * (pD 0 φ p * pD 0 h p + pD 1 φ p * pD 1 h p) +
      (φ p) ^ 2 * h p * lap h p) = 0 := by
    have hcongr : sqInt r₂ (fun p =>
        pD 0 (fun q => (φ q) ^ 2 * h q * pD 0 h q) p +
        pD 1 (fun q => (φ q) ^ 2 * h q * pD 1 h q) p) =
      sqInt r₂ (fun p =>
        (φ p) ^ 2 * ((pD 0 h p) ^ 2 + (pD 1 h p) ^ 2) +
        2 * φ p * h p * (pD 0 φ p * pD 0 h p + pD 1 φ p * pD 1 h p) +
        (φ p) ^ 2 * h p * lap h p) := by
      unfold sqInt
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [uIcc_of_le (by linarith)] at hx
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le (by linarith)] at hy
      exact hpt _ (mem_sqSet_mkP hx hy)
    rw [← hcongr, sqInt_add hr₂
      ((contDiffOn_pD hU hu0 0).continuousOn.mono hsub)
      ((contDiffOn_pD hU hu1 1).continuousOn.mono hsub), hibp0, hibp1, add_zero]
  have hyoung : ∀ p ∈ sqSet r₂,
      (1 / 2 : ℝ) * ((φ p) ^ 2 * ((pD 0 h p) ^ 2 + (pD 1 h p) ^ 2)) ≤
      ((φ p) ^ 2 * ((pD 0 h p) ^ 2 + (pD 1 h p) ^ 2) +
        2 * φ p * h p * (pD 0 φ p * pD 0 h p + pD 1 φ p * pD 1 h p) +
        (φ p) ^ 2 * h p * lap h p) +
      (4 * max M 1 + 1) * ((h p) ^ 2 + (lap h p) ^ 2) := by
    intro p hp
    have hgrad_le : (pD 0 φ p) ^ 2 + (pD 1 φ p) ^ 2 ≤ max M 1 := by
      have h1 := hM p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      exact le_trans h1 (le_max_left M 1)
    have hφ1 : (φ p) ^ 2 ≤ 1 := by nlinarith [(hφ_bd p).1, (hφ_bd p).2]
    have hy0 : - (2 * φ p * h p * (pD 0 φ p * pD 0 h p)) ≤
        (1 / 4 : ℝ) * (φ p * pD 0 h p) ^ 2 + 4 * (pD 0 φ p * h p) ^ 2 := by nlinarith [sq_nonneg ((1 / 2 : ℝ) * (φ p * pD 0 h p) + 2 * (pD 0 φ p * h p))]
    have hy1 : - (2 * φ p * h p * (pD 1 φ p * pD 1 h p)) ≤
        (1 / 4 : ℝ) * (φ p * pD 1 h p) ^ 2 + 4 * (pD 1 φ p * h p) ^ 2 := by nlinarith [sq_nonneg ((1 / 2 : ℝ) * (φ p * pD 1 h p) + 2 * (pD 1 φ p * h p))]
    have hy2 : - ((φ p) ^ 2 * h p * lap h p) ≤ (h p) ^ 2 + (lap h p) ^ 2 := by
      have hφ2_nn : 0 ≤ (φ p) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (h p + lap h p), sq_nonneg (h p - lap h p)]
    have h4 : 4 * (pD 0 φ p * h p) ^ 2 + 4 * (pD 1 φ p * h p) ^ 2 ≤ 4 * max M 1 * (h p) ^ 2 := by
      have : 4 * (pD 0 φ p * h p) ^ 2 + 4 * (pD 1 φ p * h p) ^ 2 =
          4 * ((pD 0 φ p) ^ 2 + (pD 1 φ p) ^ 2) * (h p) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (h p))
    have hM1_nn : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
    nlinarith [sq_nonneg (lap h p), sq_nonneg (φ p * pD 0 h p), sq_nonneg (φ p * pD 1 h p)]
  have hlap_cont : ContinuousOn (lap h) (sqSet r₂) := by
    have h00 := (contDiffOn_pD hU hh0 0).continuousOn.mono hsub
    have h11 := (contDiffOn_pD hU hh1 1).continuousOn.mono hsub
    exact (h00.add h11).congr (fun p _ => lap_eq_pD h p)
  have hcont_lhs : ContinuousOn (fun p => (φ p) ^ 2 * ((pD 0 h p) ^ 2 + (pD 1 h p) ^ 2)) (sqSet r₂) :=
    (hφ_cd.continuous.continuousOn.pow 2).mul ((hh0.continuousOn.mono hsub |>.pow 2).add (hh1.continuousOn.mono hsub |>.pow 2))
  have hcont_mid : ContinuousOn (fun p =>
      (φ p) ^ 2 * ((pD 0 h p) ^ 2 + (pD 1 h p) ^ 2) +
      2 * φ p * h p * (pD 0 φ p * pD 0 h p + pD 1 φ p * pD 1 h p) +
      (φ p) ^ 2 * h p * lap h p) (sqSet r₂) := by
    refine (hcont_lhs.add ?_).add ?_
    · exact ((continuousOn_const.mul hφ_cd.continuous.continuousOn).mul (hh.continuousOn.mono hsub)).mul
        (((hφ0.continuousOn.mono hsub).mul (hh0.continuousOn.mono hsub)).add
         ((hφ1.continuousOn.mono hsub).mul (hh1.continuousOn.mono hsub)))
    · exact ((hφ_cd.continuous.continuousOn.pow 2).mul (hh.continuousOn.mono hsub)).mul hlap_cont
  have hcont_rhs : ContinuousOn (fun p => (h p) ^ 2 + (lap h p) ^ 2) (sqSet r₂) :=
    (hh.continuousOn.mono hsub |>.pow 2).add (hlap_cont.pow 2)
  have hint_ineq := sqInt_mono_fun hr₂ (hcont_lhs.const_mul (1 / 2))
    (hcont_mid.fun_add (hcont_rhs.const_mul (4 * max M 1 + 1))) hyoung
  rw [sqInt_const_mul, sqInt_add hr₂ hcont_mid (hcont_rhs.const_mul (4 * max M 1 + 1)),
      hident, zero_add, sqInt_const_mul,
      sqInt_add hr₂ (hh.continuousOn.mono hsub |>.fun_pow 2) (hlap_cont.fun_pow 2)] at hint_ineq
  have hsub_sq : sqInt r₁ (fun p => (pD 0 h p) ^ 2 + (pD 1 h p) ^ 2) ≤
      sqInt r₂ (fun p => (φ p) ^ 2 * ((pD 0 h p) ^ 2 + (pD 1 h p) ^ 2)) := by
    have h1 : sqInt r₁ (fun p => (pD 0 h p) ^ 2 + (pD 1 h p) ^ 2) =
        sqInt r₁ (fun p => (φ p) ^ 2 * ((pD 0 h p) ^ 2 + (pD 1 h p) ^ 2)) := by
      unfold sqInt
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [uIcc_of_le (by linarith)] at hx
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le (by linarith)] at hy
      dsimp only
      rw [hφ_one _ (mem_sqSet_mkP hx hy)]; ring
    rw [h1]
    exact sqInt_mono_radius (le_of_lt hr₁) (le_of_lt h12) hcont_lhs (fun p _ => by positivity)
  have hmul2 : sqInt r₂ (fun p => (φ p) ^ 2 * ((pD 0 h p) ^ 2 + (pD 1 h p) ^ 2)) ≤
      C * (sqInt r₂ (fun p => (h p) ^ 2) + sqInt r₂ (fun p => (lap h p) ^ 2)) := by
    dsimp only [C]; linarith
  exact le_trans hsub_sq hmul2

/-- Elementary 1D Cauchy-Schwarz on `[-r, 0]`: `(∫ x in (-r)..0, F x)^2 ≤ r * ∫ x in (-r)..0, (F x)^2`. -/
lemma sq_intervalIntegral_le {r : ℝ} (hr : 0 ≤ r) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-r) 0)) :
    (∫ x in (-r)..0, F x) ^ 2 ≤ r * ∫ x in (-r)..0, (F x) ^ 2 := by
  have hintF : IntervalIntegrable F volume (-r) 0 := hF.intervalIntegrable_of_Icc (by linarith)
  have hintF2 : IntervalIntegrable (fun x => (F x) ^ 2) volume (-r) 0 :=
    (hF.pow 2).intervalIntegrable_of_Icc (by linarith)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * r + 2 * t * (∫ x in (-r)..0, F x) + ∫ x in (-r)..0, (F x) ^ 2 := by
    intro t
    have hnn : 0 ≤ ∫ x in (-r)..0, (t + F x) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun x _ => sq_nonneg _)
    have hexp : (fun x => (t + F x) ^ 2) = fun x => t ^ 2 + (2 * t * F x + (F x) ^ 2) := by
      ext x; ring
    rw [hexp, intervalIntegral.integral_add intervalIntegrable_const ((hintF.const_mul _).add hintF2),
        intervalIntegral.integral_add (hintF.const_mul _) hintF2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hnn
    linarith
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have h1 := hquad (-(∫ x in (-r)..0, F x) / r)
    have hcalc : (-(∫ x in (-r)..0, F x) / r) ^ 2 * r +
        2 * (-(∫ x in (-r)..0, F x) / r) * (∫ x in (-r)..0, F x) +
        (∫ x in (-r)..0, (F x) ^ 2) =
        (r * (∫ x in (-r)..0, (F x) ^ 2) - (∫ x in (-r)..0, F x) ^ 2) / r := by
      field_simp; ring
    rw [hcalc] at h1
    have := mul_nonneg h1 (le_of_lt hrpos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hrpos), sub_nonneg] at this

/-- Elementary 2D Sobolev pointwise bound at `0` via two 1D FTCs and Cauchy-Schwarz. -/
lemma sq_eval_zero_le_sqInt {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set Plane} (_hU : IsOpen U) (_hsub : sqSet r ⊆ U)
      {h : Plane → ℝ} (_hh : ContDiffOn ℝ CInf h U),
      (h 0) ^ 2 ≤ C * (sqInt r (fun p => (h p) ^ 2) +
        sqInt r (fun p => (pD 0 h p) ^ 2) +
        sqInt r (fun p => (pD 1 h p) ^ 2) +
        sqInt r (fun p => (pD 1 (pD 0 h) p) ^ 2)) := by
  obtain ⟨φ, hφ_cd, hφ_bd, hφ_one, hφ_zero, hφ_dzero⟩ :=
    exists_sqCutoff (r₁ := r / 2) (r₂ := r) (by linarith) (by linarith)
  have hcomp : IsCompact (sqSet r) := by
    have heq : sqSet r = (fun p : ℝ × ℝ => mkP p.1 p.2) '' (Icc (-r) r ×ˢ Icc (-r) r) := by
      ext p; constructor
      · intro hp; exact ⟨(p.ofLp 0, p.ofLp 1), ⟨abs_le.mp hp.1, abs_le.mp hp.2⟩, by ext i; fin_cases i <;> rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact mem_sqSet_mkP hx hy
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image continuous_mkP
  have hφ0_cd : ContDiff ℝ CInf (pD 0 φ) :=
    contDiff_iff_contDiffAt.mpr (fun p => (contDiffOn_pD isOpen_univ hφ_cd.contDiffOn 0).contDiffAt (isOpen_univ.mem_nhds trivial))
  have hφ1_cd : ContDiff ℝ CInf (pD 1 φ) :=
    contDiff_iff_contDiffAt.mpr (fun p => (contDiffOn_pD isOpen_univ hφ_cd.contDiffOn 1).contDiffAt (isOpen_univ.mem_nhds trivial))
  have hφ10_cd : ContDiff ℝ CInf (pD 1 (pD 0 φ)) :=
    contDiff_iff_contDiffAt.mpr (fun p => (contDiffOn_pD isOpen_univ hφ0_cd.contDiffOn 1).contDiffAt (isOpen_univ.mem_nhds trivial))
  have hcoef_cont : Continuous (fun p => (pD 1 (pD 0 φ) p) ^ 2 + (pD 0 φ p) ^ 2 + (pD 1 φ p) ^ 2 + (φ p) ^ 2) := by
    have c1 := hφ10_cd.continuous
    have c2 := hφ0_cd.continuous
    have c3 := hφ1_cd.continuous
    have c4 := hφ_cd.continuous
    fun_prop
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcoef_cont.continuousOn
  set C : ℝ := 4 * r ^ 2 * max M 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {U} hU hsub {h} hh => ?_⟩
  let u : Plane → ℝ := fun p => φ p * h p
  have hu : ContDiffOn ℝ CInf u U := hφ_cd.contDiffOn.mul hh
  have hu0 : ContDiffOn ℝ CInf (pD 0 u) U := contDiffOn_pD hU hu 0
  have hu10 : ContDiffOn ℝ CInf (pD 1 (pD 0 u)) U := contDiffOn_pD hU hu0 1
  have h0_mem : (0 : Plane) ∈ sqSet (r / 2) := by
    refine ⟨?_, ?_⟩ <;> (simp; linarith)
  have hu_at_0 : u (mkP 0 0) = h 0 := by
    rw [mkP_zero_zero]; dsimp only [u]; rw [hφ_one 0 h0_mem, one_mul]
  have hu_left : u (mkP (-r) 0) = 0 := by
    dsimp only [u]; rw [hφ_zero _ (Or.inl (by simp [mkP, abs_of_nonneg (le_of_lt hr)])), zero_mul]
  have hftc1 : u (mkP 0 0) = ∫ x in (-r)..0, pD 0 u (mkP x 0) := by
    have hderiv : ∀ x ∈ uIcc (-r) 0, HasDerivAt (fun t => u (mkP t 0)) (pD 0 u (mkP x 0)) x := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      have hmem : mkP x 0 ∈ sqSet r := mem_sqSet_mkP ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith, le_of_lt hr⟩
      have hdiff : DifferentiableAt ℝ u (mkP x 0) :=
        (hu.contDiffAt (hU.mem_nhds (hsub hmem))).differentiableAt (by simp [CInf])
      exact hdiff.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_mkP_left x 0)
    have hint : IntervalIntegrable (fun x => pD 0 u (mkP x 0)) volume (-r) 0 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      exact (hu0.continuousOn.mono hsub).comp
        (continuous_mkP.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun x hx => mem_sqSet_mkP ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith, le_of_lt hr⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hu_left, sub_zero]
  have hftc2 : ∀ x ∈ Icc (-r) 0, pD 0 u (mkP x 0) = ∫ y in (-r)..0, pD 1 (pD 0 u) (mkP x y) := by
    intro x hx
    have hderiv : ∀ y ∈ uIcc (-r) 0, HasDerivAt (fun t => pD 0 u (mkP x t)) (pD 1 (pD 0 u) (mkP x y)) y := by
      intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      have hmem : mkP x y ∈ sqSet r := mem_sqSet_mkP ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩
      have hdiff : DifferentiableAt ℝ (pD 0 u) (mkP x y) :=
        (hu0.contDiffAt (hU.mem_nhds (hsub hmem))).differentiableAt (by simp [CInf])
      exact hdiff.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_mkP_right x y)
    have hint : IntervalIntegrable (fun y => pD 1 (pD 0 u) (mkP x y)) volume (-r) 0 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      exact (hu10.continuousOn.mono hsub).comp
        (continuous_mkP.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun y hy => mem_sqSet_mkP ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩)
    have hbot : pD 0 u (mkP x (-r)) = 0 := by
      have hmem : mkP x (-r) ∈ sqSet r := mem_sqSet_mkP ⟨hx.1, by linarith [hx.2]⟩ ⟨le_rfl, by linarith⟩
      have hpU : mkP x (-r) ∈ U := hsub hmem
      rw [pD_mul (hφ_cd.differentiable (by simp [CInf]) _)
            ((hh.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp [CInf])) 0]
      have hbd : r ≤ |(mkP x (-r)).ofLp 1| := by simp [mkP, abs_of_nonneg (le_of_lt hr)]
      rw [(hφ_dzero _ (Or.inr hbd)).1, hφ_zero _ (Or.inr hbd)]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hbot, sub_zero]
  have hcont_x : ContinuousOn (fun x => pD 0 u (mkP x 0)) (Icc (-r) 0) :=
    (hu0.continuousOn.mono hsub).comp
      (continuous_mkP.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun x hx => mem_sqSet_mkP ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith, le_of_lt hr⟩)
  have hcs1 : (h 0) ^ 2 ≤ r * ∫ x in (-r)..0, (pD 0 u (mkP x 0)) ^ 2 := by
    rw [← hu_at_0, hftc1]
    exact sq_intervalIntegral_le (le_of_lt hr) hcont_x
  have hcs2 : ∀ x ∈ Icc (-r) 0,
      (pD 0 u (mkP x 0)) ^ 2 ≤ r * ∫ y in (-r)..0, (pD 1 (pD 0 u) (mkP x y)) ^ 2 := by
    intro x hx
    rw [hftc2 x hx]
    have hcy : ContinuousOn (fun y => pD 1 (pD 0 u) (mkP x y)) (Icc (-r) 0) :=
      (hu10.continuousOn.mono hsub).comp
        (continuous_mkP.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun y hy => mem_sqSet_mkP ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩)
    exact sq_intervalIntegral_le (le_of_lt hr) hcy
  have hcont_u10_sq : ContinuousOn (fun p => (pD 1 (pD 0 u) p) ^ 2) (sqSet r) :=
    (hu10.continuousOn.mono hsub).pow 2
  have hint_sub : ∫ x in (-r)..0, (pD 0 u (mkP x 0)) ^ 2 ≤
      r * sqInt r (fun p => (pD 1 (pD 0 u) p) ^ 2) := by
    have hstep1 : ∫ x in (-r)..0, (pD 0 u (mkP x 0)) ^ 2 ≤
        ∫ x in (-r)..0, (r * ∫ y in (-r)..r, (pD 1 (pD 0 u) (mkP x y)) ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hcont_x.pow 2).intervalIntegrable_of_Icc (by linarith))
        ((((continuousOn_slice_y_integral (le_of_lt hr) hcont_u10_sq).mono
            (Icc_subset_Icc le_rfl (le_of_lt hr))).const_mul r).intervalIntegrable_of_Icc (by linarith))
        (fun x hx => ?_)
      have hx_r : x ∈ Icc (-r) r := ⟨hx.1, by linarith [hx.2]⟩
      have hx_ru : x ∈ uIcc (-r) r := by rwa [uIcc_of_le (by linarith)]
      have hint_all := intervalIntegrable_slice_y (le_of_lt hr) hcont_u10_sq hx_ru
      have hint_l : IntervalIntegrable (fun y => (pD 1 (pD 0 u) (mkP x y)) ^ 2) volume (-r) 0 :=
        hint_all.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_of_lt hr⟩))
      have hint_r : IntervalIntegrable (fun y => (pD 1 (pD 0 u) (mkP x y)) ^ 2) volume 0 r :=
        hint_all.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_of_lt hr⟩)
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))
      have hsplit : ∫ y in (-r)..r, (pD 1 (pD 0 u) (mkP x y)) ^ 2 =
          (∫ y in (-r)..0, (pD 1 (pD 0 u) (mkP x y)) ^ 2) +
          (∫ y in (0 : ℝ)..r, (pD 1 (pD 0 u) (mkP x y)) ^ 2) :=
        (intervalIntegral.integral_add_adjacent_intervals hint_l hint_r).symm
      have hnn_r : 0 ≤ ∫ y in (0 : ℝ)..r, (pD 1 (pD 0 u) (mkP x y)) ^ 2 :=
        intervalIntegral.integral_nonneg (le_of_lt hr) (fun _ _ => sq_nonneg _)
      calc (pD 0 u (mkP x 0)) ^ 2
          ≤ r * ∫ y in (-r)..0, (pD 1 (pD 0 u) (mkP x y)) ^ 2 := hcs2 x hx
        _ ≤ r * ∫ y in (-r)..r, (pD 1 (pD 0 u) (mkP x y)) ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hr)
    have hstep2 : ∫ x in (-r)..0, ∫ y in (-r)..r, (pD 1 (pD 0 u) (mkP x y)) ^ 2 ≤
        sqInt r (fun p => (pD 1 (pD 0 u) p) ^ 2) := by
      have hF := continuousOn_slice_y_integral (le_of_lt hr) hcont_u10_sq
      have hint_l : IntervalIntegrable (fun x => ∫ y in (-r)..r, (pD 1 (pD 0 u) (mkP x y)) ^ 2) volume (-r) 0 :=
        (hF.mono (Icc_subset_Icc le_rfl (le_of_lt hr))).intervalIntegrable_of_Icc (by linarith)
      have hint_r : IntervalIntegrable (fun x => ∫ y in (-r)..r, (pD 1 (pD 0 u) (mkP x y)) ^ 2) volume 0 r :=
        (hF.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_l hint_r).symm
      have hnn_r : 0 ≤ ∫ x in (0 : ℝ)..r, ∫ y in (-r)..r, (pD 1 (pD 0 u) (mkP x y)) ^ 2 :=
        intervalIntegral.integral_nonneg (le_of_lt hr) (fun _ _ =>
          intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
      unfold sqInt; linarith
    rw [intervalIntegral.integral_const_mul] at hstep1
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (le_of_lt hr))
  have hpt_u10 : ∀ p ∈ sqSet r,
      (pD 1 (pD 0 u) p) ^ 2 ≤ 4 * max M 1 *
        ((h p) ^ 2 + (pD 0 h p) ^ 2 + (pD 1 h p) ^ 2 + (pD 1 (pD 0 h) p) ^ 2) := by
    intro p hp
    have hpU : p ∈ U := hsub hp
    have heq_u0 : EqOn (pD 0 u) (fun q => pD 0 φ q * h q + φ q * pD 0 h q) U := by
      intro q hq
      exact pD_mul (hφ_cd.differentiable (by simp [CInf]) q)
        ((hh.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp [CInf])) 0
    have hd1 : DifferentiableAt ℝ (fun q => pD 0 φ q * h q) p :=
      (hφ0_cd.differentiable (by simp [CInf]) p).fun_mul ((hh.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp [CInf]))
    have hd2 : DifferentiableAt ℝ (fun q => φ q * pD 0 h q) p :=
      (hφ_cd.differentiable (by simp [CInf]) p).fun_mul (((contDiffOn_pD hU hh 0).contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp [CInf]))
    rw [pD_congr_of_eqOn hU heq_u0 hpU 1, pD_add hd1 hd2 1,
        pD_mul (hφ0_cd.differentiable (by simp [CInf]) p) ((hh.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp [CInf])) 1,
        pD_mul (hφ_cd.differentiable (by simp [CInf]) p) (((contDiffOn_pD hU hh 0).contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp [CInf])) 1]
    have hM_le : (pD 1 (pD 0 φ) p) ^ 2 + (pD 0 φ p) ^ 2 + (pD 1 φ p) ^ 2 + (φ p) ^ 2 ≤ max M 1 := by
      have h1 := hM p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      exact le_trans h1 (le_max_left M 1)
    have h4sq : ∀ a b c d' : ℝ, (a + b + c + d') ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d' ^ 2) := by
      intro a b c d'
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d'),
                 sq_nonneg (b - c), sq_nonneg (b - d'), sq_nonneg (c - d')]
    have hle1 := h4sq (pD 1 (pD 0 φ) p * h p) (pD 0 φ p * pD 1 h p)
      (pD 1 φ p * pD 0 h p) (φ p * pD 1 (pD 0 h) p)
    have hle2 : (pD 1 (pD 0 φ) p * h p) ^ 2 + (pD 0 φ p * pD 1 h p) ^ 2 +
        (pD 1 φ p * pD 0 h p) ^ 2 + (φ p * pD 1 (pD 0 h) p) ^ 2 ≤
        max M 1 * ((h p) ^ 2 + (pD 0 h p) ^ 2 + (pD 1 h p) ^ 2 + (pD 1 (pD 0 h) p) ^ 2) := by
      nlinarith [sq_nonneg (h p), sq_nonneg (pD 0 h p), sq_nonneg (pD 1 h p),
                 sq_nonneg (pD 1 (pD 0 h) p), sq_nonneg (pD 1 (pD 0 φ) p),
                 sq_nonneg (pD 0 φ p), sq_nonneg (pD 1 φ p), sq_nonneg (φ p)]
    linarith
  have hh_c : ContinuousOn (fun p => (h p) ^ 2) (sqSet r) := (hh.continuousOn.mono hsub).pow 2
  have hh0_c : ContinuousOn (fun p => (pD 0 h p) ^ 2) (sqSet r) := ((contDiffOn_pD hU hh 0).continuousOn.mono hsub).pow 2
  have hh1_c : ContinuousOn (fun p => (pD 1 h p) ^ 2) (sqSet r) := ((contDiffOn_pD hU hh 1).continuousOn.mono hsub).pow 2
  have hh10_c : ContinuousOn (fun p => (pD 1 (pD 0 h) p) ^ 2) (sqSet r) :=
    ((contDiffOn_pD hU (contDiffOn_pD hU hh 0) 1).continuousOn.mono hsub).pow 2
  have hsq_bound := sqInt_mono_fun (le_of_lt hr) hcont_u10_sq
    ((((hh_c.fun_add hh0_c).fun_add hh1_c).fun_add hh10_c).const_mul (4 * max M 1)) hpt_u10
  rw [sqInt_const_mul,
      sqInt_add (le_of_lt hr) ((hh_c.fun_add hh0_c).fun_add hh1_c) hh10_c,
      sqInt_add (le_of_lt hr) (hh_c.fun_add hh0_c) hh1_c,
      sqInt_add (le_of_lt hr) hh_c hh0_c] at hsq_bound
  calc (h 0) ^ 2
      ≤ r * ∫ x in (-r)..0, (pD 0 u (mkP x 0)) ^ 2 := hcs1
    _ ≤ r * (r * sqInt r (fun p => (pD 1 (pD 0 u) p) ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_sub (le_of_lt hr)
    _ ≤ r * (r * (4 * max M 1 * (sqInt r (fun p => (h p) ^ 2) + sqInt r (fun p => (pD 0 h p) ^ 2) +
          sqInt r (fun p => (pD 1 h p) ^ 2) + sqInt r (fun p => (pD 1 (pD 0 h) p) ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_bound (le_of_lt hr)) (le_of_lt hr)
    _ = C * (sqInt r (fun p => (h p) ^ 2) + sqInt r (fun p => (pD 0 h p) ^ 2) +
          sqInt r (fun p => (pD 1 h p) ^ 2) + sqInt r (fun p => (pD 1 (pD 0 h) p) ^ 2)) := by
        dsimp only [C]; ring

/-! ## Part 3: Inductive Elliptic Bootstrap, Rescaling, and Main Theorem -/

lemma sq_list_sum_le {α : Type*} (L : List α) (f : α → ℝ) :
    ((L.map f).sum) ^ 2 ≤ (L.length : ℝ) * (L.map (fun x => (f x) ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hcs : 2 * f a * (xs.map f).sum ≤
        (xs.length : ℝ) * (f a) ^ 2 + (xs.map (fun x => (f x) ^ 2)).sum := by
      have h1 : ∀ (ys : List α), 2 * f a * (ys.map f).sum ≤
          (ys.length : ℝ) * (f a) ^ 2 + (ys.map (fun x => (f x) ^ 2)).sum := by
        intro ys
        induction ys with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          nlinarith [sq_nonneg (f a - f y)]
      exact h1 xs
    nlinarith

/-- All-orders interior `L²` bootstrap for `lap g + v * g = 0` on nested squares. -/
lemma sqInt_derivSeq_bootstrap (k : ℕ) :
    ∀ {r₁ r₂ M : ℝ}, 0 < r₁ → r₁ < r₂ → 1 ≤ M →
      ∃ C : ℝ, 0 < C ∧ ∀ {U : Set Plane} (_hU : IsOpen U) (_hsub : sqSet r₂ ⊆ U)
        {g v : Plane → ℝ} (_hg : ContDiffOn ℝ CInf g U) (_hv : ContDiffOn ℝ CInf v U)
        (_heq : ∀ p ∈ U, lap g p + v p * g p = 0)
        (_hv_bd : ∀ l : List (Fin 2), l.length ≤ k → ∀ p ∈ sqSet r₂, |derivSeq l v p| ≤ M)
        (l : List (Fin 2)), l.length ≤ k →
          sqInt r₁ (fun p => (derivSeq l g p) ^ 2) ≤ C * sqInt r₂ (fun p => (g p) ^ 2) := by
  induction k with
  | zero =>
    intro r₁ r₂ M hr₁ h12 _
    refine ⟨1, zero_lt_one, fun {U} _ hsub {g} _ hg _ _ _ l hl => ?_⟩
    cases l with
    | nil =>
      rw [one_mul]
      exact sqInt_mono_radius (le_of_lt hr₁) (le_of_lt h12) ((hg.continuousOn.mono hsub).pow 2)
        (fun _ _ => sq_nonneg _)
    | cons _ _ => simp at hl
  | succ k ih =>
    intro r₁ r₂ M hr₁ h12 hM
    set rm : ℝ := (r₁ + r₂) / 2
    have h1m : r₁ < rm := by dsimp only [rm]; linarith
    have hm2 : rm < r₂ := by dsimp only [rm]; linarith
    have hrm_pos : 0 < rm := lt_trans hr₁ h1m
    obtain ⟨C_prev, hCp_pos, hCp⟩ := ih hrm_pos hm2 hM
    obtain ⟨C_cac, hCc_pos, hCc⟩ := sqInt_grad_le hr₁ h1m
    set C : ℝ := max C_prev (C_cac * (1 + ((2 : ℝ) ^ k) ^ 2 * M ^ 2) * C_prev)
    have hC_pos : 0 < C := lt_of_lt_of_le hCp_pos (le_max_left _ _)
    refine ⟨C, hC_pos, fun {U} hU hsub {g v} hg hv heq hv_bd l hl => ?_⟩
    cases l with
    | nil =>
      have hCp1 : sqInt r₁ (fun p => (g p) ^ 2) ≤ C_prev * sqInt r₂ (fun p => (g p) ^ 2) := by
        have hrm := hCp hU hsub hg hv heq (fun l' hl' => hv_bd l' (by omega)) [] (Nat.zero_le _)
        exact le_trans (sqInt_mono_radius (le_of_lt hr₁) (le_of_lt h1m)
          ((hg.continuousOn.mono (fun p hp => hsub ⟨le_trans hp.1 (le_of_lt hm2), le_trans hp.2 (le_of_lt hm2)⟩)).pow 2)
          (fun _ _ => sq_nonneg _)) hrm
      exact le_trans hCp1 (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (sqInt_nonneg (by linarith) (fun _ _ => sq_nonneg _)))
    | cons i l' =>
      have hl' : l'.length ≤ k := by simp at hl; omega
      have hsub_m : sqSet rm ⊆ U := fun p hp =>
        hsub ⟨le_trans hp.1 (le_of_lt hm2), le_trans hp.2 (le_of_lt hm2)⟩
      have hh : ContDiffOn ℝ CInf (derivSeq l' g) U := contDiffOn_derivSeq hU hg l'
      have hcac := hCc hU hsub_m hh
      have hcoord : sqInt r₁ (fun p => (pD i (derivSeq l' g) p) ^ 2) ≤
          sqInt r₁ (fun p => (pD 0 (derivSeq l' g) p) ^ 2 + (pD 1 (derivSeq l' g) p) ^ 2) := by
        have hsub_1 : sqSet r₁ ⊆ U := fun p hp =>
          hsub ⟨le_trans hp.1 (le_of_lt h12), le_trans hp.2 (le_of_lt h12)⟩
        refine sqInt_mono_fun (le_of_lt hr₁)
          (((contDiffOn_pD hU hh i).continuousOn.mono hsub_1).pow 2)
          ((((contDiffOn_pD hU hh 0).continuousOn.mono hsub_1).pow 2).add
           (((contDiffOn_pD hU hh 1).continuousOn.mono hsub_1).pow 2)) (fun p _ => ?_)
        fin_cases i
        · show (pD 0 (derivSeq l' g) p) ^ 2 ≤ _
          linarith [sq_nonneg (pD 1 (derivSeq l' g) p)]
        · show (pD 1 (derivSeq l' g) p) ^ 2 ≤ _
          linarith [sq_nonneg (pD 0 (derivSeq l' g) p)]
      have hlap_eq : EqOn (lap (derivSeq l' g))
          (fun q => -((leibnizPairs l').map (fun pq => derivSeq pq.1 v q * derivSeq pq.2 g q)).sum) U := by
        intro p hp
        rw [← derivSeq_lap hU hg l' hp]
        have hneg : EqOn (lap g) (fun q => -(v q * g q)) U := fun q hq => by linarith [heq q hq]
        rw [derivSeq_congr_of_eqOn hU hneg l' hp]
        have hneg_ds : ∀ (m : List (Fin 2)) (F : Plane → ℝ),
            EqOn (derivSeq m (fun q => -F q)) (fun q => -derivSeq m F q) U := by
          intro m F
          induction m with
          | nil => intro _ _; rfl
          | cons a m ihm =>
            intro q hq
            change pD a (derivSeq m (fun r => -F r)) q = -pD a (derivSeq m F) q
            rw [pD_congr_of_eqOn hU ihm hq a, pD_neg]
        rw [hneg_ds l' (fun q => v q * g q) hp]
        dsimp only
        rw [derivSeq_mul_eq hU hv hg l' hp]
      have hlap_sq_le : sqInt rm (fun p => (lap (derivSeq l' g) p) ^ 2) ≤
          ((2 : ℝ) ^ k) ^ 2 * M ^ 2 * C_prev * sqInt r₂ (fun p => (g p) ^ 2) := by
        have hpt_le : ∀ p ∈ sqSet rm,
            (lap (derivSeq l' g) p) ^ 2 ≤ (2 : ℝ) ^ k * M ^ 2 *
              ((leibnizPairs l').map (fun pq => (derivSeq pq.2 g p) ^ 2)).sum := by
          intro p hp
          rw [hlap_eq (hsub_m hp), neg_sq]
          have h1 := sq_list_sum_le (leibnizPairs l') (fun pq => derivSeq pq.1 v p * derivSeq pq.2 g p)
          rw [leibnizPairs_length l'] at h1
          have h2 : (2 : ℝ) ^ l'.length ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ (by norm_num) hl'
          have h3 : ((leibnizPairs l').map (fun pq => (derivSeq pq.1 v p * derivSeq pq.2 g p) ^ 2)).sum ≤
              M ^ 2 * ((leibnizPairs l').map (fun pq => (derivSeq pq.2 g p) ^ 2)).sum := by
            have hgen : ∀ (T : List (List (Fin 2) × List (Fin 2))),
                (∀ pq ∈ T, pq.1.length ≤ k) →
                (T.map (fun pq => (derivSeq pq.1 v p * derivSeq pq.2 g p) ^ 2)).sum ≤
                M ^ 2 * (T.map (fun pq => (derivSeq pq.2 g p) ^ 2)).sum := by
              intro T hT
              induction T with
              | nil => simp
              | cons pq ts iht =>
                simp only [List.map_cons, List.sum_cons, mul_add]
                have hpq_len : pq.1.length ≤ k := hT pq (List.mem_cons_self ..)
                have hv_p : |derivSeq pq.1 v p| ≤ M :=
                  hv_bd pq.1 (by omega) p ⟨le_trans hp.1 (le_of_lt hm2), le_trans hp.2 (le_of_lt hm2)⟩
                have hsq_v : (derivSeq pq.1 v p) ^ 2 ≤ M ^ 2 := by
                  nlinarith [sq_abs (derivSeq pq.1 v p), abs_nonneg (derivSeq pq.1 v p)]
                have hhd : (derivSeq pq.1 v p * derivSeq pq.2 g p) ^ 2 ≤ M ^ 2 * (derivSeq pq.2 g p) ^ 2 := by
                  rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq_v (sq_nonneg _)
                exact add_le_add hhd (iht (fun ab hab => hT ab (List.mem_cons_of_mem _ hab)))
            exact hgen (leibnizPairs l') (fun pq hpq => by
              have := leibnizPairs_mem_length hpq; omega)
          have hnn_sum : 0 ≤ ((leibnizPairs l').map (fun pq => (derivSeq pq.2 g p) ^ 2)).sum := by
            clear h1 h2 h3
            induction (leibnizPairs l') with
            | nil => simp
            | cons pq ts ihs => simp only [List.map_cons, List.sum_cons]; linarith [sq_nonneg (derivSeq pq.2 g p)]
          calc (((leibnizPairs l').map (fun pq => derivSeq pq.1 v p * derivSeq pq.2 g p)).sum) ^ 2
              ≤ ((2 : ℝ) ^ l'.length) * ((leibnizPairs l').map (fun pq => (derivSeq pq.1 v p * derivSeq pq.2 g p) ^ 2)).sum := by
                simpa using h1
            _ ≤ (2 : ℝ) ^ k * (M ^ 2 * ((leibnizPairs l').map (fun pq => (derivSeq pq.2 g p) ^ 2)).sum) := by
                refine mul_le_mul h2 h3 ?_ (by positivity)
                clear h1 h2 h3
                induction (leibnizPairs l') with
                | nil => simp
                | cons pq ts ihs => simp only [List.map_cons, List.sum_cons]; linarith [sq_nonneg (derivSeq pq.1 v p * derivSeq pq.2 g p)]
            _ = (2 : ℝ) ^ k * M ^ 2 * ((leibnizPairs l').map (fun pq => (derivSeq pq.2 g p) ^ 2)).sum := by ring
        have hlap_cont : ContinuousOn (fun p => (lap (derivSeq l' g) p) ^ 2) (sqSet rm) := by
          have h00 := (contDiffOn_pD hU (contDiffOn_pD hU hh 0) 0).continuousOn.mono hsub_m
          have h11 := (contDiffOn_pD hU (contDiffOn_pD hU hh 1) 1).continuousOn.mono hsub_m
          exact ((h00.add h11).congr (fun p _ => lap_eq_pD _ p)).pow 2
        have hsum_cont : ∀ (T : List (List (Fin 2) × List (Fin 2))),
            ContinuousOn (fun p => (T.map (fun pq => (derivSeq pq.2 g p) ^ 2)).sum) (sqSet rm) := by
          intro T
          induction T with
          | nil => exact continuousOn_const
          | cons pq ts iht =>
            simp only [List.map_cons, List.sum_cons]
            exact (((contDiffOn_derivSeq hU hg pq.2).continuousOn.mono hsub_m).pow 2).add iht
        have hsum_int : ∀ (T : List (List (Fin 2) × List (Fin 2))),
            (∀ pq ∈ T, pq.2.length ≤ k) →
            sqInt rm (fun p => (T.map (fun pq => (derivSeq pq.2 g p) ^ 2)).sum) ≤
            (T.length : ℝ) * (C_prev * sqInt r₂ (fun p => (g p) ^ 2)) := by
          intro T hT
          induction T with
          | nil => simp [sqInt]
          | cons pq ts iht =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            rw [sqInt_add (le_of_lt hrm_pos)
              (((contDiffOn_derivSeq hU hg pq.2).continuousOn.mono hsub_m).fun_pow 2) (hsum_cont ts)]
            have hhd := hCp hU hsub hg hv heq (fun a ha => hv_bd a (by omega)) pq.2 (hT pq (List.mem_cons_self ..))
            have htl := iht (fun ab hab => hT ab (List.mem_cons_of_mem _ hab))
            linarith
        have hmono := sqInt_mono_fun (le_of_lt hrm_pos) hlap_cont
          ((hsum_cont (leibnizPairs l')).const_mul ((2 : ℝ) ^ k * M ^ 2)) hpt_le
        rw [sqInt_const_mul] at hmono
        have hbound_T := hsum_int (leibnizPairs l') (fun pq hpq => by
          have := leibnizPairs_mem_length hpq; omega)
        rw [leibnizPairs_length l'] at hbound_T
        have hpow_le : (((2 ^ l'.length : ℕ) : ℝ)) ≤ (2 : ℝ) ^ k := by
          push_cast; exact pow_le_pow_right₀ (by norm_num) hl'
        have hnn_rhs : 0 ≤ C_prev * sqInt r₂ (fun p => (g p) ^ 2) :=
          mul_nonneg (le_of_lt hCp_pos) (sqInt_nonneg (by linarith) (fun _ _ => sq_nonneg _))
        calc sqInt rm (fun p => (lap (derivSeq l' g) p) ^ 2)
            ≤ (2 : ℝ) ^ k * M ^ 2 * sqInt rm (fun p => ((leibnizPairs l').map (fun pq => (derivSeq pq.2 g p) ^ 2)).sum) := hmono
          _ ≤ (2 : ℝ) ^ k * M ^ 2 * ((2 : ℝ) ^ k * (C_prev * sqInt r₂ (fun p => (g p) ^ 2))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact le_trans hbound_T (mul_le_mul_of_nonneg_right hpow_le hnn_rhs)
          _ = ((2 : ℝ) ^ k) ^ 2 * M ^ 2 * C_prev * sqInt r₂ (fun p => (g p) ^ 2) := by ring
      have hh_rm := hCp hU hsub hg hv heq (fun a ha => hv_bd a (by omega)) l' hl'
      calc sqInt r₁ (fun p => (derivSeq (i :: l') g p) ^ 2)
          ≤ C_cac * (sqInt rm (fun p => (derivSeq l' g p) ^ 2) +
              sqInt rm (fun p => (lap (derivSeq l' g) p) ^ 2)) := le_trans hcoord hcac
        _ ≤ C_cac * (C_prev * sqInt r₂ (fun p => (g p) ^ 2) +
              ((2 : ℝ) ^ k) ^ 2 * M ^ 2 * C_prev * sqInt r₂ (fun p => (g p) ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hh_rm hlap_sq_le) (le_of_lt hCc_pos)
        _ = (C_cac * (1 + ((2 : ℝ) ^ k) ^ 2 * M ^ 2) * C_prev) * sqInt r₂ (fun p => (g p) ^ 2) := by ring
        _ ≤ C * sqInt r₂ (fun p => (g p) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (sqInt_nonneg (by linarith) (fun _ _ => sq_nonneg _))

/-- Relate `sqInt r` on `Plane` to the Lebesgue set integral over `sqSet r`. -/
lemma sqInt_eq_setIntegral {r : ℝ} (hr : 0 ≤ r) {f : Plane → ℝ} (hf : ContinuousOn f (sqSet r)) :
    sqInt r f = ∫ p in sqSet r, f p := by
  have hvol_mp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he2_mp : MeasurePreserving e2 volume volume := volume_preserving_finTwoArrow ℝ
  let e : Plane ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans e2
  have hcomp_mp : MeasurePreserving e volume volume := he2_mp.comp hvol_mp
  have hinv_eq : ∀ q : ℝ × ℝ, e.symm q = mkP q.1 q.2 := by
    intro q; ext i; fin_cases i <;> rfl
  have hpre : e ⁻¹' (Icc (-r) r ×ˢ Icc (-r) r) = sqSet r := by
    ext p; simp [e, e2, sqSet, abs_le]; tauto
  have hset : ∫ p in sqSet r, f p =
      ∫ q in Icc (-r) r ×ˢ Icc (-r) r, f (mkP q.1 q.2) := by
    rw [← hpre]
    have h1 := hcomp_mp.setIntegral_preimage_emb e.measurableEmbedding
      (fun q : ℝ × ℝ => f (e.symm q)) (Icc (-r) r ×ˢ Icc (-r) r)
    simp_rw [e.symm_apply_apply, hinv_eq] at h1
    exact h1
  rw [hset]
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (Icc (-r) r ×ˢ Icc (-r) r) =
      (volume.restrict (Ioc (-r) r)).prod (volume.restrict (Ioc (-r) r)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hprod_eq]
  have hint_prod : Integrable (fun q : ℝ × ℝ => f (mkP q.1 q.2))
      ((volume.restrict (Ioc (-r) r)).prod (volume.restrict (Ioc (-r) r))) := by
    rw [← hprod_eq]
    have hcont : ContinuousOn (fun q : ℝ × ℝ => f (mkP q.1 q.2)) (Icc (-r) r ×ˢ Icc (-r) r) :=
      hf.comp continuous_mkP.continuousOn (fun q hq => mem_sqSet_mkP hq.1 hq.2)
    exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_prod _ hint_prod]
  unfold sqInt
  simp_rw [intervalIntegral.integral_of_le (show -r ≤ r by linarith)]

/-- Rescaling identity for `derivSeq` under `p ↦ c • p`. -/
lemma derivSeq_comp_smul {c : ℝ} {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ CInf f U) (l : List (Fin 2)) :
    ∀ p : Plane, c • p ∈ U →
      derivSeq l (fun q => f (c • q)) p = c ^ l.length * derivSeq l f (c • p) := by
  induction l with
  | nil => intro p _; simp [derivSeq]
  | cons i l ih =>
    intro p hp
    let V : Set Plane := (fun q => c • q) ⁻¹' U
    have hV_open : IsOpen V := hU.preimage (continuous_id.const_smul c)
    have hEq : EqOn (derivSeq l (fun q => f (c • q))) (fun q => c ^ l.length * derivSeq l f (c • q)) V :=
      fun q hq => ih q hq
    change pD i (derivSeq l (fun q => f (c • q))) p = c ^ (l.length + 1) * pD i (derivSeq l f) (c • p)
    rw [pD_congr_of_eqOn hV_open hEq hp i]
    have hfd_f : HasFDerivAt (derivSeq l f) (fderiv ℝ (derivSeq l f) (c • p)) (c • p) :=
      ((contDiffOn_derivSeq hU hf l).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp [CInf]) |>.hasFDerivAt
    have hsmul : HasFDerivAt (fun q : Plane => c • q) (c • ContinuousLinearMap.id ℝ Plane) p :=
      (hasFDerivAt_id p).const_smul c
    have hcomp := (hfd_f.comp p hsmul).const_mul (c ^ l.length)
    unfold pD
    change (fderiv ℝ (fun y => c ^ l.length * (derivSeq l f ∘ HSMul.hSMul c) y) p) (axis i) = _
    rw [hcomp.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, pow_succ]
    ring

lemma iteratedFDeriv_comp_smul_eq {c : ℝ} {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ CInf f U) (j : ℕ) :
    ∀ {x : Plane}, c • x ∈ U →
      iteratedFDeriv ℝ j (fun q => f (c • q)) x = (c ^ j) • iteratedFDeriv ℝ j f (c • x) := by
  induction j with
  | zero =>
    intro x _
    ext v; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro x hx
    let V : Set Plane := (fun q : Plane => c • q) ⁻¹' U
    have hV_open : IsOpen V := hU.preimage (continuous_id.const_smul c)
    have hev : iteratedFDeriv ℝ j (fun q => f (c • q)) =ᶠ[𝓝 x]
        fun q => (c ^ j) • iteratedFDeriv ℝ j f (c • q) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hx, fun q hq => ih hq⟩
    have hfd_f : HasFDerivAt (iteratedFDeriv ℝ j f) (fderiv ℝ (iteratedFDeriv ℝ j f) (c • x)) (c • x) :=
      ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := 1)
        (by change (((1 : ℕ∞) + (j : ℕ∞) : ℕ∞) : WithTop ℕ∞) ≤ CInf; exact WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero |>.hasFDerivAt
    have hsmul : HasFDerivAt (fun q : Plane => c • q) (c • ContinuousLinearMap.id ℝ Plane) x :=
      (hasFDerivAt_id x).const_smul c
    have hcomp := (hfd_f.comp x hsmul).const_smul (c ^ j)
    ext v
    rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq]
    change (fderiv ℝ (c ^ j • iteratedFDeriv ℝ j f ∘ HSMul.hSMul c) x (v 0)) (Fin.tail v) = _
    rw [hcomp.fderiv]
    simp only [smul_apply, iteratedFDeriv_succ_apply_left,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, pow_succ]
    ring

lemma norm_iteratedFDeriv_comp_smul {c : ℝ} (hc : 0 < c) {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ CInf f U) (j : ℕ) {x : Plane} (hx : c • x ∈ U) :
    ‖iteratedFDeriv ℝ j (fun q => f (c • q)) x‖ = c ^ j * ‖iteratedFDeriv ℝ j f (c • x)‖ := by
  rw [iteratedFDeriv_comp_smul_eq hU hf j hx, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hc j)]

/-- Part 1 of `OMA.S_mo_348826.main`. -/
lemma part1_proof :
    ∀ (w : Plane → ℝ) (r₀ R : ℝ), 0 < R → R < r₀ →
      ContDiffOn ℝ ⊤ w (Metric.ball 0 r₀) → (∀ x ∈ Metric.ball 0 r₀, 0 < w x) →
      ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (eig : ℝ) (f : Plane → ℝ), 1 ≤ eig →
          ContDiffOn ℝ ⊤ f (Metric.ball 0 r₀) →
          (∀ x ∈ Metric.ball 0 r₀, lap f x + eig * w x * f x = 0) →
          ‖iteratedFDeriv ℝ j f 0‖ ^ 2 ≤ C * eig ^ (j + 1) *
            (∫ x in Metric.ball 0 (R / Real.sqrt eig), f x ^ 2 * w x) := by
  intro w r₀ R hR hRr₀ hw_top hw_pos j
  have hw : ContDiffOn ℝ CInf w (Metric.ball 0 r₀) := hw_top.of_le le_top
  set a : ℝ := R / 2
  have ha_pos : 0 < a := by positivity
  have hcb_sub : Metric.closedBall (0 : Plane) R ⊆ Metric.ball (0 : Plane) r₀ :=
    Metric.closedBall_subset_ball hRr₀
  have hcb_comp : IsCompact (Metric.closedBall (0 : Plane) R) := isCompact_closedBall 0 R
  -- Positive lower bound on `w` over `closedBall 0 R`
  obtain ⟨x_min, hx_min, hmin_le⟩ := hcb_comp.exists_isMinOn
    (Metric.nonempty_closedBall.mpr (le_of_lt hR)) (hw.continuousOn.mono hcb_sub)
  set w_min : ℝ := w x_min
  have hw_min_pos : 0 < w_min := hw_pos x_min (hcb_sub hx_min)
  -- Uniform bound on all derivatives of `w` of length `≤ j + 2` over `closedBall 0 R`
  have hlist_bd : ∀ k : ℕ, ∃ M : ℝ, 1 ≤ M ∧
      ∀ l : List (Fin 2), l.length ≤ k → ∀ p ∈ Metric.closedBall (0 : Plane) R,
        |derivSeq l w p| ≤ M := by
    intro k
    induction k with
    | zero =>
      obtain ⟨M, hM⟩ := hcb_comp.exists_bound_of_continuousOn (hw.continuousOn.mono hcb_sub)
      refine ⟨max M 1, le_max_right _ _, fun l hl p hp => ?_⟩
      cases l with
      | nil => exact le_trans (by simpa [derivSeq, Real.norm_eq_abs] using hM p hp) (le_max_left _ _)
      | cons _ _ => simp at hl
    | succ k ih =>
      obtain ⟨M0, hM0_ge, hM0⟩ := ih
      have hex : ∀ s : Fin (k + 1) → Fin 2, ∃ Ms : ℝ,
          ∀ p ∈ Metric.closedBall (0 : Plane) R, |derivSeq (List.ofFn s) w p| ≤ Ms := fun s => by
        obtain ⟨Ms, hMs⟩ := hcb_comp.exists_bound_of_continuousOn
          ((contDiffOn_derivSeq Metric.isOpen_ball hw (List.ofFn s)).continuousOn.mono hcb_sub)
        exact ⟨Ms, fun p hp => by simpa [Real.norm_eq_abs] using hMs p hp⟩
      choose Ms hMs using hex
      set M : ℝ := max M0 (∑ s : Fin (k + 1) → Fin 2, max (Ms s) 0)
      refine ⟨M, le_trans hM0_ge (le_max_left _ _), fun l hl p hp => ?_⟩
      by_cases hlt : l.length ≤ k
      · exact le_trans (hM0 l hlt p hp) (le_max_left _ _)
      · have heq_len : l.length = k + 1 := by omega
        let s : Fin (k + 1) → Fin 2 := fun r => l[r.1]'(by omega)
        have hls : List.ofFn s = l := by
          refine List.ext_getElem (by simp [heq_len]) (fun i h1 h2 => ?_)
          rw [List.getElem_ofFn]
        rw [← hls]
        have h1 : |derivSeq (List.ofFn s) w p| ≤ max (Ms s) 0 :=
          le_trans (hMs s p hp) (le_max_left _ _)
        have h2 : max (Ms s) 0 ≤ ∑ t : Fin (k + 1) → Fin 2, max (Ms t) 0 :=
          Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ s)
        exact le_trans (le_trans h1 h2) (le_max_right _ _)
  obtain ⟨M, hM_ge, hM⟩ := hlist_bd (j + 2)
  obtain ⟨C_boot, hCb_pos, hCb⟩ := sqInt_derivSeq_bootstrap (j + 2) (by linarith : 0 < a / 2)
    (by linarith : a / 2 < a) hM_ge
  obtain ⟨C_pt, hCp_pos, hCp⟩ := sq_eval_zero_le_sqInt (by linarith : 0 < a / 2)
  set C : ℝ := ((2 : ℝ) ^ j) ^ 2 * (4 * C_pt * C_boot) / w_min
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun eig f heig hf_top hlap_f => ?_⟩
  have hf : ContDiffOn ℝ CInf f (Metric.ball 0 r₀) := hf_top.of_le le_top
  have heig_pos : 0 < eig := by linarith
  have hsq_pos : 0 < Real.sqrt eig := Real.sqrt_pos.mpr heig_pos
  have hsq_ge1 : 1 ≤ Real.sqrt eig := Real.one_le_sqrt.mpr heig
  set c : ℝ := (Real.sqrt eig)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hsq_pos
  have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀ hsq_ge1
  let g : Plane → ℝ := fun y => f (c • y)
  let v : Plane → ℝ := fun y => w (c • y)
  let U : Set Plane := Metric.ball (0 : Plane) R
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hscale_in : ∀ y ∈ U, c • y ∈ Metric.ball (0 : Plane) (R / Real.sqrt eig) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left hy hc_pos
  have hscale_r0 : ∀ y ∈ U, c • y ∈ Metric.ball (0 : Plane) r₀ := fun y hy =>
    hcb_sub (Metric.ball_subset_closedBall (lt_of_lt_of_le
      (by simpa [Metric.mem_ball, dist_zero_right] using hscale_in y hy)
      (div_le_self (le_of_lt hR) hsq_ge1)))
  have hg_cd : ContDiffOn ℝ CInf g U :=
    hf.comp ((contDiff_id.const_smul c).of_le le_top).contDiffOn (fun y hy => hscale_r0 y hy)
  have hv_cd : ContDiffOn ℝ CInf v U :=
    hw.comp ((contDiff_id.const_smul c).of_le le_top).contDiffOn (fun y hy => hscale_r0 y hy)
  have hlap_g : ∀ y ∈ U, lap g y + v y * g y = 0 := by
    intro y hy
    rw [lap_eq_pD]
    have h00 := derivSeq_comp_smul (c := c) Metric.isOpen_ball hf [0, 0] y (hscale_r0 y hy)
    have h11 := derivSeq_comp_smul (c := c) Metric.isOpen_ball hf [1, 1] y (hscale_r0 y hy)
    change derivSeq [0, 0] g y + derivSeq [1, 1] g y + v y * g y = 0
    rw [h00, h11]
    simp only [List.length_cons, List.length_nil]
    have hc2 : c ^ 2 = eig⁻¹ := by
      dsimp only [c]; rw [inv_pow, Real.sq_sqrt (le_of_lt heig_pos)]
    have hlap_eq := hlap_f (c • y) (hscale_r0 y hy)
    rw [lap_eq_pD] at hlap_eq
    change c ^ 2 * pD 0 (pD 0 f) (c • y) + c ^ 2 * pD 1 (pD 1 f) (c • y) + w (c • y) * f (c • y) = 0
    rw [hc2]
    have heig_ne : eig ≠ 0 := ne_of_gt heig_pos
    have hmul : eig * (eig⁻¹ * pD 0 (pD 0 f) (c • y) + eig⁻¹ * pD 1 (pD 1 f) (c • y) +
        w (c • y) * f (c • y)) = 0 := by
      have : eig * (eig⁻¹ * pD 0 (pD 0 f) (c • y) + eig⁻¹ * pD 1 (pD 1 f) (c • y) +
          w (c • y) * f (c • y)) =
          pD 0 (pD 0 f) (c • y) + pD 1 (pD 1 f) (c • y) + eig * w (c • y) * f (c • y) := by
        field_simp
      rw [this]; exact hlap_eq
    exact (mul_eq_zero.mp hmul).resolve_left heig_ne
  have hsq_sub_U : sqSet a ⊆ U := sqSet_subset_ball (le_of_lt ha_pos) (by dsimp only [a]; linarith) hR
  have hsq2_sub_U : sqSet (a / 2) ⊆ U :=
    fun p hp => hsq_sub_U ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hv_bd : ∀ l : List (Fin 2), l.length ≤ j + 2 → ∀ p ∈ sqSet a, |derivSeq l v p| ≤ M := by
    intro l hl p hp
    rw [derivSeq_comp_smul (c := c) Metric.isOpen_ball hw l p (hscale_r0 p (hsq_sub_U hp)),
        abs_mul, abs_of_pos (pow_pos hc_pos _)]
    have hc_pow : c ^ l.length ≤ 1 := pow_le_one₀ (le_of_lt hc_pos) hc_le1
    have hmem_cb : c • p ∈ Metric.closedBall (0 : Plane) R :=
      Metric.ball_subset_closedBall (lt_of_lt_of_le
        (by simpa [Metric.mem_ball, dist_zero_right] using hscale_in p (hsq_sub_U hp))
        (div_le_self (le_of_lt hR) hsq_ge1))
    calc c ^ l.length * |derivSeq l w (c • p)|
        ≤ 1 * M := mul_le_mul hc_pow (hM l hl (c • p) hmem_cb) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  -- Pointwise bound on every `j`-th derivative of `g` at `0`
  have hg_pt : ∀ s : Fin j → Fin 2,
      (derivSeq (List.ofFn s) g 0) ^ 2 ≤ 4 * C_pt * C_boot * sqInt a (fun p => (g p) ^ 2) := by
    intro s
    set l := List.ofFn s
    have hl_len : l.length = j := List.length_ofFn
    have hpt := hCp hU_open hsq2_sub_U (contDiffOn_derivSeq hU_open hg_cd l)
    have hb0 := hCb hU_open hsq_sub_U hg_cd hv_cd hlap_g hv_bd l (by omega)
    have hb1 := hCb hU_open hsq_sub_U hg_cd hv_cd hlap_g hv_bd (0 :: l) (by simp [hl_len])
    have hb2 := hCb hU_open hsq_sub_U hg_cd hv_cd hlap_g hv_bd (1 :: l) (by simp [hl_len])
    have hb3 := hCb hU_open hsq_sub_U hg_cd hv_cd hlap_g hv_bd (1 :: 0 :: l) (by simp [hl_len])
    dsimp only [derivSeq] at hb1 hb2 hb3
    calc (derivSeq l g 0) ^ 2
        ≤ C_pt * (C_boot * sqInt a (fun p => (g p) ^ 2) +
            C_boot * sqInt a (fun p => (g p) ^ 2) +
            C_boot * sqInt a (fun p => (g p) ^ 2) +
            C_boot * sqInt a (fun p => (g p) ^ 2)) :=
          le_trans hpt (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hCp_pos))
      _ = 4 * C_pt * C_boot * sqInt a (fun p => (g p) ^ 2) := by ring
  -- Bound `‖iteratedFDeriv ℝ j g 0‖ ^ 2`
  have hg_norm : ‖iteratedFDeriv ℝ j g 0‖ ^ 2 ≤
      ((2 : ℝ) ^ j) ^ 2 * (4 * C_pt * C_boot) * sqInt a (fun p => (g p) ^ 2) := by
    have h1 := norm_iteratedFDeriv_le_sum_derivSeq hU_open hg_cd j
      (show (0 : Plane) ∈ U by simp [U, hR])
    have hsq : ‖iteratedFDeriv ℝ j g 0‖ ^ 2 ≤
        (∑ s : Fin j → Fin 2, |derivSeq (List.ofFn s) g 0|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcs : (∑ s : Fin j → Fin 2, |derivSeq (List.ofFn s) g 0|) ^ 2 ≤
        ((Fintype.card (Fin j → Fin 2) : ℕ) : ℝ) *
          ∑ s : Fin j → Fin 2, (derivSeq (List.ofFn s) g 0) ^ 2 := by
      have h2 := sq_list_sum_le (Finset.univ : Finset (Fin j → Fin 2)).toList
        (fun s => |derivSeq (List.ofFn s) g 0|)
      simpa [Finset.sum_toList, Finset.length_toList, sq_abs] using h2
    have hcard : ((Fintype.card (Fin j → Fin 2) : ℕ) : ℝ) = (2 : ℝ) ^ j := by
      simp [Fintype.card_pi, Fintype.card_fin]
    have hsum_le : ∑ s : Fin j → Fin 2, (derivSeq (List.ofFn s) g 0) ^ 2 ≤
        (2 : ℝ) ^ j * (4 * C_pt * C_boot * sqInt a (fun p => (g p) ^ 2)) := by
      calc ∑ s : Fin j → Fin 2, (derivSeq (List.ofFn s) g 0) ^ 2
          ≤ ∑ _s : Fin j → Fin 2, (4 * C_pt * C_boot * sqInt a (fun p => (g p) ^ 2)) :=
            Finset.sum_le_sum (fun s _ => hg_pt s)
        _ = (2 : ℝ) ^ j * (4 * C_pt * C_boot * sqInt a (fun p => (g p) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    calc ‖iteratedFDeriv ℝ j g 0‖ ^ 2
        ≤ (∑ s : Fin j → Fin 2, |derivSeq (List.ofFn s) g 0|) ^ 2 := hsq
      _ ≤ (2 : ℝ) ^ j * ∑ s : Fin j → Fin 2, (derivSeq (List.ofFn s) g 0) ^ 2 := by
            rwa [hcard] at hcs
      _ ≤ (2 : ℝ) ^ j * ((2 : ℝ) ^ j * (4 * C_pt * C_boot * sqInt a (fun p => (g p) ^ 2))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((2 : ℝ) ^ j) ^ 2 * (4 * C_pt * C_boot) * sqInt a (fun p => (g p) ^ 2) := by ring
  -- Relate `‖iteratedFDeriv ℝ j f 0‖ ^ 2` to `‖iteratedFDeriv ℝ j g 0‖ ^ 2`
  have hnorm_fg : ‖iteratedFDeriv ℝ j g 0‖ = c ^ j * ‖iteratedFDeriv ℝ j f 0‖ := by
    have h0_in : c • (0 : Plane) ∈ Metric.ball (0 : Plane) r₀ := hscale_r0 0 (by simp [U, hR])
    have h := norm_iteratedFDeriv_comp_smul hc_pos Metric.isOpen_ball hf j h0_in
    simpa [g] using h
  have hf_norm_sq : ‖iteratedFDeriv ℝ j f 0‖ ^ 2 = eig ^ j * ‖iteratedFDeriv ℝ j g 0‖ ^ 2 := by
    rw [hnorm_fg, mul_pow]
    have hcj : (c ^ j) ^ 2 = (eig ^ j)⁻¹ := by
      dsimp only [c]
      rw [inv_pow, inv_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (le_of_lt heig_pos)]
    rw [hcj, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (pow_pos heig_pos j)), one_mul]
  -- Rescale `sqInt a (fun p => (g p) ^ 2) = eig * sqInt (c * a) (fun x => (f x) ^ 2)`
  have hsq_rescale : sqInt a (fun p => (g p) ^ 2) = eig * sqInt (c * a) (fun x => (f x) ^ 2) := by
    have hsmul_mkP : ∀ x y : ℝ, c • mkP x y = mkP (c * x) (c * y) := by
      intro x y; ext i; fin_cases i <;> simp [mkP]
    unfold sqInt
    have hinner : ∀ x : ℝ, (∫ y in (-a)..a, (g (mkP x y)) ^ 2) =
        c⁻¹ * ∫ y in (-(c * a))..(c * a), (f (mkP (c * x) y)) ^ 2 := by
      intro x
      have h1 : (∫ y in (-a)..a, (g (mkP x y)) ^ 2) =
          ∫ y in (-a)..a, (fun t => (f (mkP (c * x) t)) ^ 2) (c * y) := by
        refine intervalIntegral.integral_congr (fun y _ => ?_)
        dsimp only [g]; rw [hsmul_mkP]
      rw [h1, intervalIntegral.integral_comp_mul_left (fun t => (f (mkP (c * x) t)) ^ 2) (ne_of_gt hc_pos)]
      simp only [smul_eq_mul, mul_neg]
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul]
    have houter := intervalIntegral.integral_comp_mul_left
      (fun u => ∫ y in (-(c * a))..(c * a), (f (mkP u y)) ^ 2) (ne_of_gt hc_pos) (a := -a) (b := a)
    simp only [smul_eq_mul, mul_neg] at houter
    rw [houter, ← mul_assoc]
    have hc_inv2 : c⁻¹ * c⁻¹ = eig := by
      dsimp only [c]; rw [inv_inv, Real.mul_self_sqrt (le_of_lt heig_pos)]
    rw [hc_inv2]
  -- Bound `sqInt (c * a) (fun x => f x ^ 2)` by `w_min⁻¹ * ∫ x in ball 0 (R / √eig), f x ^ 2 * w x`
  have hca_pos : 0 < c * a := mul_pos hc_pos ha_pos
  have hsq_ca_sub : sqSet (c * a) ⊆ Metric.ball (0 : Plane) (R / Real.sqrt eig) := by
    refine sqSet_subset_ball (le_of_lt hca_pos) ?_ (div_pos hR hsq_pos)
    dsimp only [c, a]
    exact le_of_eq (by ring)
  have hball_sub_cb : Metric.ball (0 : Plane) (R / Real.sqrt eig) ⊆ Metric.closedBall (0 : Plane) R :=
    fun x hx => Metric.ball_subset_closedBall (lt_of_lt_of_le
      (by simpa [Metric.mem_ball, dist_zero_right] using hx)
      (div_le_self (le_of_lt hR) hsq_ge1))
  have hball_sub_r0 : Metric.ball (0 : Plane) (R / Real.sqrt eig) ⊆ Metric.ball (0 : Plane) r₀ :=
    fun x hx => hcb_sub (hball_sub_cb hx)
  have hf2_cont_cb : ContinuousOn (fun x => (f x) ^ 2) (Metric.closedBall (0 : Plane) R) :=
    (hf.continuousOn.mono hcb_sub).pow 2
  have hfw_cont_cb : ContinuousOn (fun x => (f x) ^ 2 * w x) (Metric.closedBall (0 : Plane) R) :=
    hf2_cont_cb.mul (hw.continuousOn.mono hcb_sub)
  have hsq_eq_int : sqInt (c * a) (fun x => (f x) ^ 2) = ∫ x in sqSet (c * a), (f x) ^ 2 :=
    sqInt_eq_setIntegral (le_of_lt hca_pos) (hf2_cont_cb.mono (fun x hx => hball_sub_cb (hsq_ca_sub hx)))
  have hf2_int_ball : IntegrableOn (fun x => (f x) ^ 2) (Metric.ball (0 : Plane) (R / Real.sqrt eig)) volume :=
    (hf2_cont_cb.integrableOn_compact hcb_comp).mono_set hball_sub_cb
  have hfw_int_ball : IntegrableOn (fun x => (f x) ^ 2 * w x) (Metric.ball (0 : Plane) (R / Real.sqrt eig)) volume :=
    (hfw_cont_cb.integrableOn_compact hcb_comp).mono_set hball_sub_cb
  have hint_mono1 : ∫ x in sqSet (c * a), (f x) ^ 2 ≤
      ∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), (f x) ^ 2 :=
    setIntegral_mono_set hf2_int_ball
      (ae_of_all _ (fun x => sq_nonneg (f x))) (ae_of_all _ (fun x hx => hsq_ca_sub hx))
  have hint_mono2 : ∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), (f x) ^ 2 ≤
      w_min⁻¹ * ∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), (f x) ^ 2 * w x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hf2_int_ball (hfw_int_ball.const_mul w_min⁻¹) Metric.isOpen_ball.measurableSet ?_
    intro x hx
    have hwx : w_min ≤ w x := hmin_le (hball_sub_cb hx)
    have hmul : (f x) ^ 2 * w_min ≤ (f x) ^ 2 * w x :=
      mul_le_mul_of_nonneg_left hwx (sq_nonneg (f x))
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hw_min_pos))
    have hcancel : w_min⁻¹ * ((f x) ^ 2 * w_min) = (f x) ^ 2 := by
      field_simp [ne_of_gt hw_min_pos]
    linarith
  have hsq_le_ball : sqInt a (fun p => (g p) ^ 2) ≤
      eig * (w_min⁻¹ * ∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), (f x) ^ 2 * w x) := by
    rw [hsq_rescale, hsq_eq_int]
    exact mul_le_mul_of_nonneg_left (le_trans hint_mono1 hint_mono2) (le_of_lt heig_pos)
  calc ‖iteratedFDeriv ℝ j f 0‖ ^ 2
      = eig ^ j * ‖iteratedFDeriv ℝ j g 0‖ ^ 2 := hf_norm_sq
    _ ≤ eig ^ j * (((2 : ℝ) ^ j) ^ 2 * (4 * C_pt * C_boot) * sqInt a (fun p => (g p) ^ 2)) :=
          mul_le_mul_of_nonneg_left hg_norm (by positivity)
    _ ≤ eig ^ j * (((2 : ℝ) ^ j) ^ 2 * (4 * C_pt * C_boot) *
          (eig * (w_min⁻¹ * ∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), (f x) ^ 2 * w x))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq_le_ball (by positivity)) (by positivity)
    _ = C * eig ^ (j + 1) * (∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), (f x) ^ 2 * w x) := by
          dsimp only [C]; rw [pow_succ, div_eq_mul_inv]; ring

lemma arctan_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  have hdiff : ∀ x : ℝ, HasDerivAt (fun s => s - Real.arctan s) (1 - 1 / (1 + x ^ 2)) x := fun x =>
    (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
  have hmono : Monotone (fun s => s - Real.arctan s) := by
    refine monotone_of_deriv_nonneg (fun x => (hdiff x).differentiableAt) (fun x => ?_)
    rw [(hdiff x).deriv]
    have h1 : 1 / (1 + x ^ 2) ≤ (1 : ℝ) := by
      rw [one_div]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    linarith
  have h0 := hmono ht
  simp only [Real.arctan_zero, sub_zero] at h0
  linarith

lemma contDiff_sphereDensity : ContDiff ℝ ⊤ sphereDensity := by
  have hnorm_sq : ContDiff ℝ ⊤ (fun x : Plane => ‖x‖ ^ 2) := by
    have heq : (fun x : Plane => ‖x‖ ^ 2) = fun x => inner ℝ x x := by
      ext x; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  have hbase : ContDiff ℝ ⊤ (fun x : Plane => (1 + ‖x‖ ^ 2 / 4) ^ 2) :=
    (contDiff_const.add (hnorm_sq.div_const 4)).pow 2
  refine hbase.inv (fun x => ?_)
  have hpos : 0 < 1 + ‖x‖ ^ 2 / 4 := by positivity
  exact ne_of_gt (pow_pos hpos 2)

lemma sphereDensity_pos (x : Plane) : 0 < sphereDensity x := by
  unfold sphereDensity
  positivity

/-- Part 2 of `OMA.S_mo_348826.main`. -/
lemma part2_proof :
    ∀ (R : ℝ), 0 < R → ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n → ∀ f : Plane → ℝ, ContDiff ℝ ⊤ f →
        let eig : ℝ := (n : ℝ) * (n + 1)
        (∀ x, lap f x + eig * sphereDensity x * f x = 0) →
        Integrable (fun x => f x ^ 2 * sphereDensity x) volume →
        ‖iteratedFDeriv ℝ j f 0‖ ^ 2 ≤ C * eig ^ (j + 1) *
          (∫ x in sphereBall (R / Real.sqrt eig), f x ^ 2 * sphereDensity x) := by
  intro R hR j
  obtain ⟨C, hC_pos, hC⟩ := part1_proof sphereDensity (R + 1) R hR (by linarith)
    contDiff_sphereDensity.contDiffOn (fun x _ => sphereDensity_pos x) j
  refine ⟨C, hC_pos, fun n hn f hf => ?_⟩
  dsimp only
  intro hlap hint
  set eig : ℝ := (n : ℝ) * (n + 1)
  have heig_ge1 : 1 ≤ eig := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [eig]; nlinarith
  have h1 := hC eig f heig_ge1 hf.contDiffOn (fun x _ => hlap x)
  have hsub : Metric.ball (0 : Plane) (R / Real.sqrt eig) ⊆ sphereBall (R / Real.sqrt eig) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    show 2 * Real.arctan (‖x‖ / 2) < R / Real.sqrt eig
    have harc := arctan_le_self_of_nonneg (div_nonneg (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have hint_mono : (∫ x in Metric.ball (0 : Plane) (R / Real.sqrt eig), f x ^ 2 * sphereDensity x) ≤
      ∫ x in sphereBall (R / Real.sqrt eig), f x ^ 2 * sphereDensity x :=
    setIntegral_mono_set hint.integrableOn
      (ae_of_all _ (fun x => mul_nonneg (sq_nonneg (f x)) (le_of_lt (sphereDensity_pos x))))
      (ae_of_all _ (fun x hx => hsub hx))
  exact le_trans h1 (mul_le_mul_of_nonneg_left hint_mono (by positivity))

end MO348826

theorem OMA.solution : type_of% @OMA.S_mo_348826.main :=
  ⟨MO348826.part1_proof, MO348826.part2_proof⟩
