import OMAStatements.S_arxiv_1802_05904

/-!
A translate of the fixed radius-one Wendland kernel can have a nonzero boundary
trace on an arbitrarily short arc. A maximal separated set includes its center
and controls the fill distance above and below independently of the arc length.
The fundamental theorem of calculus and the interval Cauchy inequality bound
the squared L² norm of the trace by the squared arc width times the derivative
energy. This contradicts the proposed uniform bound.
-/

open MeasureTheory Set Metric Filter Topology
open scoped BigOperators
open OMA.S_arxiv_1802_05904

namespace OMA.WendlandBoundary
noncomputable section

private lemma extend_net {r : ℝ} (hr : 0 < r) {z : Plane} (hz : z ∈ disk) :
    ∃ X : Finset Plane, z ∈ X ∧ (↑X : Set Plane) ⊆ disk ∧ separated X r ∧
      ∀ y ∈ disk, ∃ x ∈ X, dist y x < r := by
  classical
  obtain ⟨T, hT, hc⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : Plane) 2).totallyBounded (r / 3) (by positivity)
  have cover (x : Plane) (hx : x ∈ disk) : ∃ t ∈ T, dist x t < r / 3 := by
    have hball : x ∈ closedBall (0 : Plane) 2 := ball_subset_closedBall hx
    simpa only [mem_iUnion, mem_ball, exists_prop] using hc hball
  let admissible (X : Finset Plane) := z ∈ X ∧ (↑X : Set Plane) ⊆ disk ∧ separated X r
  have hbound (X : Finset Plane) (hX : admissible X) : X.card ≤ hT.toFinset.card := by
    let pick (x : Plane) := if hx : x ∈ disk then Classical.choose (cover x hx) else z
    have hspec (x : Plane) (hx : x ∈ disk) : pick x ∈ T ∧ dist x (pick x) < r / 3 := by
      simpa only [pick, dif_pos hx] using Classical.choose_spec (cover x hx)
    apply Finset.card_le_card_of_injOn pick
    · intro x hx
      simpa using (hspec x (hX.2.1 hx)).1
    · intro x hx y hy he
      by_contra hxy
      have h₁ := (hspec x (hX.2.1 hx)).2
      have h₂ := (hspec y (hX.2.1 hy)).2
      rw [← he] at h₂
      have htri := dist_triangle_right x y (pick x)
      linarith [hX.2.2 x hx y hy hxy]
  let ok (n : ℕ) := ∃ X : Finset Plane, admissible X ∧ X.card = n
  have hsing : admissible {z} := by
    refine ⟨by simp, ?_, ?_⟩
    · simpa using hz
    · intro u hu v hv hne
      simp only [Finset.mem_singleton] at hu hv
      exact (hne (hu.trans hv.symm)).elim
  have hex : ok 1 := ⟨{z}, hsing, Finset.card_singleton _⟩
  let n := Nat.findGreatest ok hT.toFinset.card
  have h₁ : 1 ≤ hT.toFinset.card := by
    have h := hbound {z} hsing
    rwa [Finset.card_singleton] at h
  have hn : ok n := Nat.findGreatest_spec h₁ hex
  obtain ⟨X, hX, hcard⟩ := hn
  refine ⟨X, hX.1, hX.2.1, hX.2.2, ?_⟩
  intro y hy
  by_contra! h
  have hny : y ∉ X := fun hh => (not_le_of_gt hr) (by simpa using h y hh)
  have hyX : admissible (insert y X) := by
    refine ⟨Finset.mem_insert_of_mem hX.1, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with hya | ha
      · simpa [hya] using hy
      · exact hX.2.1 ha
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with hay | ha
      · rcases Finset.mem_insert.mp hb with hby | hb
        · exact (hab (hay.trans hby.symm)).elim
        · simpa [hay] using h b hb
      · rcases Finset.mem_insert.mp hb with hby | hb
        · simpa [hby, dist_comm] using h a ha
        · exact hX.2.2 a ha b hb hab
  have hlarge : (insert y X).card ≤ n :=
    Nat.le_findGreatest (hbound _ hyX) ⟨insert y X, hyX, rfl⟩
  rw [Finset.card_insert_of_notMem hny, hcard] at hlarge
  omega

private lemma fill_bounds {r : ℝ} {X : Finset Plane}
    (hcover : ∀ y ∈ disk, ∃ x ∈ X, dist y x < r)
    (hsep : separated X r) {z w : Plane} (hz : z ∈ X) (hw : w ∈ disk)
    (hd : dist w z = r / 2) : r / 2 ≤ fill X ∧ fill X ≤ r := by
  have hu : ∀ y ∈ disk, infDist y (↑X : Set Plane) ≤ r := by
    intro y hy
    obtain ⟨x, hx, h⟩ := hcover y hy
    exact (infDist_le_dist_of_mem hx).trans h.le
  refine ⟨?_, csSup_le ⟨_, ⟨w, hw, rfl⟩⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hu y hy)⟩
  have hbd : BddAbove ((fun y : Plane => infDist y (↑X : Set Plane)) '' disk) :=
    ⟨r, by rintro _ ⟨y, hy, rfl⟩; exact hu y hy⟩
  have hmem : infDist w (↑X : Set Plane) ∈ (fun y : Plane => infDist y (↑X : Set Plane)) '' disk :=
    ⟨w, hw, rfl⟩
  refine le_trans ?_ (le_csSup hbd hmem)
  apply (le_infDist ⟨z, hz⟩).2
  intro x hx
  by_cases h : x = z
  · simp [h, hd]
  · have htri := dist_triangle_right x z w
    rw [dist_comm z w, hd, dist_comm x w] at htri
    linarith [hsep x hx z hz h]

private def center (a : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, 0]

private lemma center_dist (a b : ℝ) : dist (center a) (center b) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  simp [center, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma center_mem {a : ℝ} (h₁ : 0 ≤ a) (h₂ : a < 2) : center a ∈ disk := by
  change dist (center a) 0 < 2
  rw [show (0 : Plane) = center 0 by
    ext i
    fin_cases i <;> rfl, center_dist, sub_zero, abs_of_nonneg h₁]
  exact h₂

private lemma circle_dist_sq (a t : ℝ) :
    dist (circle t) (center a) ^ 2 = 4 + a ^ 2 - 4 * a * Real.cos t := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  rw [Fin.sum_univ_two]
  change dist (2 * Real.cos t) a ^ 2 + dist (2 * Real.sin t) 0 ^ 2 = _
  simp only [Real.dist_eq, sq_abs, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq t]

private lemma circle_dist (a t : ℝ) :
    dist (circle t) (center a) = Real.sqrt (4 + a ^ 2 - 4 * a * Real.cos t) := by
  rw [← circle_dist_sq, Real.sqrt_sq (dist_nonneg)]

private lemma cutoff_deriv (r : ℝ) :
    HasDerivAt (fun x : ℝ => max (1 - x) 0 ^ 8)
      (-(8 * max (1 - r) 0 ^ 7)) r := by
  have hp (a : ℝ) :
      HasDerivAt (fun x : ℝ => (1 - x) ^ 8) (-(8 * (1 - a) ^ 7)) a := by
    have h : HasDerivAt (fun x : ℝ => 1 - x) (-1) a :=
      (hasDerivAt_id a).const_sub 1
    have hp := h.pow 8
    change HasDerivAt (fun x : ℝ => (1 - x) ^ 8) (8 * (1 - a) ^ 7 * (-1)) a at hp
    simpa only [mul_neg, mul_one] using hp
  rcases lt_trichotomy r 1 with hr | rfl | hr
  · rw [max_eq_left (by linarith)]
    apply (hp r).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hr] with x hx
    have : x < 1 := hx
    rw [max_eq_left (by linarith)]
  · have h₁ : HasDerivWithinAt (fun x : ℝ => max (1 - x) 0 ^ 8) 0 (Iic 1) 1 := by
      have hh := (hp 1).hasDerivWithinAt (s := Iic (1 : ℝ))
      rw [sub_self, zero_pow (by decide : (7 : ℕ) ≠ 0), mul_zero, neg_zero] at hh
      apply hh.congr
      · intro x hx
        have : x ≤ 1 := hx
        simp [max_eq_left (by linarith : 0 ≤ 1 - x)]
      · simp
    have h₂ : HasDerivWithinAt (fun x : ℝ => max (1 - x) 0 ^ 8) 0 (Ici 1) 1 := by
      apply ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt (s := Ici (1 : ℝ))).congr
      · intro x hx
        have : 1 ≤ x := hx
        simp [max_eq_right (by linarith : 1 - x ≤ 0)]
      · simp
    have hh := h₁.union h₂
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hh
    simpa using hh
  · rw [max_eq_right (by linarith)]
    simp only [zero_pow (by decide : (7 : ℕ) ≠ 0), mul_zero, neg_zero]
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have : 1 < x := hx
    simp [max_eq_right (by linarith : 1 - x ≤ 0)]

private lemma kernel_smooth : ContDiff ℝ 1 kernel := by
  have h : ContDiff ℝ 1 (fun x : ℝ => max (1 - x) 0 ^ 8) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (cutoff_deriv x).differentiableAt, ?_⟩
    have he : deriv (fun x : ℝ => max (1 - x) 0 ^ 8) =
        (fun r : ℝ => -(8 * max (1 - r) 0 ^ 7)) :=
      funext fun r => (cutoff_deriv r).deriv
    rw [he]
    fun_prop
  unfold kernel
  exact h.mul (by fun_prop)

private lemma trace_smooth {a : ℝ} (ha : 1 < a) (hb : a < 2) :
    ContDiff ℝ 1 (traceCenter (center a)) := by
  have hpos (t : ℝ) : 0 < 4 + a ^ 2 - 4 * a * Real.cos t := by
    have h := mul_nonneg (by positivity : 0 ≤ 4 * a) (sub_nonneg.mpr (Real.cos_le_one t))
    have h₁ : 0 < (2 - a) ^ 2 := by positivity
    linarith [show 4 + a ^ 2 - 4 * a * Real.cos t =
        (2 - a) ^ 2 + 4 * a * (1 - Real.cos t) by ring]
  have hg : ContDiff ℝ 1 (fun t : ℝ => 4 + a ^ 2 - 4 * a * Real.cos t) := by fun_prop
  have he : traceCenter (center a) = (fun t => kernel (Real.sqrt (4 + a ^ 2 - 4 * a * Real.cos t))) := by
    funext t
    exact congrArg kernel (circle_dist a t)
  rw [he]
  exact kernel_smooth.comp (hg.sqrt fun t => (hpos t).ne')

private lemma short_trace {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ a : ℝ, 1 < a ∧ a < 3 / 2 ∧ 0 < traceCenter (center a) 0 ∧
      ∀ t ∈ Icc (-Real.pi) Real.pi, δ ≤ |t| → traceCenter (center a) t = 0 := by
  let q (a : ℝ) := 4 + a ^ 2 - 4 * a * Real.cos δ
  have hcos : Real.cos δ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0) hδπ.le hδ
  have h₁ : (1 : ℝ) ∈ {a | 1 < q a} := by dsimp [q]; linarith
  have hopen : IsOpen {a | 1 < q a} :=
    isOpen_lt continuous_const (by unfold q; fun_prop)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h₁)
  let d := min (ε / 2) (1 / 4)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
  let a := 1 + d
  have ha : 1 < a := by dsimp [a]; linarith
  have hb : a < 3 / 2 := by
    have := min_le_right (ε / 2) (1 / 4)
    dsimp [a, d]
    linarith
  have hq : 1 < q a := hsub (by
    change |a - 1| < ε
    rw [show a - 1 = d by dsimp [a]; ring, abs_of_pos hd]
    exact hdε)
  refine ⟨a, ha, hb, ?_, ?_⟩
  · have hd₀ : dist (circle 0) (center a) = 2 - a := by
      rw [circle_dist, Real.cos_zero, show 4 + a ^ 2 - 4 * a * 1 = (2 - a) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    have hp : 0 < 1 - (2 - a) := by linarith
    have hn : 0 ≤ 2 - a := by linarith
    unfold traceCenter kernel
    rw [hd₀, max_eq_left hp.le]
    positivity
  · intro t ht hδt
    have hcos' : Real.cos t ≤ Real.cos δ := by
      rw [← Real.cos_abs t]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hδ.le (abs_le.mpr ht) hδt
    have hpos : 0 ≤ 4 * a := by positivity
    have hdₜ := circle_dist_sq a t
    have hd₁ : 1 ≤ dist (circle t) (center a) := by
      have hm := mul_le_mul_of_nonneg_left hcos' hpos
      change 1 < 4 + a ^ 2 - 4 * a * Real.cos δ at hq
      by_contra! h
      have hnn := dist_nonneg (x := circle t) (y := center a)
      nlinarith [mul_nonneg hnn (sub_nonneg.mpr h.le)]
    unfold traceCenter kernel
    simp [max_eq_right (by linarith : 1 - dist (circle t) (center a) ≤ 0)]

private lemma interval_cauchy {g : ℝ → ℝ} (hg : Continuous g)
    {u v : ℝ} (huv : u ≤ v) :
    (∫ t in u..v, g t) ^ 2 ≤ (v - u) * ∫ t in u..v, g t ^ 2 := by
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  let J := ∫ t in u..v, g t
  let D := v - u
  have hD : 0 < D := sub_pos.mpr hlt
  have h₁ : Continuous (fun x => D ^ 2 * g x ^ 2) := by fun_prop
  have h₂ : Continuous (fun x => (2 * D * J) * g x) := by fun_prop
  have h₃ : Continuous (fun _ : ℝ => J ^ 2) := continuous_const
  have hsq : 0 ≤ ∫ t in u..v, (D * g t - J) ^ 2 :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ => sq_nonneg _
  have he :
      (∫ t in u..v, (D * g t - J) ^ 2) =
        D ^ 2 * (∫ t in u..v, g t ^ 2) - (2 * D * J) * J + D * J ^ 2 := by
    simp_rw [show ∀ t, (D * g t - J) ^ 2 =
        (D ^ 2 * g t ^ 2 - (2 * D * J) * g t) + J ^ 2 by intro t; ring]
    have hadd := intervalIntegral.integral_add (μ := volume) ((h₁.sub h₂).intervalIntegrable u v)
      (h₃.intervalIntegrable u v)
    simp only [Pi.sub_apply] at hadd
    rw [hadd,
      intervalIntegral.integral_sub (h₁.intervalIntegrable u v) (h₂.intervalIntegrable u v),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    rfl
  rw [he, show D ^ 2 * (∫ t in u..v, g t ^ 2) - (2 * D * J) * J + D * J ^ 2 =
    D * (D * (∫ t in u..v, g t ^ 2) - J ^ 2) by ring] at hsq
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsq hD)

private lemma short_interval_bound {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf₀ : 0 < f 0)
    (hsupp : ∀ t ∈ Icc (-Real.pi) Real.pi, δ ≤ |t| → f t = 0) :
    0 < l2Sq f ∧ l2Sq f ≤ (2 * δ) ^ 2 * l2Sq (deriv f) := by
  have hπ := Real.pi_pos
  have hsub : Icc (-δ) δ ⊆ Icc (-Real.pi) Real.pi :=
    Icc_subset_Icc (by linarith) hδπ.le
  have hleft : f (-δ) = 0 :=
    hsupp _ (hsub ⟨le_rfl, by linarith⟩) (by rw [abs_neg, abs_of_pos hδ])
  have hg : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hg2 : Continuous (fun t => deriv f t ^ 2) := hg.pow 2
  have hf2 : Continuous (fun t => f t ^ 2) := hf.continuous.pow 2
  constructor
  · unfold l2Sq
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact intervalIntegral.integral_pos (by linarith) hf2.continuousOn (fun _ _ => sq_nonneg _)
      ⟨0, ⟨by linarith, hπ.le⟩, by positivity⟩
  · have hpoint (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
        f t ^ 2 ≤ (2 * δ) * l2Sq (deriv f) := by
      have hftc : (∫ x in -δ..t, deriv f x) = f t := by
        rw [intervalIntegral.integral_deriv_eq_sub
          (fun x _ => hf.differentiable (by norm_num) x)
          (hg.intervalIntegrable _ _), hleft, sub_zero]
      have hc := interval_cauchy hg ht.1
      rw [hftc, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc] at hc
      have hi : (∫ x in Icc (-δ) t, deriv f x ^ 2) ≤ l2Sq (deriv f) := by
        apply setIntegral_mono_set hg2.integrableOn_Icc
          (Eventually.of_forall fun _ => sq_nonneg _)
        exact Eventually.of_forall (Icc_subset_Icc (by linarith) (ht.2.trans hδπ.le))
      exact hc.trans (mul_le_mul (by linarith [ht.2]) hi
        (integral_nonneg fun _ => sq_nonneg _) (by positivity))
    have hrestrict : l2Sq f = ∫ x in Icc (-δ) δ, f x ^ 2 := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub
      intro x hx
      have h : δ ≤ |x| := by
        by_contra! hn
        exact hx.2 ⟨(abs_lt.mp hn).1.le, (abs_lt.mp hn).2.le⟩
      rw [hsupp x hx.1 h]
      norm_num
    rw [hrestrict]
    calc
      _ ≤ ∫ _ in Icc (-δ) δ, (2 * δ) * l2Sq (deriv f) :=
        setIntegral_mono_on hf2.integrableOn_Icc continuous_const.integrableOn_Icc
          measurableSet_Icc hpoint
      _ = (2 * δ) ^ 2 * l2Sq (deriv f) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_const, smul_eq_mul]
        ring

private lemma first_derivative_bound (f : ℝ → ℝ) : l2Sq (deriv f) ≤ h32Sq f := by
  have h₁ : 0 ≤ l2Sq f := integral_nonneg fun _ => sq_nonneg _
  have h₂ : 0 ≤ ∫ t in Icc (-Real.pi) Real.pi, ∫ u in Icc (-Real.pi) Real.pi,
      (deriv f t - deriv f u) ^ 2 / (min |t - u| (2 * Real.pi - |t - u|)) ^ 2 :=
    integral_nonneg fun _ => integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold h32Sq
  linarith

/-- A fixed Wendland translate gives arbitrarily large boundary norm ratios. -/
private theorem counterexample : ¬ (type_of% @OMA.S_arxiv_1802_05904.main) := by
  classical
  rintro ⟨A, h₀, hA, hh₀, h⟩
  let r := min h₀ 1
  have hr : 0 < r := lt_min hh₀ zero_lt_one
  have hr₁ : r ≤ 1 := min_le_right _ _
  let B := A * (r / 2)⁻¹ ^ 3
  have hopen : IsOpen {δ : ℝ | B * (2 * δ) ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp
    (hopen.mem_nhds (show (0 : ℝ) ∈ {δ : ℝ | B * (2 * δ) ^ 2 < 1} by simp))
  let δ := min (ε / 2) (Real.pi / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith [Real.pi_pos])
  have hδπ : δ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hsmall : B * (2 * δ) ^ 2 < 1 := hεsub (by
    change |δ - 0| < ε
    rw [sub_zero, abs_of_pos hδ]
    exact (min_le_left _ _).trans_lt (by linarith))
  obtain ⟨a, ha, ha', hf₀, hfs⟩ := short_trace hδ hδπ
  obtain ⟨X, hz, hX, hs, hc⟩ := extend_net hr (center_mem (a := a) (by linarith) (by linarith))
  have hw : center (a - r / 2) ∈ disk := center_mem (by linarith) (by linarith)
  have hd : dist (center (a - r / 2)) (center a) = r / 2 := by
    rw [center_dist, show a - r / 2 - a = -(r / 2) by ring, abs_neg, abs_of_pos (by positivity)]
  obtain ⟨hfill₁, hfill₂⟩ := fill_bounds hc hs hz hw hd
  have hfill : 0 < fill X := (by positivity : 0 < r / 2).trans_le hfill₁
  have hs' : separated X (fill X) := fun x hx y hy hne => hfill₂.trans (hs x hx y hy hne)
  let f := traceCenter (center a)
  let c (x : Plane) : ℝ := if x = center a then 1 else 0
  have htrace : boundaryTrace X c = f := by
    funext t
    unfold boundaryTrace
    simp only [c, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos hz, f]
  have habove := h X hX hfill (hfill₂.trans (min_le_left _ _)) hs' c
  rw [htrace] at habove
  obtain ⟨hl2, hbound⟩ := short_interval_bound hδ hδπ (trace_smooth ha (by linarith)) hf₀ hfs
  change 0 < l2Sq f at hl2
  change l2Sq f ≤ (2 * δ) ^ 2 * l2Sq (deriv f) at hbound
  have hcoef : A * (fill X)⁻¹ ^ 3 ≤ B :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hfill (by positivity)).2 hfill₁) _) hA.le
  have hh : h32Sq f ≤ B * l2Sq f := habove.trans (mul_le_mul_of_nonneg_right hcoef hl2.le)
  have contra : l2Sq f ≤ (2 * δ) ^ 2 * (B * l2Sq f) :=
    hbound.trans (mul_le_mul_of_nonneg_left ((first_derivative_bound f).trans hh) (sq_nonneg _))
  have hlt : (2 * δ) ^ 2 * (B * l2Sq f) < l2Sq f := by
    rw [show (2 * δ) ^ 2 * (B * l2Sq f) = (B * (2 * δ) ^ 2) * l2Sq f by ring]
    simpa using mul_lt_mul_of_pos_right hsmall hl2
  exact (not_lt_of_ge contra) hlt

end
end OMA.WendlandBoundary

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1802_05904.main) :=
  OMA.WendlandBoundary.counterexample
