import OMAReductions.R_arxiv_2509_07792_R1_H1_R1


open Complex Filter Topology MeasureTheory Set

noncomputable def q1 (u : ℝ) : ℂ := (((⌊u⌋₊ : ℕ) : ℝ) - u : ℝ)

noncomputable def q2 : ℝ → ℂ := Set.indicator (Ioi 1) q1

theorem q3 {u : ℝ} (hu : 0 ≤ u) : ‖q1 u‖ ≤ 1 := by
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  rw [q1, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem q4 : Measurable q1 := by
  have h : Measurable fun u : ℝ => (((⌊u⌋₊ : ℕ) : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor
  exact Complex.measurable_ofReal.comp (h.sub measurable_id)

theorem q5 {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => q1 t * (t : ℂ) ^ (-(s + 1))) (Ioi a) := by
  have z1 : (-(s + 1)).re < -1 := by simp; linarith
  refine Integrable.bdd_mul (c := 1) (integrableOn_Ioi_cpow_of_lt z1 ha)
    q4.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  exact q3 (le_of_lt (lt_trans ha ht))

theorem q6 {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs ?_]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp

theorem q7 (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) + q1 t * (t : ℂ) ^ (-(s + 1)) := by
  have z63 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
    rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ z63, cpow_one]
  rw [e, q1]
  push_cast
  ring

theorem q8 {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      1 / (s - 1) + ∫ t in Ioi (1 : ℝ), q1 t * (t : ℂ) ^ (-(s + 1)) := by
  have z61 : 0 < s.re := by linarith
  have z1 : (-s).re < -1 := by simp; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => q7 s (lt_trans one_pos ht)),
    integral_add (integrableOn_Ioi_cpow_of_lt z1 one_pos) (q5 z61 one_pos),
    integral_Ioi_cpow_of_lt z1 one_pos]
  have z62 : s - 1 ≠ 0 := by
    intro h
    have : s.re = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have z72 : -s + 1 ≠ 0 := by
    intro h
    apply z62
    linear_combination -h
  congr 1
  rw [ofReal_one, one_cpow]
  field_simp
  ring

theorem q9 (s : ℂ) :
    mellin q2 (-s) = ∫ t in Ioi (1 : ℝ), q1 t * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  have e : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • q2 t =
      Set.indicator (Ioi 1) (fun t : ℝ => q1 t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [q2, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
        show -s - 1 = -(s + 1) by ring, mul_comm]
    · rw [q2, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

theorem q10 (t : ℝ) : ‖q2 t‖ ≤ 1 := by
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [q2, Set.indicator_of_mem ht]
    exact q3 (le_of_lt (lt_trans one_pos ht))
  · rw [q2, Set.indicator_of_notMem ht, norm_zero]
    exact zero_le_one

theorem q11 {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => mellin q2 (-z)) s := by
  have z25 : Measurable q2 := q4.indicator measurableSet_Ioi
  have z46 : LocallyIntegrableOn q2 (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K _ hK
    exact IntegrableOn.of_bound hK.measure_lt_top z25.aestronglyMeasurable 1
      (Eventually.of_forall fun t => q10 t)
  have h1 : q2 =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact q10 t
  have h2 : q2 =O[nhdsWithin 0 (Ioi 0)] fun x : ℝ => x ^ (-((-s).re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [q2, Set.indicator_of_notMem (fun h => by
      have := ht.2
      have h' : (1 : ℝ) < t := h
      linarith), norm_zero]
    positivity
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) z46 h1 (by simp; linarith) h2
    (by simp)
  exact hd.comp s differentiableAt_id.neg

theorem q12 {s : ℂ} (hs : 0 < s.re) (hs' : 0 < s.im) :
    riemannZeta s = s * (1 / (s - 1) + ∫ t in Ioi (1 : ℝ), q1 t * (t : ℂ) ^ (-(s + 1))) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} with hU
  have z36 : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have z53 : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have z2 : ∀ z ∈ U, z ≠ 1 := by
    intro z hz h
    have := hz.2
    rw [h] at this
    simp at this
  set F : ℂ → ℂ := fun z => z * (1 / (z - 1) + mellin q2 (-z)) with hF
  have z52 : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta (z2 z hz)).differentiableWithinAt
  have z51 : DifferentiableOn ℂ F U := by
    intro z hz
    have z64 : z - 1 ≠ 0 := sub_ne_zero.mpr (z2 z hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_id.mul (DifferentiableAt.add ?_ (q11 hz.1))
    exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) z64
  have hz0 : (2 + I : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp
  have z56 : riemannZeta =ᶠ[nhds (2 + I)] F := by
    have z26 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have z12 : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [z26.mem_nhds z12] with z hz
    rw [hF]
    simp only
    rw [q6 hz, q8 hz, q9]
  have z55 := (z52.analyticOnNhd z36).eqOn_of_preconnected_of_eventuallyEq
    (z51.analyticOnNhd z36) z53 hz0 z56
  have := z55 ⟨hs, hs'⟩
  rw [this, hF]
  simp only
  rw [q9]

theorem q13 {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi (1 : ℝ), q1 t * (t : ℂ) ^ (-(s + 1))‖ ≤ 1 / s.re := by
  have z1 : (-(s + 1)).re < -1 := by simp; linarith
  have z48 : (-(s + 1)).re + 1 = -s.re := by simp
  calc _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(s + 1)).re := by
        refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt z1 one_pos) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have z20 : (0 : ℝ) < t := lt_trans one_pos ht
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos z20]
        have h1 := q3 z20.le
        have hp : 0 ≤ t ^ (-(s + 1)).re := Real.rpow_nonneg z20.le _
        calc ‖q1 t‖ * t ^ (-(s + 1)).re ≤ 1 * t ^ (-(s + 1)).re := by gcongr
          _ = _ := one_mul _
    _ = 1 / s.re := by
        rw [integral_Ioi_rpow_of_lt z1 one_pos, Real.one_rpow, z48]
        field_simp

theorem q14 {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ s.im) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rw [q12 hs (by linarith), norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ (q13 hs))
  have z3 : (s - 1).im = s.im := by simp
  have h1 : 1 ≤ ‖s - 1‖ :=
    calc (1 : ℝ) ≤ s.im := hs'
      _ = |(s - 1).im| := by rw [z3, abs_of_pos (by linarith)]
      _ ≤ ‖s - 1‖ := abs_im_le_norm _
  rw [norm_div, norm_one, div_le_one (by linarith)]
  exact h1

theorem q15 {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rcases le_abs'.mp hs' with h | h
  · have h2 := q14 (s := (starRingEnd ℂ) s) (by simpa using hs) (by simp; linarith)
    have e : riemannZeta s = (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) s)) := by
      rw [← riemannZeta_conj, Complex.conj_conj]
    rw [e, norm_conj]
    simpa using h2
  · exact q14 hs h

theorem q16 {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, f x ≠ 0) :
    (∀ x ∈ Icc a b, 0 ≤ f x) ∨ (∀ x ∈ Icc a b, f x ≤ 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := hcon
  rcases lt_or_gt_of_ne (show x ≠ y by rintro rfl; linarith) with z22 | z22
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Ioo z22.le (hf.mono (Icc_subset_Icc hx.1 hy.2)) ⟨hfx, hfy⟩
    exact h z ⟨by linarith [hx.1, hz.1], by linarith [hy.2, hz.2]⟩ hz0
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Ioo' z22.le (hf.mono (Icc_subset_Icc hy.1 hx.2)) ⟨hfx, hfy⟩
    exact h z ⟨by linarith [hy.1, hz.1], by linarith [hx.2, hz.2]⟩ hz0

theorem q17 {φ φ' : ℝ → ℂ} (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (hc : Continuous fun x => φ' x / φ x) (z6 : ∀ x, φ x ≠ 0) {a b : ℝ} (z9 : a ≤ b)
    (z7 : (∀ x ∈ Icc a b, 0 ≤ (φ x).re) ∨ (∀ x ∈ Icc a b, (φ x).re ≤ 0)) :
    |∫ x in a..b, (φ' x / φ x).im| ≤ Real.pi := by
  obtain ⟨u, hu, z5⟩ : ∃ u : ℂ, u ≠ 0 ∧ ∀ x ∈ Icc a b, 0 ≤ (u * φ x).re := by
    rcases z7 with h | h
    · exact ⟨1, one_ne_zero, fun x hx => by simpa using h x hx⟩
    · exact ⟨-1, by norm_num, fun x hx => by simpa using h x hx⟩
  have z29 : ∀ x ∈ Icc a b, u * φ x ∈ slitPlane := by
    intro x hx
    rw [mem_slitPlane_iff]
    rcases (z5 x hx).lt_or_eq with h | h
    · exact Or.inl h
    · right
      intro z3
      have h0 : u * φ x = 0 := Complex.ext (by rw [zero_re]; exact h.symm) (by rw [zero_im]; exact z3)
      exact mul_ne_zero hu (z6 x) h0
  have z42 : ∀ x ∈ uIcc a b, HasDerivAt (fun t => Complex.log (u * φ t)) (φ' x / φ x) x := by
    intro x hx
    rw [uIcc_of_le z9] at hx
    have := ((hd x).const_mul u).clog_real (z29 x hx)
    rwa [mul_div_mul_left _ _ hu] at this
  have z4 : IntervalIntegrable (fun x => φ' x / φ x) volume a b := hc.intervalIntegrable a b
  have z43 := intervalIntegral.integral_eq_sub_of_hasDerivAt z42 z4
  have z1 : (fun x => (φ' x / φ x).im) = fun x => imCLM (φ' x / φ x) := by
    funext x
    rw [imCLM_apply]
  rw [z1, ContinuousLinearMap.intervalIntegral_comp_comm imCLM z4, z43, imCLM_apply,
    sub_im, log_im, log_im]
  have h1 := abs_arg_le_pi_div_two_iff.mpr (z5 b ⟨z9, le_rfl⟩)
  have h2 := abs_arg_le_pi_div_two_iff.mpr (z5 a ⟨le_rfl, z9⟩)
  calc |arg (u * φ b) - arg (u * φ a)| ≤ |arg (u * φ b)| + |arg (u * φ a)| := abs_sub _ _
    _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add h1 h2
    _ = Real.pi := by ring

theorem q18 (S : Finset ℝ) {a b c : ℝ} (hac : a < c) (hcb : c < b) (hc : c ∈ S) :
    (S.filter (fun x => a < x ∧ x < c)).card + (S.filter (fun x => c < x ∧ x < b)).card + 1 ≤
      (S.filter (fun x => a < x ∧ x < b)).card := by
  have z24 : Disjoint (S.filter (fun x => a < x ∧ x < c)) (S.filter (fun x => c < x ∧ x < b)) := by
    rw [Finset.disjoint_left]
    intro x z40 z41
    rw [Finset.mem_filter] at z40 z41
    linarith [z40.2.2, z41.2.1]
  have z47 : S.filter (fun x => a < x ∧ x < c) ∪ S.filter (fun x => c < x ∧ x < b) ⊆
      (S.filter (fun x => a < x ∧ x < b)).erase c := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_erase, Finset.mem_filter]
    rcases hx with hx | hx
    · rw [Finset.mem_filter] at hx
      exact ⟨by linarith [hx.2.2], hx.1, hx.2.1, by linarith [hx.2.2]⟩
    · rw [Finset.mem_filter] at hx
      exact ⟨by linarith [hx.2.1], hx.1, by linarith [hx.2.1], hx.2.2⟩
  have z14 : c ∈ S.filter (fun x => a < x ∧ x < b) := Finset.mem_filter.mpr ⟨hc, hac, hcb⟩
  have h1 := Finset.card_le_card z47
  rw [Finset.card_union_of_disjoint z24, Finset.card_erase_of_mem z14] at h1
  have h2 := Finset.card_pos.mpr ⟨c, z14⟩
  omega

theorem q19 {φ φ' : ℝ → ℂ} (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (hc : Continuous fun x => φ' x / φ x) (z6 : ∀ x, φ x ≠ 0) (S : Finset ℝ) :
    ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → (∀ x ∈ Ioo a b, (φ x).re = 0 → x ∈ S) →
      (S.filter (fun x => a < x ∧ x < b)).card = n →
      |∫ x in a..b, (φ' x / φ x).im| ≤ Real.pi * (n + 1) := by
  have z65 : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have z4 : ∀ p q : ℝ, IntervalIntegrable (fun x => (φ' x / φ x).im) volume p q := fun p q =>
    (Complex.continuous_im.comp hc).intervalIntegrable p q
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b z9 hS hn
  by_cases hz : ∃ c ∈ Ioo a b, (φ c).re = 0
  · obtain ⟨c, hc', hc0⟩ := hz
    have z37 := hS c hc' hc0
    have z13 := q18 S hc'.1 hc'.2 z37
    rw [hn] at z13
    have h1 := ih _ (by omega) a c hc'.1.le
      (fun x hx z11 => hS x ⟨hx.1, hx.2.trans hc'.2⟩ z11) rfl
    have h2 := ih _ (by omega) c b hc'.2.le
      (fun x hx z11 => hS x ⟨hc'.1.trans hx.1, hx.2⟩ z11) rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (z4 a c) (z4 c b)]
    have z54 : ((S.filter (fun x => a < x ∧ x < c)).card : ℝ) +
        (S.filter (fun x => c < x ∧ x < b)).card + 1 ≤ n := by exact_mod_cast z13
    have z16 := Real.pi_pos
    calc _ ≤ |∫ x in a..c, (φ' x / φ x).im| + |∫ x in c..b, (φ' x / φ x).im| := abs_add_le _ _
      _ ≤ Real.pi * ((S.filter (fun x => a < x ∧ x < c)).card + 1) +
          Real.pi * ((S.filter (fun x => c < x ∧ x < b)).card + 1) := add_le_add h1 h2
      _ ≤ Real.pi * (n + 1) := by nlinarith
  · push Not at hz
    have z7 := q16 (f := fun x => (φ x).re)
      ((Complex.continuous_re.comp z65).continuousOn) hz
    have z16 := Real.pi_pos
    have z73 : (0 : ℝ) ≤ n := n.cast_nonneg
    calc _ ≤ Real.pi := q17 hd hc z6 z9 z7
      _ ≤ Real.pi * (n + 1) := by nlinarith

theorem q20 :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
  have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  have e1 : (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) = fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2 := by
    funext n
    push_cast
    ring
  have e2 : (∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2) = 1 := by norm_num [Finset.sum_range_succ]
  rw [e2, e1] at h
  exact h

theorem q21 (t : ℝ) :
    ‖riemannZeta (2 + t * I) - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs : 1 < (2 + t * I : ℂ).re := by simp
  have z8 : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 + t * I)) := by
    have := (Complex.summable_one_div_nat_cpow (p := 2 + t * I)).mpr hs
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; rfl
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, z8.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  have hb : ∀ n : ℕ, ‖1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ (2 + t * I)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have z5 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have z23 : (((n + 1 : ℕ) : ℂ)) + 1 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [z23, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos z5]
    simp
  exact tsum_of_norm_bounded q20 hb

theorem q22 (t : ℝ) : 1 / 3 ≤ (riemannZeta (2 + t * I)).re := by
  have h := q21 t
  have h2 := abs_re_le_norm (riemannZeta (2 + t * I) - 1)
  rw [sub_re, one_re] at h2
  have h3 := neg_abs_le ((riemannZeta (2 + t * I)).re - 1)
  have z16 := Real.pi_lt_d2
  have z69 := Real.pi_pos
  nlinarith

noncomputable def q23 (T : ℝ) (z : ℂ) : ℂ :=
  (riemannZeta (z + T * I) + riemannZeta (z - T * I)) / 2

theorem q24 (T x : ℝ) : q23 T x = ((riemannZeta (x + T * I)).re : ℂ) := by
  have e : (x : ℂ) - T * I = (starRingEnd ℂ) ((x : ℂ) + T * I) := by
    simp [sub_eq_add_neg]
  rw [q23, e, riemannZeta_conj, add_conj]
  push_cast
  ring

theorem q25 {T : ℝ} (hT : 2 ≤ T) :
    DifferentiableOn ℂ (q23 T) (Metric.ball 2 2) := by
  intro z hz
  have z74 : ‖z - 2‖ < 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have z3 : |z.im| < 2 := by
    have h := abs_im_le_norm (z - 2)
    have e : (z - 2).im = z.im := by simp
    rw [e] at h
    linarith
  have z44 := abs_lt.mp z3
  have h1 : z + T * I ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have h2 : z - T * I ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  apply DifferentiableAt.differentiableWithinAt
  exact (((differentiableAt_riemannZeta h1).comp z (differentiableAt_id.add_const _)).add
    ((differentiableAt_riemannZeta h2).comp z (differentiableAt_id.sub_const _))).div_const 2

theorem q26 {T : ℝ} (hT : 20 ≤ T) :
    ∀ z ∈ Metric.sphere (2 : ℂ) |(7 / 4 : ℝ)|, ‖q23 T z‖ ≤ 5 * (T + 4) := by
  have z34 : 0 < T := by linarith
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm, abs_of_pos (by norm_num)] at hz
  have z1 := abs_re_le_norm (z - 2)
  have z3 := abs_im_le_norm (z - 2)
  have e1 : (z - 2).re = z.re - 2 := by simp
  have e2 : (z - 2).im = z.im := by simp
  rw [hz, e1] at z1
  rw [hz, e2] at z3
  have z70 := abs_le.mp z1
  have z44 := abs_le.mp z3
  have z75 : ‖z‖ ≤ 15 / 4 := by
    calc ‖z‖ = ‖(z - 2) + 2‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = 15 / 4 := by rw [hz]; norm_num
  have z35 : ‖(T : ℂ) * I‖ = T := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg z34.le]
  have z76 : 1 / 4 ≤ z.re := by linarith
  have z68 : 1 / z.re ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have z66 : 0 ≤ 1 / z.re := by
    have : 0 < z.re := by linarith
    positivity
  have b1 : ‖riemannZeta (z + T * I)‖ ≤ 5 * (T + 4) := by
    have er : (z + T * I).re = z.re := by simp
    have ei : (z + T * I).im = z.im + T := by simp
    have h := q15 (s := z + T * I) (by rw [er]; linarith)
      (by rw [ei, abs_of_pos (by linarith)]; linarith)
    have hn : ‖z + T * I‖ ≤ 15 / 4 + T := (norm_add_le _ _).trans (by rw [z35]; linarith)
    rw [er] at h
    calc _ ≤ ‖z + T * I‖ * (1 + 1 / z.re) := h
      _ ≤ (15 / 4 + T) * (1 + 4) := by gcongr
      _ ≤ 5 * (T + 4) := by linarith
  have b2 : ‖riemannZeta (z - T * I)‖ ≤ 5 * (T + 4) := by
    have er : (z - T * I).re = z.re := by simp
    have ei : (z - T * I).im = z.im - T := by simp
    have h := q15 (s := z - T * I) (by rw [er]; linarith)
      (by rw [ei, abs_of_neg (by linarith)]; linarith)
    have hn : ‖z - T * I‖ ≤ 15 / 4 + T := (norm_sub_le _ _).trans (by rw [z35]; linarith)
    rw [er] at h
    calc _ ≤ ‖z - T * I‖ * (1 + 1 / z.re) := h
      _ ≤ (15 / 4 + T) * (1 + 4) := by gcongr
      _ ≤ 5 * (T + 4) := by linarith
  have z8 := norm_add_le (riemannZeta (z + T * I)) (riemannZeta (z - T * I))
  rw [q23, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)]
  linarith

theorem q27 {T : ℝ} (hT : 20 ≤ T) (hz : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    |∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im| ≤
      Real.pi * (Real.log (15 * (T + 4)) / Real.log (7 / 6) + 1) := by
  have z34 : 0 < T := by linarith
  have z39 : AnalyticOnNhd ℂ (q23 T) (Metric.ball 2 2) :=
    (q25 (by linarith)).analyticOnNhd Metric.isOpen_ball
  have z30 : Metric.closedBall (2 : ℂ) |(7 / 4 : ℝ)| ⊆ Metric.ball 2 2 := by
    rw [abs_of_pos (by norm_num)]
    exact Metric.closedBall_subset_ball (by norm_num)
  have z31 : Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)| ⊆ Metric.ball 2 2 := by
    rw [abs_of_pos (by norm_num)]
    exact Metric.closedBall_subset_ball (by norm_num)
  have z57 : q23 T 2 = ((riemannZeta (2 + T * I)).re : ℂ) := by
    have h := q24 T 2
    push_cast at h
    exact h
  have z71 := q22 T
  have z19 : ‖q23 T 2‖ = (riemannZeta (2 + T * I)).re := by
    rw [z57, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have z15 : q23 T 2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at z19
    linarith
  have hJ := AnalyticOnNhd.sum_divisor_le (c := 2) (r := 3 / 2) (R := 7 / 4) (M := 5 * (T + 4))
    (by norm_num) (by norm_num) (by linarith) (z39.mono z30) z15 (q26 hT)
  have hA : AnalyticOnNhd ℂ (q23 T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) := z39.mono z31
  have z0 : (Function.support
      (MeromorphicOn.divisor (q23 T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|))).Finite :=
    (MeromorphicOn.divisor (q23 T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|)).finiteSupport
      (isCompact_closedBall _ _)
  have z8 : ∑ᶠ u, MeromorphicOn.divisor (q23 T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u =
      ∑ u ∈ z0.toFinset,
        MeromorphicOn.divisor (q23 T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u :=
    finsum_eq_sum_of_support_subset _ (by simp)
  have z17 : (z0.toFinset.card : ℤ) ≤ ∑ u ∈ z0.toFinset,
      MeromorphicOn.divisor (q23 T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have h1 : MeromorphicOn.divisor (q23 T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u ≠ 0 := by
      simpa using hu
    have h2 : 0 ≤ MeromorphicOn.divisor (q23 T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA u
    push_cast
    omega
  have z33 : (2 : ℂ) ∈ Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)| :=
    Metric.mem_closedBall_self (abs_nonneg _)
  have z27 : analyticOrderAt (q23 T) 2 ≠ ⊤ := by
    rw [(hA 2 z33).analyticOrderAt_eq_zero.mpr z15]
    exact ENat.zero_ne_top
  have z32 : ∀ x ∈ Ioo (1 / 2 : ℝ) 2, (riemannZeta (x + T * I)).re = 0 →
      x ∈ z0.toFinset.image Complex.re := by
    intro x hx z11
    have z21 : (x : ℂ) ∈ Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)| := by
      rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos (by norm_num)]
      have e : (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have z58 : q23 T x = 0 := by rw [q24, z11, ofReal_zero]
    have z28 : analyticOrderAt (q23 T) x ≠ ⊤ :=
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hA
        (convex_closedBall _ _).isPreconnected z33 z21 z27
    have z10 : analyticOrderAt (q23 T) x ≠ 0 := fun h =>
      ((hA x z21).analyticOrderAt_eq_zero.mp h) z58
    have z50 : MeromorphicOn.divisor (q23 T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) x ≠ 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA z21]
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp z28
      rw [← hm] at z10 ⊢
      have z60 : m ≠ 0 := by
        rintro rfl
        exact z10 rfl
      simpa using z60
    have z12 : (x : ℂ) ∈ z0.toFinset := by simpa using z50
    exact Finset.mem_image.mpr ⟨x, z12, ofReal_re x⟩
  have z2 : ∀ x : ℝ, (x : ℂ) + T * I ≠ 1 := fun x h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => riemannZeta (y + T * I))
      (deriv riemannZeta (x + T * I)) x := by
    intro x
    have hζ : HasDerivAt riemannZeta (deriv riemannZeta (x + T * I)) (x + T * I) :=
      (differentiableAt_riemannZeta (z2 x)).hasDerivAt
    exact (HasDerivAt.comp_add_const (x : ℂ) ((T : ℂ) * I) hζ).comp_ofReal
  have z6 : ∀ x : ℝ, riemannZeta (x + T * I) ≠ 0 := fun x h => hz _ h (by simp)
  have z38 : Continuous fun x : ℝ => (x + T * I : ℂ) := by fun_prop
  have hc : Continuous fun x : ℝ => deriv riemannZeta (x + T * I) / riemannZeta (x + T * I) := by
    have h1 : Continuous fun x : ℝ => riemannZeta (x + T * I) :=
      differentiableOn_riemannZeta.continuousOn.comp_continuous z38 z2
    have h2 : Continuous fun x : ℝ => deriv riemannZeta (x + T * I) :=
      (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).continuousOn.comp_continuous
        z38 z2
    exact h2.div h1 z6
  have hW : (fun σ : ℝ => (logDeriv riemannZeta (σ + T * I)).im) =
      fun x : ℝ => (deriv riemannZeta (x + T * I) / riemannZeta (x + T * I)).im := by
    funext x
    rw [logDeriv_apply]
  rw [hW]
  have z18 := q19 hd hc z6 (z0.toFinset.image Complex.re) _ (1 / 2) 2 (by norm_num)
    z32 rfl
  have z45 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have z37 : (((z0.toFinset.image Complex.re).filter (fun x => 1 / 2 < x ∧ x < 2)).card : ℝ) ≤
      Real.log (15 * (T + 4)) / Real.log (7 / 6) := by
    have e1 := Finset.card_filter_le (z0.toFinset.image Complex.re)
      (fun x => 1 / 2 < x ∧ x < 2)
    have e2 : (z0.toFinset.image Complex.re).card ≤ z0.toFinset.card := Finset.card_image_le
    have e3 : (z0.toFinset.card : ℝ) ≤ ((∑ᶠ u, MeromorphicOn.divisor (q23 T)
        (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u : ℤ) : ℝ) := by
      rw [z8]
      exact_mod_cast z17
    have e4 : Real.log (5 * (T + 4) / ‖q23 T 2‖) / Real.log (7 / 4 / (3 / 2)) ≤
        Real.log (15 * (T + 4)) / Real.log (7 / 6) := by
      rw [show (7 / 4 : ℝ) / (3 / 2) = 7 / 6 by norm_num]
      gcongr
      rw [z19, div_le_iff₀ (by linarith)]
      nlinarith
    calc _ ≤ (z0.toFinset.card : ℝ) := by exact_mod_cast e1.trans e2
      _ ≤ _ := e3
      _ ≤ _ := hJ
      _ ≤ _ := e4
  calc _ ≤ Real.pi * ((((z0.toFinset.image Complex.re).filter
        (fun x => 1 / 2 < x ∧ x < 2)).card : ℝ) + 1) := z18
    _ ≤ _ := by gcongr

theorem q28 : OMA.R_arxiv_2509_07792_R1_H1_R1.H4 := by
  refine ⟨Real.pi * (2 / Real.log (7 / 6) + 1), ?_⟩
  filter_upwards [eventually_ge_atTop (20 : ℝ)] with T hT hz
  have h := q27 hT hz
  have z45 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have z67 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he := Real.exp_one_lt_d9
    norm_num at he
    linarith
  have z59 : Real.log (15 * (T + 4)) ≤ 2 * Real.log T := by
    have z49 : 15 * (T + 4) ≤ T ^ 2 := by nlinarith
    calc Real.log (15 * (T + 4)) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) z49
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  refine h.trans ?_
  have z16 := Real.pi_pos
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ z16.le
  calc Real.log (15 * (T + 4)) / Real.log (7 / 6) + 1 ≤
        2 * Real.log T / Real.log (7 / 6) + Real.log T := by
        gcongr
    _ = (2 / Real.log (7 / 6) + 1) * Real.log T := by ring


theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H1_R1.H4 :=
  q28
