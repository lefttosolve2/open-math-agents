import OMAStatements.S_arxiv_1903_05788

open Filter Set MeasureTheory OMA.S_arxiv_1903_05788
open scoped Topology ENNReal Interval

noncomputable section

namespace CrowdAvoidance

private def terminal (i : Bool) (x : ℝ) : ℝ :=
  if i then max (1 - 2*x) 0 else max (2*x - 1) 0

private theorem terminal_regular (i : Bool) : LipschitzWith 2 (terminal i) := by
  have h (sgn : ℝ) (hs : |sgn| = 2) :
      LipschitzWith 2 (fun x : ℝ => sgn*x - sgn/2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_ofNat]
    rw [show sgn*x - sgn/2 - (sgn*y - sgn/2) = sgn*(x-y) by ring, abs_mul, hs]
  cases i
  · change LipschitzWith 2 (fun x : ℝ => max (2*x-1) 0)
    simpa using (h 2 (by norm_num)).max_const 0
  · convert (h (-2) (by norm_num)).max_const 0 using 1
    ext x
    simp only [terminal, ↓reduceIte]
    congr 1
    ring

private def game : Game where
  T := 2
  pos_T := by norm_num
  eta := 0
  nonneg_eta := le_rfl
  initial := 1/2
  initial_mem := by norm_num
  residence := fun _ _ => 0
  terminal := terminal
  cost_regular := by
    refine ⟨2, ?_, fun i => (terminal_regular i).lipschitzOnWith⟩
    intro i
    exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.weaken (by norm_num)

private def midpoint (_ : ℝ) : ℝ := 1/2

private theorem midpoint_mass : game.massPath midpoint := by
  refine ⟨rfl, ?_, continuousOn_const⟩
  intro t ht
  norm_num [midpoint]

private def growth (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in 0..t, (k : ℝ) * v s)

private def denominator (e : ℝ → ℝ) (k : ℕ) (c t : ℝ) : ℝ :=
  1 + ((k : ℝ) + 1/2) * c * ∫ s in 0..t, e s

private theorem growth_positive (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : 0 < growth v k t :=
  Real.exp_pos _

private theorem denominator_positive (k : ℕ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (v : ℝ → ℝ) : 0 < denominator (growth v k) k c t := by
  have hi : 0 ≤ ∫ s in 0..t, growth v k s :=
    intervalIntegral.integral_nonneg ht fun s _ => (growth_positive v k s).le
  unfold denominator
  positivity

private def initialValue (N k : ℕ) : ℝ := max (2 * (k : ℝ) / N - 1) 0

private theorem initialValue_nonneg (N k : ℕ) : 0 ≤ initialValue N k := le_max_right _ _

private def values (N : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | k+1 => fun t =>
    initialValue N (k+1) * growth (values N k) (k+1) (max t 0) /
      denominator (growth (values N k) (k+1)) (k+1) (initialValue N (k+1)) (max t 0)

private theorem values_initial (N k : ℕ) : values N k 0 = initialValue N k := by
  cases k <;> simp [values, initialValue, growth, denominator]

private theorem values_nonneg (N k : ℕ) (t : ℝ) : 0 ≤ values N k t := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    unfold values
    exact div_nonneg (mul_nonneg (initialValue_nonneg ..) (growth_positive ..).le)
      (denominator_positive _ (initialValue_nonneg ..) (le_max_right _ _) _).le

private theorem values_zero (N k : ℕ) (t : ℝ) (h : 2*k ≤ N) : values N k t = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hk : 2 * (↑(k+1) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
    have hc : initialValue N (k+1) = 0 := by
      unfold initialValue
      rw [max_eq_right]
      linarith [(div_le_iff₀ hN).2 (show 2 * (↑(k+1) : ℝ) ≤ 1 * N by linarith)]
    simp only [values, hc, zero_mul, zero_div]

private theorem growth_continuous {v : ℝ → ℝ} (hv : Continuous v) (k : ℕ) :
    Continuous (growth v k) :=
  Real.continuous_exp.comp
    (intervalIntegral.differentiable_integral_of_continuous (a := 0)
      (continuous_const.mul hv : Continuous (fun t => (k : ℝ) * v t))).continuous

private theorem values_continuous (N k : ℕ) : Continuous (values N k) := by
  induction k with
  | zero => exact continuous_const
  | succ k hk =>
    unfold values denominator
    have hE := growth_continuous hk (k+1)
    have hI := (intervalIntegral.differentiable_integral_of_continuous (a := 0) hE).continuous
    have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
    apply Continuous.div
    · exact continuous_const.mul (hE.comp hmax)
    · exact continuous_const.add (continuous_const.mul (hI.comp hmax))
    · exact fun t => (denominator_positive _
        (initialValue_nonneg ..) (le_max_right _ _) _).ne'

private theorem integral_derivative {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in 0..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem values_derivative (N k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
    HasDerivWithinAt (values N k)
      (values N k t * ((k : ℝ) * values N (k-1) t -
        ((k : ℝ) + 1/2) * values N k t)) (Icc 0 2) t := by
  cases k with
  | zero => simpa [values] using hasDerivWithinAt_const t (Icc (0 : ℝ) 2) (0 : ℝ)
  | succ k =>
    let j : ℕ := k+1
    let c : ℝ := initialValue N j
    let a : ℝ := (j : ℝ) + 1/2
    let e := growth (values N k) j
    let d := denominator e j c
    have he : Continuous e := growth_continuous (values_continuous N k) j
    have he' : HasDerivAt e (e t * ((j : ℝ) * values N k t)) t :=
      (integral_derivative (continuous_const.mul (values_continuous N k)) t).exp
    have hd' : HasDerivAt d (a*c*e t) t :=
      (integral_derivative he t).const_mul (a*c) |>.const_add 1
    have hd : d t ≠ 0 := (denominator_positive j (initialValue_nonneg ..) ht.1 _).ne'
    have h := ((he'.const_mul c).div hd' hd).hasDerivWithinAt (s := Icc (0 : ℝ) 2)
    have hEq : ∀ z ∈ Icc (0 : ℝ) 2, values N j z = c * e z / d z := by
      intro z hz
      have hmax : max z 0 = z := max_eq_left hz.1
      simp only [j, values, hmax, c, e, d]
    change HasDerivWithinAt (values N j)
      (values N j t * ((j : ℝ) * values N k t - a * values N j t)) (Icc 0 2) t
    rw [hEq t ht]
    have h' := h.congr_of_mem hEq ht
    convert h' using 1 <;> first | rfl | field_simp [hd]

private def finiteValue (N : ℕ) : Value := fun _ k t => values N k (2-t)

private theorem finite_controls (N k : ℕ) (t : ℝ) (i : Bool) :
    OMA.S_arxiv_1903_05788.control (finiteValue N) N i k t = values N k (2-t) := by
  unfold OMA.S_arxiv_1903_05788.control positivePart finiteValue
  by_cases hk : 2*k ≤ N
  · rw [values_zero _ _ _ hk]
    have h := values_nonneg N (N-k) (2-t)
    rw [max_eq_right]
    linarith
  · have hcomp : 2*(N-k) ≤ N := by omega
    rw [values_zero _ _ _ hcomp, sub_zero, max_eq_left (values_nonneg ..)]

private theorem finite_hjb (N : ℕ) (hN : 0 < N) : game.finiteHJB N (finiteValue N) := by
  intro i k hk
  constructor
  · change values N k (2-2) = terminal i (otherZeroShare N i k)
    rw [sub_self, values_initial]
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    cases i
    · simp [terminal, otherZeroShare, initialValue, mul_div_assoc]
    · simp only [terminal, otherZeroShare, ↓reduceIte, initialValue]
      congr 1
      rw [Nat.cast_sub hk]
      field_simp
      ring
  · intro t ht
    have ht' : 2 - t ∈ Icc (0 : ℝ) 2 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have hd := (values_derivative N k (2-t) ht').comp t
      (((hasDerivAt_id t).const_sub 2).hasDerivWithinAt)
      (show MapsTo (fun s : ℝ => 2-s) (Icc 0 2) (Icc 0 2)
        from fun s hs => ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩)
    rw [finite_controls, finite_controls]
    simp only [game, finiteValue, zero_mul, add_zero] at *
    have hop : 2*(N-k-1) ≤ N ∨ 2*(k+1) ≤ N := by omega
    rcases hop with hop | hop
    · rw [values_zero N _ _ hop]
      convert hd using 1 <;> first | rfl | ring
    · have hk' : 2*k ≤ N := by omega
      rw [values_zero N (k+1) _ hop, values_zero N k _ hk']
      simp only [values_zero N k _ hk'] at hd
      convert hd using 1 <;> first | rfl | ring

private def balanced (N : ℕ) : ℕ := (N+1)/2

private def balancedPath (N : ℕ) : CountPath N where
  counts := fun _ => ⟨balanced N, by unfold balanced; omega⟩
  rightContinuous := fun _ => ⟨1, zero_lt_one, fun _ _ => rfl⟩
  leftLimits := fun _ => ⟨1, zero_lt_one, _, fun _ _ => rfl⟩

private theorem measurable_count (N : ℕ) (r : ℝ) :
    Measurable (fun w : CountPath N => w r) := by
  have h : Measurable (CountPath.counts : CountPath N → ℝ → Fin (N+2)) :=
    Measurable.of_comap_le le_rfl
  exact Measurable.comp (by fun_prop : Measurable (fun q : Fin (N+2) => q.val))
    ((measurable_pi_apply r).comp h)

private theorem balanced_rate (N l : ℕ) (t : ℝ) :
    game.countRate (finiteValue N) N t (balanced N) l = 0 := by
  have hu : 2*(N-balanced N) ≤ N := by unfold balanced; omega
  have hd : 2*(balanced N-1) ≤ N := by unfold balanced; omega
  unfold Game.countRate
  rw [finite_controls, finite_controls, values_zero _ _ _ hu, values_zero _ _ _ hd]
  simp only [game, add_zero, mul_zero, neg_zero]
  split_ifs <;> rfl

private theorem dirac_balanced_law (N : ℕ) :
    game.countLaw N (finiteValue N) (balanced N) (Measure.dirac (balancedPath N)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · exact (ae_dirac_iff ((measurable_count N 0) (measurableSet_singleton _))).2 rfl
  · intro m obs seen s hs hobs t ht l hl
    have hmeasure (r : ℝ) (q : ℕ) :
        ((Measure.dirac (balancedPath N)) {w : CountPath N |
          (∀ j, w (obs j) = seen j) ∧ w r = q}).toReal =
          if (∀ j, balanced N = seen j) ∧ balanced N = q then 1 else 0 := by
      classical
      have hmeas : MeasurableSet {w : CountPath N | (∀ j, w (obs j) = seen j) ∧ w r = q} := by
        rw [show {w : CountPath N | (∀ j, w (obs j) = seen j) ∧ w r = q} =
            ((⋂ j : Fin m, (fun w : CountPath N => w (obs j)) ⁻¹' {seen j}) ∩
              (fun w : CountPath N => w r) ⁻¹' {q}) by ext w; simp]
        exact (MeasurableSet.iInter fun j : Fin m =>
          (measurable_count N (obs j)) (measurableSet_singleton (seen j))).inter
          ((measurable_count N r) (measurableSet_singleton q))
      rw [Measure.dirac_apply' _ hmeas]
      by_cases hh : (∀ j, balanced N = seen j) ∧ balanced N = q
      · rw [if_pos hh, Set.indicator_of_mem (show balancedPath N ∈ _ from hh)]
        simp
      · rw [if_neg hh, Set.indicator_of_notMem (show balancedPath N ∉ _ from hh)]
        simp
    classical
    simp only [hmeasure]
    have hsum : (∑ k ∈ Finset.range (N+2),
        (if (∀ j, balanced N = seen j) ∧ balanced N = k then (1:ℝ) else 0) *
          game.countRate (finiteValue N) N t k l) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      split_ifs with h
      · rw [← h.2, balanced_rate, mul_zero]
      · rw [zero_mul]
    rw [hsum]
    exact hasDerivWithinAt_const t _ _

private theorem balanced_error (N : ℕ) :
    |(balanced N : ℝ) / ((N+1 : ℕ) : ℝ) - 1/2| ≤ 1 / ((N+1 : ℕ) : ℝ) := by
  have hb₁ : 2 * (balanced N : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * balanced N ≤ N+1 by unfold balanced; omega)
  have hb₂ : ((N+1 : ℕ) : ℝ) ≤ 2 * (balanced N : ℝ) + 1 := by
    exact_mod_cast (show N+1 ≤ 2 * balanced N+1 by unfold balanced; omega)
  have hn : 0 < ((N+1 : ℕ) : ℝ) := by positivity
  have hb : (balanced N : ℝ) / ((N+1 : ℕ) : ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hn).2
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hb)]
  apply (le_div_iff₀ hn).2
  field_simp
  nlinarith

private theorem midpoint_fluid : game.fluidLimit midpoint := by
  refine ⟨midpoint_mass, balanced, finiteValue, fun N => Measure.dirac (balancedPath N), ?_, ?_, ?_⟩
  · exact fun N hN => ⟨by unfold balanced; omega, finite_hjb N hN, dirac_balanced_law N⟩
  · apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun N hN => ?_⟩
    rw [Real.dist_eq]
    apply (balanced_error N).trans_lt
    apply (div_lt_iff₀ (by positivity)).2
    have hKN : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hmul := (div_lt_iff₀ hε).1 hK
    push_cast
    nlinarith
  · intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop K] with N hN
    have hdist : |(balanced N : ℝ) / ((N+1 : ℕ) : ℝ) - 1/2| < ε := by
      apply (balanced_error N).trans_lt
      apply (div_lt_iff₀ (by positivity)).2
      have hKN : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hmul := (div_lt_iff₀ hε).1 hK
      push_cast
      nlinarith
    rw [Measure.dirac_apply_of_mem (a := balancedPath N)
        (show balancedPath N ∈ {w | ∀ t ∈ game.interval,
          |(w t : ℝ) / ((N+1 : ℕ) : ℝ) - midpoint t| < ε} from fun _ _ => hdist)]
    simp

private def endUpdate (a : ℝ) : ℝ := -a * (2 + |a|) / (1 + |a|)^2

private def responseMass (a t : ℝ) : ℝ :=
  1/2 - a * t*(2 + |a| *(2-t/2))/(4*(1 + |a|)^2)

private def responseValue (a t : ℝ) : ℝ :=
  -a / (1 + |a| *(1-t/2))

private theorem response_end (a : ℝ) : 2*responseMass a 2-1 = endUpdate a := by
  unfold responseMass endUpdate
  have h : 1+|a| ≠ 0 := by positivity
  field_simp
  ring

private theorem response_error (a t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
    |responseMass a t - midpoint t| ≤ 1/2 ∧ |responseMass a t - midpoint t| ≤ |a| := by
  have ha := abs_nonneg a
  have ht₀ := ht.1
  have ht₂ := ht.2
  have hden : 0 < (4*(1 + |a|)^2 : ℝ) := by positivity
  have hfac : 0 ≤ 2+|a| *(2-t/2) := by
    exact add_nonneg (by norm_num) (mul_nonneg ha (by linarith))
  have h :
      |responseMass a t - midpoint t| = |a| *t*(2 + |a| *(2-t/2))/(4*(1 + |a|)^2) := by
    unfold responseMass midpoint
    rw [sub_sub_cancel_left, abs_neg, abs_div, abs_mul, abs_mul, abs_of_nonneg ht₀,
      abs_of_nonneg hfac, abs_of_pos hden]
  rw [h]
  constructor
  · apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg (1 + |a| * (1-t/2))]
  · apply (div_le_iff₀ hden).2
    rw [mul_assoc |a|]
    apply mul_le_mul_of_nonneg_left _ ha
    nlinarith [mul_nonneg ht₀ (sq_nonneg |a|),
      mul_nonneg (sub_nonneg.mpr ht₂) (show 0 ≤ 2+2 * |a| by positivity),
      mul_nonneg ha (sq_nonneg t)]

private theorem response_mass (a : ℝ) : game.massPath (responseMass a) := by
  refine ⟨by norm_num [responseMass, game], ?_, ?_⟩
  · intro t ht
    have h := abs_le.mp (response_error a t ht).1
    exact ⟨by linarith [h.1, show midpoint t = 1/2 from rfl],
      by linarith [h.2, show midpoint t = 1/2 from rfl]⟩
  · exact (show Continuous (responseMass a) by unfold responseMass; fun_prop).continuousOn

private theorem terminal_difference (x : ℝ) :
    terminal true x - terminal false x = 1-2*x := by
  have h : max (1-2*x) 0 - max (2*x-1) 0 = 1-2*x := by
    by_cases hx : 0 ≤ 1-2*x
    · rw [max_eq_left hx, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  exact h

private theorem explicit_response {x : ℝ → ℝ} (hx : game.massPath x) {a : ℝ}
    (ha : 2*x 2-1 = a) : game.response x (responseMass a) := by
  refine ⟨hx, response_mass _, responseValue a, ?_, ?_⟩
  · change responseValue a 2 = terminal true (x 2) - terminal false (x 2)
    rw [terminal_difference]
    simp [responseValue]
    linarith
  · intro t ht
    change t ∈ Icc (0:ℝ) 2 at ht
    have hden : 0 < 1+|a| *(1-t/2) :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
        (mul_nonneg (abs_nonneg a) (by linarith [ht.2])))
    have hlin : HasDerivAt (fun t : ℝ => 1+|a| *(1-t/2)) (- |a|/2) t := by
      convert (((hasDerivAt_id t).div_const 2).const_sub 1 |>.const_mul |a| |>.const_add 1)
        using 1 <;> first | rfl | ring
    have hy : HasDerivAt (responseValue a) (responseValue a t * |responseValue a t| / 2) t := by
      unfold responseValue
      apply ((hasDerivAt_const t (-a)).div hlin hden.ne').congr_deriv
      rw [abs_div, abs_neg, abs_of_pos hden]
      field_simp
      <;> ring
    refine ⟨?_, ?_⟩
    · change HasDerivWithinAt (responseValue a)
          (0 - 0 + responseValue a t * |responseValue a t| / 2 +
            2 * 0 * responseValue a t) (Icc 0 2) t
      simpa only [sub_self, zero_add, mul_zero, zero_mul, add_zero] using
        hy.hasDerivWithinAt (s := Icc (0:ℝ) 2)
    · have hpoly : HasDerivAt (fun z : ℝ => a*z*(2 + |a| *(2-z/2)))
          (a*(2 + |a| *(2-t))) t := by
        convert (((hasDerivAt_id t).const_mul a).mul
          (((hasDerivAt_id t).div_const 2).const_sub 2 |>.const_mul |a| |>.const_add 2))
          using 1 <;> first | rfl | (dsimp only [id_eq]; ring)
      have hz := (hpoly.div_const (4*(1 + |a|)^2)).const_sub (1/2)
      apply HasDerivAt.hasDerivWithinAt
      apply hz.congr_deriv
      simp only [game, add_zero, responseMass, responseValue, positivePart]
      have hlarge : 0 < (1 + |a| : ℝ) := by positivity
      by_cases hsign : 0 ≤ a
      · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le),
          max_eq_left (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le))]
        simp only [abs_of_nonneg hsign] at hden hlarge ⊢
        have hc : 2 + a*2 - a*t ≠ 0 := by linarith
        field_simp [hden.ne', hlarge.ne', hc]
        ring_nf
        calc
          _ = (-(a * 4) - a ^ 2 * 4 + a ^ 2 * t * 2) * (2 + a * 2 - a * t) * (2 + a * 2 - a * t)⁻¹ := by
            rw [mul_assoc _ (2 + a * 2 - a * t) _, mul_inv_cancel₀ hc, mul_one]
          _ = _ := by ring
      · have hb : 0 ≤ -a / (1 + |a| *(1-t/2)) := div_nonneg (by linarith) hden.le
        rw [max_eq_left hb, max_eq_right (neg_nonpos.mpr hb)]
        simp only [abs_of_neg (lt_of_not_ge hsign)] at hden hlarge ⊢
        have hc : 2 - a*2 + a*t ≠ 0 := by linarith
        have hsq : 1 - a*2 + a^2 ≠ 0 := by
          have hb' : 0 < (1 + -a)^2 := by positivity
          intro hh
          nlinarith
        field_simp [hden.ne', hlarge.ne', hc, hsq]
        ring_nf
        calc
          _ = (-(a * 4) + a ^ 2 * 4 - a ^ 2 * t * 2) * (2 - a * 2 + a * t) * (2 - a * 2 + a * t)⁻¹ := by
            rw [mul_assoc _ (2 - a * 2 + a * t) _, mul_inv_cancel₀ hc, mul_one]
          _ = _ := by ring

private theorem update_ne_zero {a : ℝ} (ha : a ≠ 0) : endUpdate a ≠ 0 := by
  unfold endUpdate
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) (by positivity)) (by positivity)

private theorem update_abs_ge (a : ℝ) (ha : |a| ≤ 1/4) : |a| ≤ |endUpdate a| := by
  have ha₀ := abs_nonneg a
  have hp : 0 < (1 + |a| : ℝ)^2 := by positivity
  unfold endUpdate
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2+|a|), abs_of_pos hp]
  apply (le_div_iff₀ hp).2
  have hmul := mul_nonneg ha₀ (show 0 ≤ 2+|a|-(1 + |a|)^2 by
    nlinarith [mul_nonneg ha₀ (show 0 ≤ 1/4- |a| by linarith)])
  linarith

private theorem midpoint_unstable : ¬ game.stableFixedPoint midpoint := by
  intro h
  obtain ⟨δ, hδ, hstable⟩ := h.2
  let a : ℝ := δ/2
  let b : ℕ → ℝ := fun k => endUpdate^[k+1] a
  let path : ℕ → ℝ → ℝ := fun k => responseMass (endUpdate^[k] a)
  have hb_step (k : ℕ) : b (k+1) = endUpdate (b k) := by
    exact Function.iterate_succ_apply' ..
  have hend (k : ℕ) : 2*path k 2-1 = b k := by
    rw [show path k = responseMass (endUpdate^[k] a) from rfl, response_end]
    exact (Function.iterate_succ_apply' ..).symm
  have hresponse (k : ℕ) : game.response (path k) (path (k+1)) :=
    explicit_response (response_mass _) (hend k)
  have hstart : game.supClose (path 0) midpoint δ := by
    intro t ht
    change |responseMass a t-midpoint t| < δ
    have ha : 0 ≤ a := by dsimp [a]; positivity
    exact (response_error a t ht).2.trans_lt (by rw [abs_of_nonneg ha]; dsimp [a]; linarith)
  have hlimit := hstable path hstart hresponse
  have hterm (ε : ℝ) (he : 0 < ε) : ∀ᶠ k in atTop, |b k| < ε := by
    filter_upwards [hlimit (ε/2) (by positivity)] with k hk
    have hv := hk 2 (by norm_num [Game.interval, game])
    rw [← hend k, show 2*path k 2-1 = 2*(path k 2-midpoint 2) by unfold midpoint; ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hb₀ (k : ℕ) : b k ≠ 0 := by
    induction k with
    | zero => exact update_ne_zero (by dsimp [a]; positivity)
    | succ k ih => exact hb_step k ▸ update_ne_zero ih
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hterm (1/4) (by norm_num))
  have hmono (k : ℕ) (hk : K ≤ k) : |b K| ≤ |b k| := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ih.trans (hb_step k ▸ update_abs_ge (b k) (hK k hk).le)
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hterm |b K| (abs_pos.mpr (hb₀ K)))
  exact (not_lt_of_ge (hmono (max K L) (le_max_left ..))) (hL _ (le_max_right ..))

end CrowdAvoidance

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05788.main := by
  intro h
  exact CrowdAvoidance.midpoint_unstable <|
    (h CrowdAvoidance.game CrowdAvoidance.midpoint).mp CrowdAvoidance.midpoint_fluid
