import OMAStatements.S_mo_369109

namespace OMA.MO369109

open Filter Set
open scoped Topology

/-- The lifted angle and its angular velocity satisfy the original damped, driven equation.
The damping coefficient in this predicate is twice the positive parameter used below. -/
def IsSolution (damping amplitude frequency : ℝ) (angle velocity : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt angle (velocity t) t ∧
    HasDerivAt velocity (amplitude * Real.cos (frequency * t) -
      damping * velocity t - Real.sin (angle t)) t

private theorem second_nonpos_at_max {f slope : ℝ → ℝ} {t a : ℝ}
    (hs : ∀ s, HasDerivAt f (slope s) s) (ha : HasDerivAt slope a t)
    (hmax : IsLocalMax f t) : a ≤ 0 := by
  have hderiv : deriv f = slope := funext fun s => (hs s).deriv
  by_contra! hpos
  have hmin : IsLocalMin f t := by
    apply isLocalMin_of_deriv_deriv_pos _ hmax.deriv_eq_zero (hs t).continuousAt
    rwa [hderiv, ha.deriv]
  have hconst : f =ᶠ[𝓝 t] (fun _ => f t) := by
    filter_upwards [hmax, hmin] with s hs' hs''
    exact le_antisymm hs' hs''
  have hzero := hconst.deriv.deriv_eq
  rw [hderiv, ha.deriv] at hzero
  simp at hzero
  linarith

private theorem no_positive_peak {f slope curvature : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt f (slope t) t)
    (hc : ∀ t, HasDerivAt slope (curvature t) t)
    (hcurv : ∀ t, 0 < f t → 0 < curvature t)
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : f a ≤ 0) (hb : 0 < f b) (hce : f c ≤ 0) : False := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a c).Nonempty from ⟨b, hab.le, hbc.le⟩) hcont.continuousOn
  have hft : 0 < f t := hb.trans_le (hmax (show b ∈ Icc a c from ⟨hab.le, hbc.le⟩))
  have hat : a < t := lt_of_le_of_ne ht.1 (by
    intro heq
    subst a
    exact (not_lt_of_ge ha) hft)
  have htc : t < c := lt_of_le_of_ne ht.2 (by
    intro heq
    subst c
    exact (not_lt_of_ge hce) hft)
  exact (not_lt_of_ge (second_nonpos_at_max hs (hc t)
    (hmax.isLocalMax (Icc_mem_nhds hat htc)))) (hcurv t hft)

private theorem restore_increasing {k x y : ℝ} (hk : 1 < k) (hxy : y < x) :
    k ^ 2 * y - Real.sin y < k ^ 2 * x - Real.sin x := by
  have hs := (le_abs_self (Real.sin x - Real.sin y)).trans (Real.abs_sin_sub_sin_le x y)
  rw [abs_of_pos (sub_pos.mpr hxy)] at hs
  have hk2 : 0 < k ^ 2 - 1 := by nlinarith
  nlinarith [mul_pos hk2 (sub_pos.mpr hxy)]

private noncomputable def phaseIncrement (k period : ℝ) (angle : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (k * t) * (angle (t + period) - angle t)

private noncomputable def phaseSlope (k period : ℝ) (angle velocity : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (k * t) * ((velocity (t + period) - velocity t) +
    k * (angle (t + period) - angle t))

private theorem phase_derivatives {k amplitude frequency period : ℝ}
    {angle velocity : ℝ → ℝ} (hperiod : frequency * period = 2 * Real.pi)
    (hsol : IsSolution (2 * k) amplitude frequency angle velocity) :
    ∃ r : ℝ → ℝ,
      (∀ t, HasDerivAt (phaseIncrement k period angle) (phaseSlope k period angle velocity t) t) ∧
      (∀ t, HasDerivAt (phaseSlope k period angle velocity) (r t) t) ∧
      ∀ t, r t = Real.exp (k * t) *
        (k ^ 2 * (angle (t + period) - angle t) -
          (Real.sin (angle (t + period)) - Real.sin (angle t))) := by
  let δ := fun t => angle (t + period) - angle t
  let ε := fun t => velocity (t + period) - velocity t
  let z := phaseIncrement k period angle
  let d := phaseSlope k period angle velocity
  let r := fun t => Real.exp (k * t) *
    (k ^ 2 * δ t - (Real.sin (angle (t + period)) - Real.sin (angle t)))
  have hδ (t : ℝ) : HasDerivAt δ (ε t) t := by
    have hshift : HasDerivAt (fun s => angle (s + period)) (velocity (t + period)) t := by
      simpa only [id_eq, mul_one, Function.comp_def] using
        (hsol (t + period)).1.comp t ((hasDerivAt_id t).add_const period)
    exact hshift.sub (hsol t).1
  have hε (t : ℝ) : HasDerivAt ε (- (2 * k) * ε t -
      (Real.sin (angle (t + period)) - Real.sin (angle t))) t := by
    have hcos : Real.cos (frequency * (t + period)) = Real.cos (frequency * t) := by
      rw [mul_add, hperiod, Real.cos_add_two_pi]
    have hshift : HasDerivAt (fun s => velocity (s + period))
        (amplitude * Real.cos (frequency * t) - 2 * k * velocity (t + period) -
          Real.sin (angle (t + period))) t := by
      simpa only [id_eq, mul_one, Function.comp_def, hcos] using
        (hsol (t + period)).2.comp t ((hasDerivAt_id t).add_const period)
    convert hshift.sub (hsol t).2 using 1 <;> try rfl
    dsimp [ε]
    ring
  have hexp (t : ℝ) : HasDerivAt (fun s => Real.exp (k * s)) (Real.exp (k * t) * k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).exp
  have hz (t : ℝ) : HasDerivAt z (d t) t := by
    convert (hexp t).mul (hδ t) using 1 <;> try rfl
    dsimp [d, phaseSlope, δ, ε]
    ring
  have hd (t : ℝ) : HasDerivAt d (r t) t := by
    have hinner : HasDerivAt (fun s => ε s + k * δ s)
        (-(2 * k) * ε t - (Real.sin (angle (t + period)) - Real.sin (angle t)) +
          k * ε t) t := (hε t).add ((hδ t).const_mul k)
    convert (hexp t).mul hinner using 1 <;> try rfl
    dsimp [r, δ, ε]
    ring
  exact ⟨r, hz, hd, fun _ => rfl⟩

/-- At damping greater than two, the angle increment between successive force periods has
no positive excursion bounded by two nonpositive increments, or vice versa. -/
theorem no_alternating_phase_increments
    {k amplitude frequency period : ℝ} {angle velocity : ℝ → ℝ}
    (hk : 1 < k) (hperiod : frequency * period = 2 * Real.pi)
    (hsol : IsSolution (2 * k) amplitude frequency angle velocity)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ¬ (angle (a + period) ≤ angle a ∧ angle b < angle (b + period) ∧
        angle (c + period) ≤ angle c) ∧
    ¬ (angle a ≤ angle (a + period) ∧ angle (b + period) < angle b ∧
        angle c ≤ angle (c + period)) := by
  let z := phaseIncrement k period angle
  obtain ⟨r, hz, hd, hr⟩ := phase_derivatives hperiod hsol
  have hsign (t : ℝ) : (0 < z t ↔ angle t < angle (t + period)) := by
    dsimp [z, phaseIncrement]
    rw [mul_pos_iff_of_pos_left (Real.exp_pos _), sub_pos]
  have hsign' (t : ℝ) : (z t < 0 ↔ angle (t + period) < angle t) := by
    dsimp [z, phaseIncrement]
    constructor
    · intro h
      by_contra! h'
      exact (not_lt_of_ge (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr h'))) h
    · intro h
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr h)
  have hpos (t : ℝ) (ht : 0 < z t) : 0 < r t := by
    rw [hr]
    apply mul_pos (Real.exp_pos _)
    linarith [restore_increasing hk ((hsign t).mp ht)]
  have hneg (t : ℝ) (ht : z t < 0) : r t < 0 := by
    rw [hr]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    linarith [restore_increasing hk ((hsign' t).mp ht)]
  constructor
  · rintro ⟨ha, hb, hc⟩
    exact no_positive_peak hz hd hpos hab hbc
      (le_of_not_gt (fun h => ha.not_gt ((hsign a).mp h))) ((hsign b).mpr hb)
      (le_of_not_gt (fun h => hc.not_gt ((hsign c).mp h)))
  · rintro ⟨ha, hb, hc⟩
    refine no_positive_peak (fun t => (hz t).neg) (fun t => (hd t).neg)
      (fun t ht => neg_pos.mpr (hneg t (neg_pos.mp ht))) hab hbc ?_ ?_ ?_
    · exact neg_nonpos.mpr (le_of_not_gt (fun h => ha.not_gt ((hsign' a).mp h)))
    · exact neg_pos.mpr ((hsign' b).mpr hb)
    · exact neg_nonpos.mpr (le_of_not_gt (fun h => hc.not_gt ((hsign' c).mp h)))

private theorem negative_barrier {z slope curvature : ℝ → ℝ}
    (hz : ∀ t, HasDerivAt z (slope t) t)
    (hslope : ∀ t, HasDerivAt slope (curvature t) t)
    (hcurv : ∀ t, z t ≤ 0 → curvature t ≤ 0)
    (hz0 : z 0 < 0) (hs0 : slope 0 < 0) {t : ℝ} (ht : 0 ≤ t) : z t < 0 := by
  by_contra! htz
  have hcont : Continuous z := continuous_iff_continuousAt.mpr fun s => (hz s).continuousAt
  have hscont : Continuous slope :=
    continuous_iff_continuousAt.mpr fun s => (hslope s).continuousAt
  let hits := Icc 0 t ∩ z ⁻¹' ({0} : Set ℝ)
  have hnonempty : hits.Nonempty := by
    obtain ⟨s, hs, hval⟩ := intermediate_value_Icc ht hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (z 0) (z t) from ⟨hz0.le, htz⟩)
    exact ⟨s, hs, hval⟩
  have hcompact : IsCompact hits :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hcont)
  obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn hnonempty continuous_id.continuousOn
  have ha0 : z a = 0 := ha.2
  have haz : 0 ≤ a := ha.1.1
  have hat : a ≤ t := ha.1.2
  have hpre (s : ℝ) (hs0 : 0 ≤ s) (hsa : s < a) : z s < 0 := by
    by_contra! hsz
    obtain ⟨u, hu, hval⟩ := intermediate_value_Icc hs0 hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (z 0) (z s) from ⟨hz0.le, hsz⟩)
    exact (not_lt_of_ge (hmin (show u ∈ hits from
      ⟨⟨hu.1, hu.2.trans (hsa.le.trans hat)⟩, hval⟩))) (hu.2.trans_lt hsa)
  have hslopeAnti : AntitoneOn slope (Icc 0 a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 a) hscont.continuousOn
      (fun s _ => (hslope s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    rw [(hslope s).deriv]
    exact hcurv s (hpre s hs.1.le hs.2).le
  have hzAnti : AntitoneOn z (Icc 0 a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 a) hcont.continuousOn
      (fun s _ => (hz s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    rw [(hz s).deriv]
    exact (hslopeAnti ⟨le_rfl, haz⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le).trans hs0.le
  have hzle := hzAnti ⟨le_rfl, haz⟩ ⟨haz, le_rfl⟩ haz
  linarith

private theorem angle_upper_bound
    {k amplitude frequency : ℝ} {angle velocity : ℝ → ℝ}
    (hk : 1 < k) (hamplitude : |amplitude| < 1)
    (hsol : IsSolution (2 * k) amplitude frequency angle velocity) :
    ∃ upper : ℝ, ∀ t ≥ 0, angle t < upper := by
  have hkpos : 0 < k := zero_lt_one.trans hk
  have hpi : 0 < 2 * Real.pi := by positivity
  let C := max (angle 0) (angle 0 + velocity 0 / k)
  obtain ⟨n, hn⟩ := exists_int_gt ((C - Real.pi / 2) / (2 * Real.pi))
  let b := Real.pi / 2 + n * (2 * Real.pi)
  have hb : C < b := by
    dsimp [b]
    linarith [(div_lt_iff₀ hpi).mp hn]
  have hsin : Real.sin b = 1 := by
    dsimp [b]
    rw [Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  have hb0 : angle 0 < b := (le_max_left _ _).trans_lt hb
  have hbSlope : velocity 0 + k * (angle 0 - b) < 0 := by
    have h : velocity 0 / k < b - angle 0 := by
      linarith [(le_max_right (angle 0) (angle 0 + velocity 0 / k)).trans_lt hb]
    linarith [(div_lt_iff₀ hkpos).mp h]
  let z := fun t => Real.exp (k * t) * (angle t - b)
  let d := fun t => Real.exp (k * t) * (velocity t + k * (angle t - b))
  let r := fun t => Real.exp (k * t) *
    (k ^ 2 * (angle t - b) + amplitude * Real.cos (frequency * t) - Real.sin (angle t))
  have hexp (t : ℝ) : HasDerivAt (fun s => Real.exp (k * s)) (Real.exp (k * t) * k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).exp
  have hz (t : ℝ) : HasDerivAt z (d t) t := by
    convert (hexp t).mul ((hsol t).1.sub_const b) using 1 <;> try rfl
    dsimp [d]
    ring
  have hd (t : ℝ) : HasDerivAt d (r t) t := by
    have hinner : HasDerivAt (fun s => velocity s + k * (angle s - b))
        (amplitude * Real.cos (frequency * t) - 2 * k * velocity t - Real.sin (angle t) +
          k * velocity t) t := (hsol t).2.add (((hsol t).1.sub_const b).const_mul k)
    convert (hexp t).mul hinner using 1 <;> try rfl
    dsimp [r]
    ring
  have hcurv (t : ℝ) (ht : z t ≤ 0) : r t ≤ 0 := by
    have hangle : angle t ≤ b := by
      by_contra! hh
      exact (not_lt_of_ge ht) (mul_pos (Real.exp_pos _) (sub_pos.mpr hh))
    have hrestoring : k ^ 2 * angle t - Real.sin (angle t) ≤ k ^ 2 * b - Real.sin b := by
      rcases hangle.lt_or_eq with h | h
      · exact (restore_increasing hk h).le
      · rw [h]
    have hdrive : amplitude * Real.cos (frequency * t) < 1 := by
      calc
        _ ≤ |amplitude * Real.cos (frequency * t)| := le_abs_self _
        _ ≤ |amplitude| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        _ < 1 := hamplitude
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
    rw [hsin] at hrestoring
    linarith
  refine ⟨b, fun t ht => ?_⟩
  have hz0 : z 0 < 0 := by simpa [z] using sub_neg.mpr hb0
  have hd0 : d 0 < 0 := by simpa [d] using hbSlope
  have hnegative := negative_barrier hz hd hcurv hz0 hd0 ht
  by_contra! hangle
  exact (not_lt_of_ge (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hangle))) hnegative

/-- In the stated damping and forcing range the lifted angle is bounded for every forward
trajectory, so there is no periodic rotation of nonzero winding. -/
theorem angle_bounded_forward {k amplitude frequency : ℝ} {angle velocity : ℝ → ℝ}
    (hk : 1 < k) (hamplitude : |amplitude| < 1)
    (hsol : IsSolution (2 * k) amplitude frequency angle velocity) :
    ∃ lower upper : ℝ, ∀ t ≥ 0, lower < angle t ∧ angle t < upper := by
  have hneg : IsSolution (2 * k) (-amplitude) frequency (-angle) (-velocity) := by
    intro t
    refine ⟨(hsol t).1.neg, ?_⟩
    convert (hsol t).2.neg using 1 <;> try rfl
    simp only [Pi.neg_apply, Real.sin_neg]
    ring
  obtain ⟨upper, hu⟩ := angle_upper_bound hk hamplitude hsol
  obtain ⟨negLower, hl⟩ := angle_upper_bound hk (by simpa using hamplitude) hneg
  refine ⟨-negLower, upper, fun t ht => ⟨?_, hu t ht⟩⟩
  have h := hl t ht
  change -angle t < negLower at h
  linarith

private theorem convergent_sequence_of_eventually_one_direction {sample : ℕ → ℝ}
    {lower upper : ℝ} (hbound : ∀ n, lower < sample n ∧ sample n < upper)
    (hsign : (∃ N : ℕ, ∀ n ≥ N, sample n ≤ sample (n + 1)) ∨
      (∃ N : ℕ, ∀ n ≥ N, sample (n + 1) ≤ sample n)) :
    ∃ x : ℝ, Tendsto sample atTop (𝓝 x) := by
  rcases hsign with ⟨N, hN⟩ | ⟨N, hN⟩
  · have hm : Monotone (fun n : ℕ => sample (n + N)) := by
      apply monotone_nat_of_le_succ
      intro n
      simpa [Nat.add_right_comm n 1 N] using hN (n + N) (by omega)
    have hb : BddAbove (range fun n : ℕ => sample (n + N)) :=
      ⟨upper, fun _ ⟨n, hn⟩ => hn ▸ (hbound (n + N)).2.le⟩
    exact ⟨_, (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup hm hb)⟩
  · have hm : Antitone (fun n : ℕ => sample (n + N)) := by
      apply antitone_nat_of_succ_le
      intro n
      simpa [Nat.add_right_comm n 1 N] using hN (n + N) (by omega)
    have hb : BddBelow (range fun n : ℕ => sample (n + N)) :=
      ⟨lower, fun _ ⟨n, hn⟩ => hn ▸ (hbound (n + N)).1.le⟩
    exact ⟨_, (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf hm hb)⟩

/-- The angle along forward stroboscopic samples approaches a limit, at any initial phase. -/
theorem angle_samples_converge {k amplitude frequency period phase : ℝ}
    {angle velocity : ℝ → ℝ}
    (hk : 1 < k) (hamplitude : |amplitude| < 1) (hperiod : 0 < period)
    (hforcing : frequency * period = 2 * Real.pi) (hphase : 0 ≤ phase)
    (hsol : IsSolution (2 * k) amplitude frequency angle velocity) :
    ∃ x : ℝ, Tendsto (fun n : ℕ => angle (phase + n * period)) atTop (𝓝 x) := by
  obtain ⟨lower, upper, hbound⟩ := angle_bounded_forward hk hamplitude hsol
  let time := fun n : ℕ => phase + n * period
  let sample := fun n => angle (time n)
  have htime : StrictMono time := by
    intro a b hab
    have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    dsimp [time]
    linarith [mul_lt_mul_of_pos_right hab' hperiod]
  have hsucc (n : ℕ) : time (n + 1) = time n + period := by
    simp [time, Nat.cast_add, add_mul, add_assoc]
  have hsample (n : ℕ) : lower < sample n ∧ sample n < upper :=
    hbound (time n) (add_nonneg hphase (mul_nonneg (Nat.cast_nonneg n) hperiod.le))
  have hsign : (∃ N : ℕ, ∀ n ≥ N, sample n ≤ sample (n + 1)) ∨
      (∃ N : ℕ, ∀ n ≥ N, sample (n + 1) ≤ sample n) := by
    by_contra! hnone
    obtain ⟨a, _, ha⟩ := hnone.2 0
    obtain ⟨b, hab, hb⟩ := hnone.1 (a + 1)
    obtain ⟨c, hbc, hc⟩ := hnone.2 (b + 1)
    have hno := (no_alternating_phase_increments hk hforcing hsol (htime hab)
      (htime hbc)).2
    apply hno
    simpa only [sample, hsucc] using And.intro ha.le (And.intro hb hc.le)
  exact convergent_sequence_of_eventually_one_direction hsample hsign

/-- No trajectory can rotate periodically or have a genuine subharmonic of the drive.
A lift of a periodic trajectory on the physical cylinder returns after an integral
multiple of the driving period with a fixed angular displacement. This theorem
even allows an arbitrary real displacement and shows it must vanish. -/
theorem no_subharmonic_or_rotation {k amplitude frequency period drift : ℝ}
    {angle velocity : ℝ → ℝ} (m : ℕ) (hm : 0 < m)
    (hk : 1 < k) (hamplitude : |amplitude| < 1) (hperiod : 0 < period)
    (hforcing : frequency * period = 2 * Real.pi)
    (hsol : IsSolution (2 * k) amplitude frequency angle velocity)
    (hreturn : ∀ t, angle (t + (m : ℝ) * period) = angle t + drift) :
    drift = 0 ∧ Function.Periodic angle period ∧ Function.Periodic velocity period := by
  let p := (m : ℝ) * period
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 < p := mul_pos hmp hperiod
  have hiterate (t : ℝ) (n : ℕ) : angle (t + n * p) = angle t + n * drift := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        angle (t + (n + 1 : ℕ) * p) = angle ((t + n * p) + p) := by
          congr 1
          push_cast
          ring
        _ = angle (t + n * p) + drift := hreturn _
        _ = angle t + (n + 1 : ℕ) * drift := by rw [ih]; push_cast; ring
  obtain ⟨lower, upper, hbound⟩ := angle_bounded_forward hk hamplitude hsol
  have hbound' (n : ℕ) : lower < angle 0 + n * drift ∧ angle 0 + n * drift < upper := by
    have hn : 0 ≤ (0 : ℝ) + n * p := by positivity
    simpa only [hiterate] using hbound (0 + n * p) hn
  have hzero : drift = 0 := by
    rcases lt_trichotomy drift 0 with hneg | heq | hpos
    · obtain ⟨n, hn⟩ := exists_nat_gt ((angle 0 - lower) / (-drift))
      linarith [(div_lt_iff₀ (neg_pos.mpr hneg)).mp hn, (hbound' n).1]
    · exact heq
    · obtain ⟨n, hn⟩ := exists_nat_gt ((upper - angle 0) / drift)
      linarith [(div_lt_iff₀ hpos).mp hn, (hbound' n).2]
  have hshift (t : ℝ) (n : ℕ) : angle (t + n * p) = angle t := by
    simp [hiterate, hzero]
  have hindex : Tendsto (fun n : ℕ => n * m) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop a] with n hn
    exact hn.trans (by simpa using Nat.mul_le_mul_left n hm)
  have hforward (t : ℝ) (ht : 0 ≤ t) : angle (t + period) = angle t := by
    obtain ⟨limit, hlim⟩ := angle_samples_converge hk hamplitude hperiod hforcing ht hsol
    have hlim₀ : Tendsto (fun _ : ℕ => angle t) atTop (𝓝 limit) := by
      convert hlim.comp hindex using 1
      funext n
      simp only [Function.comp_apply, Nat.cast_mul]
      rw [mul_assoc]
      exact (hshift t n).symm
    have hlim₁ : Tendsto (fun _ : ℕ => angle (t + period)) atTop (𝓝 limit) := by
      convert hlim.comp ((tendsto_add_atTop_nat 1).comp hindex) using 1
      funext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      rw [show t + (↑n * ↑m + 1) * period = t + period + n * p by dsimp [p]; ring]
      exact (hshift (t + period) n).symm
    exact (tendsto_nhds_unique hlim₁ tendsto_const_nhds).symm.trans
      (tendsto_nhds_unique hlim₀ tendsto_const_nhds)
  have ha : Function.Periodic angle period := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (-t / p)
    have ht : 0 ≤ t + n * p := by linarith [(div_lt_iff₀ hp).mp hn]
    calc
      angle (t + period) = angle ((t + period) + n * p) := (hshift _ n).symm
      _ = angle ((t + n * p) + period) := by congr 1; ring
      _ = angle (t + n * p) := hforward _ ht
      _ = angle t := hshift _ n
  refine ⟨hzero, ha, fun t => ?_⟩
  have hder : HasDerivAt (fun s => angle (s + period)) (velocity (t + period)) t := by
    simpa only [id_eq, mul_one, Function.comp_def] using
      (hsol (t + period)).1.comp t ((hasDerivAt_id t).add_const period)
  have heq : (fun s => angle (s + period)) = angle := funext ha
  rw [heq] at hder
  exact hder.unique (hsol t).1

private theorem linear_damping_upper {k bound : ℝ} {v forcing : ℝ → ℝ}
    (hk : 0 < k) (hbound : ∀ t, forcing t ≤ bound)
    (hv : ∀ t, HasDerivAt v (forcing t - k * v t) t) :
    ∃ C : ℝ, ∀ t ≥ 0, v t ≤ C := by
  let C := max (v 0) (bound / k)
  let z := fun t : ℝ => Real.exp (k * t) * (v t - C)
  have hC : bound ≤ k * C := by
    have h := (div_le_iff₀ hk).mp (le_max_right (v 0) (bound / k))
    simpa [C, mul_comm] using h
  have hz (t : ℝ) : HasDerivAt z ((Real.exp (k * t)) * (forcing t - k * C)) t := by
    have he : HasDerivAt (fun s => Real.exp (k * s)) (Real.exp (k * t) * k) t := by
      simpa using ((hasDerivAt_id t).const_mul k).exp
    convert he.mul ((hv t).sub_const C) using 1 <;> try rfl
    ring
  have hanti : Antitone z := by
    apply antitone_of_deriv_nonpos (fun t => (hz t).differentiableAt)
    intro t
    rw [(hz t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      (sub_nonpos.mpr ((hbound t).trans hC))
  refine ⟨C, fun t ht => ?_⟩
  have h0 : z 0 ≤ 0 := by simp [z, C]
  have h := (hanti ht).trans h0
  by_contra! htt
  exact (not_lt_of_ge h) (mul_pos (Real.exp_pos _) (sub_pos.mpr htt))

private theorem velocity_bounds_forward {k amplitude frequency : ℝ}
    {angle velocity : ℝ → ℝ} (hk : 1 < k)
    (hsol : IsSolution (2 * k) amplitude frequency angle velocity) :
    ∃ lower upper : ℝ, ∀ t ≥ 0, lower ≤ velocity t ∧ velocity t ≤ upper := by
  let f := fun t => amplitude * Real.cos (frequency * t) - Real.sin (angle t)
  have habs (t : ℝ) : |f t| ≤ |amplitude| + 1 := by
    calc
      _ ≤ |amplitude * Real.cos (frequency * t)| + |Real.sin (angle t)| := abs_sub _ _
      _ ≤ |amplitude| + 1 := by
        rw [abs_mul]
        gcongr
        · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        · exact Real.abs_sin_le_one _
  have hc : 0 < 2 * k := by linarith
  have hv (t : ℝ) : HasDerivAt velocity (f t - 2 * k * velocity t) t := by
    convert (hsol t).2 using 1
    dsimp [f]
    ring
  have hnv (t : ℝ) : HasDerivAt (-velocity) (-f t - 2 * k * (-velocity) t) t := by
    have heq : -f t - 2 * k * (-velocity) t = -(f t - 2 * k * velocity t) := by
      change -f t - 2 * k * (-velocity t) = _
      ring
    rw [heq]
    exact (hv t).neg
  obtain ⟨upper, hu⟩ := linear_damping_upper hc (fun t => (le_abs_self _).trans (habs t)) hv
  obtain ⟨negativeLower, hl⟩ :=
    linear_damping_upper hc (fun t => (neg_le_abs _).trans (habs t)) hnv
  refine ⟨-negativeLower, upper, fun t ht => ⟨?_, hu t ht⟩⟩
  have h := hl t ht
  change -velocity t ≤ negativeLower at h
  linarith

private theorem eventual_sign_of_no_alternation {f : ℝ → ℝ}
    (h : ∀ {a b c : ℝ}, a < b → b < c →
      ¬ (0 < f a ∧ f b < 0 ∧ 0 < f c)) :
    (∃ a : ℝ, ∀ t ≥ a, 0 ≤ f t) ∨ (∃ a : ℝ, ∀ t ≥ a, f t ≤ 0) := by
  by_contra! hnone
  obtain ⟨a, _, ha⟩ := hnone.2 0
  obtain ⟨b, hab, hb⟩ := hnone.1 (a + 1)
  obtain ⟨c, hbc, hc⟩ := hnone.2 (b + 1)
  exact h (by linarith) (by linarith) ⟨ha, hb, hc⟩

private theorem phase_transformed_velocity_eventual_sign
    {k amplitude frequency period : ℝ} {angle velocity : ℝ → ℝ}
    (hk : 1 < k) (hforcing : frequency * period = 2 * Real.pi)
    (hsol : IsSolution (2 * k) amplitude frequency angle velocity) :
    let f := fun t => velocity t + k * angle t
    (∃ a : ℝ, ∀ t ≥ a, f t ≤ f (t + period)) ∨
      (∃ a : ℝ, ∀ t ≥ a, f (t + period) ≤ f t) := by
  dsimp only
  let z := fun t => angle (t + period) - angle t
  let d := phaseSlope k period angle velocity
  obtain ⟨r, _hz, hd, hr⟩ := phase_derivatives hforcing hsol
  have hphase := eventual_sign_of_no_alternation (f := z) (fun hab hbc hsign => by
    have hno := (no_alternating_phase_increments hk hforcing hsol hab hbc).2
    exact hno ⟨(sub_pos.mp hsign.1).le, sub_neg.mp hsign.2.1, (sub_pos.mp hsign.2.2).le⟩)
  have hsign (t : ℝ) :
      (0 ≤ d t ↔ velocity t + k * angle t ≤ velocity (t + period) + k * angle (t + period)) ∧
      (d t ≤ 0 ↔ velocity (t + period) + k * angle (t + period) ≤ velocity t + k * angle t) := by
    dsimp [d, phaseSlope]
    rw [mul_nonneg_iff_of_pos_left (Real.exp_pos _)]
    constructor
    · constructor <;> intro h <;> linarith
    · constructor
      · intro h
        have h' := fun hp => (not_lt_of_ge h) (mul_pos (Real.exp_pos _) hp)
        linarith [le_of_not_gt h']
      · intro h
        apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        linarith
  rcases hphase with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hm : MonotoneOn d (Ici a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici a)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      intro t ht
      have ht' : a ≤ t := interior_subset ht
      rw [(hd t).deriv, hr]
      have hx : angle t ≤ angle (t + period) := sub_nonneg.mp (ha t ht')
      apply mul_nonneg (Real.exp_nonneg _)
      rcases hx.lt_or_eq with h | h
      · linarith [restore_increasing hk h]
      · rw [h]; simp
    by_cases h : ∃ t ≥ a, 0 ≤ d t
    · obtain ⟨b, hab, hb⟩ := h
      exact Or.inl ⟨b, fun t hbt => (hsign t).1.mp
        (hb.trans (hm hab (hab.trans hbt) hbt))⟩
    · push Not at h
      exact Or.inr ⟨a, fun t ht => (hsign t).2.mp (h t ht).le⟩
  · have hm : AntitoneOn d (Ici a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici a)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      intro t ht
      have ht' : a ≤ t := interior_subset ht
      rw [(hd t).deriv, hr]
      have hx : angle (t + period) ≤ angle t := sub_nonpos.mp (ha t ht')
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      rcases hx.lt_or_eq with h | h
      · linarith [restore_increasing hk h]
      · rw [h]; simp
    by_cases h : ∃ t ≥ a, d t ≤ 0
    · obtain ⟨b, hab, hb⟩ := h
      exact Or.inr ⟨b, fun t hbt => (hsign t).2.mp
        ((hm hab (hab.trans hbt) hbt).trans hb)⟩
    · push Not at h
      exact Or.inl ⟨a, fun t ht => (hsign t).1.mp (h t ht).le⟩

/-- At each fixed forcing phase the full state approaches a limit. -/
theorem state_samples_converge {k amplitude frequency period phase : ℝ}
    {angle velocity : ℝ → ℝ}
    (hk : 1 < k) (hamplitude : |amplitude| < 1) (hperiod : 0 < period)
    (hforcing : frequency * period = 2 * Real.pi) (hphase : 0 ≤ phase)
    (hsol : IsSolution (2 * k) amplitude frequency angle velocity) :
    ∃ x v : ℝ, Tendsto (fun n : ℕ => (angle (phase + n * period),
      velocity (phase + n * period))) atTop (𝓝 (x, v)) := by
  let time := fun n : ℕ => phase + n * period
  let y := fun n => velocity (time n) + k * angle (time n)
  obtain ⟨lower, upper, hbound⟩ := angle_bounded_forward hk hamplitude hsol
  obtain ⟨u, U, hv⟩ := velocity_bounds_forward hk hsol
  have hk' : 0 < k := by linarith
  have hybound (n : ℕ) : u + k * lower < y n ∧ y n < U + k * upper := by
    have ht : 0 ≤ time n := add_nonneg hphase (by positivity)
    exact ⟨add_lt_add_of_le_of_lt (hv _ ht).1
      (mul_lt_mul_of_pos_left (hbound _ ht).1 hk'),
      add_lt_add_of_le_of_lt (hv _ ht).2 (mul_lt_mul_of_pos_left (hbound _ ht).2 hk')⟩
  have hsucc (n : ℕ) : time (n + 1) = time n + period := by
    simp [time, Nat.cast_add, add_mul, add_assoc]
  have hN (a : ℝ) : ∃ N : ℕ, ∀ n ≥ N, a ≤ time n := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((a - phase) / period)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [time]
    linarith [(div_lt_iff₀ hperiod).mp hN, mul_le_mul_of_nonneg_right hn' hperiod.le]
  have hysign : (∃ N : ℕ, ∀ n ≥ N, y n ≤ y (n + 1)) ∨
      (∃ N : ℕ, ∀ n ≥ N, y (n + 1) ≤ y n) := by
    rcases phase_transformed_velocity_eventual_sign hk hforcing hsol with ⟨a, ha⟩ | ⟨a, ha⟩
    · obtain ⟨N, hN'⟩ := hN a
      exact Or.inl ⟨N, fun n hn => by simpa only [y, hsucc] using ha _ (hN' _ hn)⟩
    · obtain ⟨N, hN'⟩ := hN a
      exact Or.inr ⟨N, fun n hn => by simpa only [y, hsucc] using ha _ (hN' _ hn)⟩
  obtain ⟨Y, hY⟩ := convergent_sequence_of_eventually_one_direction hybound hysign
  obtain ⟨x, hx⟩ := angle_samples_converge hk hamplitude hperiod hforcing hphase hsol
  have hvel := hY.sub (tendsto_const_nhds.mul hx (a := k))
  have hvel' : Tendsto (fun n => velocity (time n)) atTop (𝓝 (Y - k * x)) := by
    convert hvel using 1
    funext n
    simp only [y, time, add_sub_cancel_right]
  exact ⟨x, Y - k * x, hx.prodMk_nhds hvel'⟩

private noncomputable def pendulumField (k amplitude frequency t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, amplitude * Real.cos (frequency * t) - 2 * k * p.2 - Real.sin p.1)

private theorem field_lipschitz (k amplitude frequency : ℝ) :
    ∃ K : NNReal, ∀ t, LipschitzWith K (pendulumField k amplitude frequency t) := by
  let K : NNReal := ⟨|2 * k| + 1, by positivity⟩
  refine ⟨K, fun t => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Prod.dist_eq, max_le_iff]
  have hx : |x.1 - y.1| ≤ dist x y := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_left _ _
  have hy : |x.2 - y.2| ≤ dist x y := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_right _ _
  have hK : (1 : ℝ) ≤ K := by
    change 1 ≤ |2 * k| + 1
    linarith [abs_nonneg (2 * k)]
  constructor
  · change dist x.2 y.2 ≤ (K : ℝ) * dist x y
    rw [Real.dist_eq]
    exact hy.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (dist_nonneg (x := x) (y := y))])
  · rw [Real.dist_eq]
    change |(amplitude * Real.cos (frequency * t) - 2 * k * x.2 - Real.sin x.1) -
      (amplitude * Real.cos (frequency * t) - 2 * k * y.2 - Real.sin y.1)| ≤
      (|2 * k| + 1) * dist x y
    rw [show (amplitude * Real.cos (frequency * t) - 2 * k * x.2 - Real.sin x.1) -
      (amplitude * Real.cos (frequency * t) - 2 * k * y.2 - Real.sin y.1) =
      -(2 * k * (x.2 - y.2) + (Real.sin x.1 - Real.sin y.1)) by ring]
    rw [abs_neg]
    calc
      _ ≤ |2 * k * (x.2 - y.2)| + |Real.sin x.1 - Real.sin y.1| := abs_add_le _ _
      _ ≤ |2 * k| * dist x y + dist x y := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
          ((Real.abs_sin_sub_sin_le _ _).trans hx)
      _ = _ := by ring

/-- Every lifted solution approaches a solution with the driving period. Convergence of
the translated states is uniform during each forcing cycle. -/
theorem converges_to_periodic_solution {k amplitude frequency period : ℝ}
    {angle velocity : ℝ → ℝ} (hk : 1 < k) (hamplitude : |amplitude| < 1)
    (hperiod : 0 < period) (hforcing : frequency * period = 2 * Real.pi)
    (hsol : IsSolution (2 * k) amplitude frequency angle velocity) :
    ∃ x v : ℝ → ℝ, IsSolution (2 * k) amplitude frequency x v ∧
      Function.Periodic x period ∧ Function.Periodic v period ∧
      TendstoUniformlyOn (fun (n : ℕ) t =>
        (angle (t + n * period), velocity (t + n * period)))
        (fun t => (x t, v t)) atTop (Icc 0 period) := by
  let state := fun (n : ℕ) t => (angle (t + n * period), velocity (t + n * period))
  let field := pendulumField k amplitude frequency
  have hlim_exists (t : ℝ) : ∃ p : ℝ × ℝ, Tendsto (fun n => state n t) atTop (𝓝 p) := by
    obtain ⟨j, hj⟩ := exists_nat_gt (-t / period)
    have hpositive : 0 ≤ t + j * period := by linarith [(div_lt_iff₀ hperiod).mp hj]
    obtain ⟨x, v, h⟩ := state_samples_converge hk hamplitude hperiod hforcing hpositive hsol
    refine ⟨(x, v), (tendsto_add_atTop_iff_nat j).mp ?_⟩
    convert h using 1
    funext n
    have harg : t + (n + j : ℕ) * period = t + j * period + n * period := by
      push_cast
      ring
    simp only [state, harg]
  choose limit hlim using hlim_exists
  have hder (n : ℕ) (t : ℝ) : HasDerivAt (state n) (field t (state n t)) t := by
    have h := hsol (t + n * period)
    have hcos : Real.cos (frequency * (t + n * period)) = Real.cos (frequency * t) := by
      rw [mul_add, mul_left_comm frequency (n : ℝ), hforcing, Real.cos_add_nat_mul_two_pi]
    simpa only [state, field, pendulumField, mul_one, id_eq, Function.comp_def, hcos] using
      (h.1.comp t ((hasDerivAt_id t).add_const ((n : ℝ) * period))).prodMk
        (h.2.comp t ((hasDerivAt_id t).add_const ((n : ℝ) * period)))
  obtain ⟨K, hK⟩ := field_lipschitz k amplitude frequency
  have hK' : ∀ t, LipschitzWith K (field t) := hK
  have hclose (a b : ℝ) (n m : ℕ) :
      ∀ t ∈ Icc a b, dist (state n t) (state m t) ≤
        dist (state n a) (state m a) * Real.exp ((K : ℝ) * (t - a)) :=
    dist_le_of_trajectories_ODE hK'
      (fun t _ => (hder n t).continuousAt.continuousWithinAt)
      (fun t _ => (hder n t).hasDerivWithinAt)
      (fun t _ => (hder m t).continuousAt.continuousWithinAt)
      (fun t _ => (hder m t).hasDerivWithinAt) le_rfl
  have hcloseLimit (a b : ℝ) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      dist (state n t) (limit t) ≤
        dist (state n a) (limit a) * Real.exp ((K : ℝ) * (t - a)) := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hlim t))
      ((tendsto_const_nhds.dist (hlim a)).mul_const _)
    exact Eventually.of_forall fun m => hclose a b n m t ht
  have huniform (a b : ℝ) : TendstoUniformlyOn state limit atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    let B := Real.exp ((K : ℝ) * (b - a))
    have hB : 0 < B := Real.exp_pos _
    have hsmall := Metric.tendsto_nhds.mp (hlim a) (e / B) (div_pos he hB)
    filter_upwards [hsmall] with n hn t ht
    rw [dist_comm]
    have hfactor : Real.exp ((K : ℝ) * (t - a)) ≤ B :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) K.coe_nonneg)
    calc
      _ ≤ dist (state n a) (limit a) * Real.exp ((K : ℝ) * (t - a)) :=
        hcloseLimit a b n t ht
      _ ≤ dist (state n a) (limit a) * B :=
        mul_le_mul_of_nonneg_left hfactor dist_nonneg
      _ < e := (lt_div_iff₀ hB).mp hn
  have hlocal : TendstoLocallyUniformlyOn state limit atTop univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro e he t _
    refine ⟨Icc (t - 1) (t + 1), ?_, ?_⟩
    · rw [nhdsWithin_univ]
      exact Icc_mem_nhds (by linarith) (by linarith)
    · exact (Metric.tendstoUniformlyOn_iff.mp (huniform _ _) e he)
  have hlocal' : TendstoLocallyUniformlyOn
      (fun n t => field t (state n t)) (fun t => field t (limit t)) atTop univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hlocal ⊢
    intro e he t ht
    obtain ⟨s, hs, h⟩ := hlocal (e / (1 + (K : ℝ))) (div_pos he (by positivity)) t ht
    refine ⟨s, hs, h.mono fun n hn u hu => ?_⟩
    have hdist := hn u hu
    calc
      _ ≤ (K : ℝ) * dist (limit u) (state n u) := (hK' u).dist_le_mul _ _
      _ ≤ (1 + (K : ℝ)) * dist (limit u) (state n u) :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < e := by
        have h := (lt_div_iff₀ (by positivity : 0 < 1 + (K : ℝ))).mp hdist
        simpa [mul_comm] using h
  have hderLimit (t : ℝ) : HasDerivAt limit (field t (limit t)) t :=
    hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hlocal'
      (Eventually.of_forall fun n t _ => hder n t) (fun t _ => hlim t) (mem_univ _)
  have hper : Function.Periodic limit period := by
    intro t
    have H := (tendsto_add_atTop_iff_nat 1).mpr (hlim t)
    have H' : Tendsto (fun n => state n (t + period)) atTop (𝓝 (limit t)) := by
      convert H using 1
      funext n
      have harg : t + period + n * period = t + (n + 1 : ℕ) * period := by
        push_cast
        ring
      simp only [state, harg]
    exact tendsto_nhds_unique (hlim (t + period)) H'
  refine ⟨fun t => (limit t).1, fun t => (limit t).2, ?_,
    fun t => congrArg Prod.fst (hper t), fun t => congrArg Prod.snd (hper t), ?_⟩
  · intro t
    constructor
    · change HasDerivAt (Prod.fst ∘ limit) ((field t (limit t)).1) t
      exact (hasFDerivAt_fst (𝕜 := ℝ) (p := limit t)).comp_hasDerivAt t (hderLimit t)
    · change HasDerivAt (Prod.snd ∘ limit) ((field t (limit t)).2) t
      exact (hasFDerivAt_snd (𝕜 := ℝ) (p := limit t)).comp_hasDerivAt t (hderLimit t)
  · simpa only [state, Prod.eta] using huniform 0 period

end OMA.MO369109

open OMA.S_mo_369109 in
theorem OMA.solution : type_of% @OMA.S_mo_369109.main := by
  intro q amplitude frequency hq hq' hA hFrequency angle velocity hsol
  dsimp only
  let k : ℝ := 1 / (2 * q)
  let period : ℝ := 2 * Real.pi / frequency
  have hpos : 0 < 2 * q := by positivity
  have hk : 1 < k := by
    dsimp [k]
    apply (lt_div_iff₀ hpos).mpr
    linarith
  have hdamping : 2 * k = 1 / q := by
    dsimp [k]
    field_simp
  have hperiod : 0 < period := by
    dsimp [period]
    positivity
  have hforcing : frequency * period = 2 * Real.pi := by
    dsimp [period]
    field_simp
  have hsol' : OMA.MO369109.IsSolution (2 * k) amplitude frequency angle velocity := by
    rw [hdamping]
    exact hsol
  constructor
  · obtain ⟨x, v, hv, hxP, hvP, hlim⟩ :=
      OMA.MO369109.converges_to_periodic_solution hk hA hperiod hforcing hsol'
    rw [hdamping] at hv
    exact ⟨x, v, hv, hxP, hvP, hlim⟩
  · intro m winding hm hreturn
    obtain ⟨hz, hx, hv⟩ :=
      OMA.MO369109.no_subharmonic_or_rotation m hm hk hA hperiod hforcing hsol' hreturn
    have hw : (winding : ℝ) = 0 :=
      (mul_eq_zero.mp hz).resolve_right (by positivity)
    exact ⟨by exact_mod_cast hw, hx, hv⟩
