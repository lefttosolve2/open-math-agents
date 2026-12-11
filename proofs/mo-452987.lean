import OMAStatements.S_mo_452987

/- Crux. For every B, r : ℝ with 0 ≤ B, 0 ≤ r and r < 1, let
   u(n) = 2 * (exponent n : ℝ) * Real.exp (2 * ((n + 1 : ℕ) : ℝ) * B)
     * r ^ (exponent n - 1) for every n : ℕ.
   Then Summable u, and for every v, q : ℂ with ‖v‖ ≤ B and ‖q‖ ≤ r,
   and every n : ℕ, each of ‖thetaTerm v q n‖, ‖vTerm v q n‖ and
   ‖qTerm v q n‖ is at most u(n).
-/

namespace OMA.S_mo_452987

private noncomputable def majorant (B r : ℝ) (n : ℕ) : ℝ :=
  2 * (exponent n : ℝ) * Real.exp (2 * ((n + 1 : ℕ) : ℝ) * B) * r ^ (exponent n - 1)

private theorem exponent_expand (n : ℕ) : exponent n = n * n + 2 * n + 1 := by
  unfold exponent
  ring

private theorem summable_majorant (B r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (majorant B r) := by
  let a := Real.exp (2 * B)
  have hgeom : Summable (fun n : ℕ => (n : ℝ)^2 * (1 / 2 : ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hpoly : Summable (fun n : ℕ => ((n : ℝ) + 1)^2 * (1 / 2 : ℝ)^n) := by
    have hs := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^2 * (1 / 2 : ℝ)^n) 1).2 hgeom
    refine (hs.mul_left 2).congr (fun n => ?_)
    push_cast
    rw [pow_add, pow_one]
    ring
  have hlim : Filter.Tendsto (fun n : ℕ => a * r^n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁).const_mul a
  refine (hpoly.mul_left (2 * a)).of_norm_bounded_eventually_nat ?_
  filter_upwards [hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  have hexp : Real.exp (2 * ((n + 1 : ℕ) : ℝ) * B) = a * a^n := by
    have h : 2 * ((n + 1 : ℕ) : ℝ) * B = 2 * B + (n : ℝ) * (2 * B) := by
      push_cast
      ring
    rw [h, Real.exp_add, Real.exp_nat_mul]
  have hpow : r ^ (exponent n - 1) ≤ (r ^ n) ^ n := by
    rw [← pow_mul]
    apply pow_le_pow_of_le_one hr hr₁.le
    rw [exponent_expand]
    omega
  rw [Real.norm_of_nonneg (by unfold majorant; positivity), majorant, hexp]
  calc
    _ ≤ 2 * (exponent n : ℝ) * (a * a^n) * (r^n)^n :=
      mul_le_mul_of_nonneg_left hpow (by dsimp [a]; positivity)
    _ = 2 * a * (((n : ℝ) + 1)^2 * (a * r^n)^n) := by
      rw [mul_pow]
      simp only [exponent, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [a]; positivity) hn n)
        (by positivity))
      (by dsimp [a]; positivity)

private theorem norm_trig_le (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp ‖z‖ ∧ ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have hb (w : ℂ) : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (Complex.re_le_norm w)
  have hp : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa only [norm_mul, Complex.norm_I, mul_one] using hb (z * Complex.I)
  have hm : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa only [norm_mul, norm_neg, Complex.norm_I, mul_one] using hb (-z * Complex.I)
  constructor
  · rw [Complex.cos, norm_div, Complex.norm_two]
    have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
    linarith
  · rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
    have h := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
    linarith

private theorem series_majorant (B r : ℝ) (_hB : 0 ≤ B) (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (majorant B r) ∧
      ∀ (v q : ℂ), ‖v‖ ≤ B → ‖q‖ ≤ r → ∀ n : ℕ,
        ‖thetaTerm v q n‖ ≤ majorant B r n ∧
        ‖vTerm v q n‖ ≤ majorant B r n ∧
        ‖qTerm v q n‖ ≤ majorant B r n := by
  refine ⟨summable_majorant B r hr hr₁, ?_⟩
  intro v q hv hq n
  let E := Real.exp (2 * ((n + 1 : ℕ) : ℝ) * B)
  let P := r ^ (exponent n - 1)
  have hangle : ‖angle v n‖ ≤ 2 * ((n + 1 : ℕ) : ℝ) * B := by
    simp only [angle, norm_mul, Complex.norm_two, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  obtain ⟨hcos, hsin⟩ := norm_trig_le (angle v n)
  have hc : ‖Complex.cos (angle v n)‖ ≤ E := hcos.trans (Real.exp_le_exp.mpr hangle)
  have hs : ‖Complex.sin (angle v n)‖ ≤ E := hsin.trans (Real.exp_le_exp.mpr hangle)
  have hpow' : ‖q‖ ^ (exponent n - 1) ≤ P :=
    pow_le_pow_left₀ (norm_nonneg q) hq _
  have hpow : ‖q‖ ^ exponent n ≤ P :=
    (pow_le_pow_left₀ (norm_nonneg q) hq _).trans
      (pow_le_pow_of_le_one hr hr₁.le (Nat.sub_le _ _))
  have hne : n + 1 ≤ exponent n := by rw [exponent_expand]; omega
  have hne' : ((n + 1 : ℕ) : ℝ) ≤ (exponent n : ℝ) := by exact_mod_cast hne
  have hpos : (1 : ℝ) ≤ (exponent n : ℝ) := by
    exact_mod_cast (show 1 ≤ exponent n by omega)
  have hcoefT : (1 : ℝ) ≤ 2 * (exponent n : ℝ) := by linarith
  have hcoefV : 2 * ((n + 1 : ℕ) : ℝ) ≤ 2 * (exponent n : ℝ) := by linarith
  have hcoefQ : (exponent n : ℝ) ≤ 2 * (exponent n : ℝ) := by linarith
  have prod_bound {a b c : ℝ} (ha : a ≤ 2 * (exponent n : ℝ))
      (hb : b ≤ P) (hd : c ≤ E) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c) :
      a * b * c ≤ majorant B r n := by
    calc
      _ ≤ (2 * (exponent n : ℝ) * P) * E :=
        mul_le_mul (mul_le_mul ha hb hb₀ (by positivity)) hd hc₀ (by dsimp [P]; positivity)
      _ = _ := by
        change _ = 2 * (exponent n : ℝ) * E * P
        ring
  constructor
  · simpa only [thetaTerm, norm_mul, norm_pow, one_mul] using
      prod_bound hcoefT hpow hc (pow_nonneg (norm_nonneg q) _) (norm_nonneg _)
  constructor
  · simpa only [vTerm, norm_mul, norm_neg, norm_pow, Complex.norm_two, Complex.norm_natCast] using
      prod_bound hcoefV hpow hs (pow_nonneg (norm_nonneg q) _) (norm_nonneg _)
  · simpa only [qTerm, norm_mul, norm_pow, Complex.norm_natCast] using
      prod_bound hcoefQ hpow' hc (pow_nonneg (norm_nonneg q) _) (norm_nonneg _)

private theorem hasDerivAt_thetaTerm_v (v q : ℂ) (n : ℕ) :
    HasDerivAt (fun w => thetaTerm w q n) (vTerm v q n) v := by
  have ha : HasDerivAt (fun w => angle w n) (2 * ((n + 1 : ℕ) : ℂ)) v := by
    simpa only [angle, id_eq, mul_one] using
      (hasDerivAt_id v).const_mul (2 * ((n + 1 : ℕ) : ℂ))
  have h : HasDerivAt (fun w => thetaTerm w q n)
      (q ^ exponent n * (-Complex.sin (angle v n) * (2 * ((n + 1 : ℕ) : ℂ)))) v :=
    ha.ccos.const_mul (q ^ exponent n)
  have heq : q ^ exponent n * (-Complex.sin (angle v n) * (2 * ((n + 1 : ℕ) : ℂ))) =
      vTerm v q n := by
    unfold vTerm
    ring
  exact heq ▸ h

private theorem hasDerivAt_thetaTerm_q (v q : ℂ) (n : ℕ) :
    HasDerivAt (fun p => thetaTerm v p n) (qTerm v q n) q := by
  simpa only [thetaTerm, qTerm] using
    (hasDerivAt_pow (exponent n) q).mul_const (Complex.cos (angle v n))

private theorem hasDerivAt_theta_series {f f' : ℕ → ℂ → ℂ} {x : ℂ} {R : ℝ}
    {u : ℕ → ℝ} (hu : Summable u) (hx : x ∈ Metric.ball (0 : ℂ) R)
    (hf : ∀ n z, z ∈ Metric.ball (0 : ℂ) R → HasDerivAt (f n) (f' n z) z)
    (hbound : ∀ n z, z ∈ Metric.ball (0 : ℂ) R → ‖f' n z‖ ≤ u n)
    (hs : Summable (fun n => f n x)) :
    HasDerivAt (fun z => 1 + 2 * ∑' n, f n z) (2 * ∑' n, f' n x) x := by
  have h := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hf hbound hx hs hx
  exact (h.const_mul 2).const_add 1

end OMA.S_mo_452987

open OMA.S_mo_452987

theorem OMA.solution : type_of% @OMA.S_mo_452987.main := by
  intro v q C hq _hC
  let B : ℝ := ‖v‖ + 1
  let r : ℝ := (‖q‖ + 1) / 2
  have hvB : ‖v‖ < B := by dsimp [B]; linarith
  have hqr : ‖q‖ < r := by dsimp [r]; linarith
  have hr : r < 1 := by dsimp [r]; linarith
  have hvBall : v ∈ Metric.ball (0 : ℂ) B := by
    simpa only [Metric.mem_ball, dist_zero_right] using hvB
  have hqBall : q ∈ Metric.ball (0 : ℂ) r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hqr
  obtain ⟨hu, hbound⟩ := series_majorant B r
    ((norm_nonneg v).trans hvB.le) ((norm_nonneg q).trans hqr.le) hr
  have hb := hbound v q hvB.le hqr.le
  have ht : Summable (fun n => ‖thetaTerm v q n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hb n).1) hu
  have hv : Summable (fun n => ‖vTerm v q n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hb n).2.1) hu
  have hq' : Summable (fun n => ‖qTerm v q n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hb n).2.2) hu
  have hdv : HasDerivAt (fun w => theta w q) (2 * ∑' n, vTerm v q n) v := by
    apply hasDerivAt_theta_series (f := fun n w => thetaTerm w q n)
      (f' := fun n w => vTerm w q n) hu hvBall
    · exact fun n w _ => hasDerivAt_thetaTerm_v w q n
    · intro n w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact (hbound w q hw.le hqr.le n).2.1
    · exact ht.of_norm
  have hdq : HasDerivAt (theta v) (2 * ∑' n, qTerm v q n) q := by
    apply hasDerivAt_theta_series (f := fun n p => thetaTerm v p n)
      (f' := fun n p => qTerm v p n) hu hqBall
    · exact fun n p _ => hasDerivAt_thetaTerm_q v p n
    · intro n p hp
      rw [Metric.mem_ball, dist_zero_right] at hp
      exact (hbound v p hvB.le hp.le n).2.2
    · exact ht.of_norm
  refine ⟨ht, hv, hq', ?_⟩
  rw [hdv.deriv, hdq.deriv]
  exact ⟨rfl, rfl, rfl⟩
