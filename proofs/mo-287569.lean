import OMAStatements.S_mo_287569

-- Problem: Interchange of sum and integral (on a "Poisson summation")
-- Upstream: formal-conjectures statements/mo-287569.lean:0 (declaration OMA.S_mo_287569.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Disproof with `f(x) = e^{-x} - 3e^{-2x} + 2e^{-4x}`. It decays exponentially, `f(0) = 0` so
`f = O(x)` at `0⁺`, it is integrable on `(0, ∞)` with integral `1 - 3/2 + 2/4 = 0`, and so every
scaled integral `∫ f((n+1)x) dx = (n+1)⁻¹ ∫ f` vanishes. But with `y = e^{-x} ∈ (0, 1)` the series
`∑ₙ f((n+1)x) = y/(1-y) - 3y²/(1-y²) + 2y⁴/(1-y⁴) = y(1-y)/((1+y)(1+y²))` is positive (and at most
`e^{-x}`), so its integral over `(0, ∞)` is positive, not `0`.
-/

open Filter Set MeasureTheory Asymptotics Topology Real

namespace OMA.MO287569Proof

/-- The counterexample. -/
noncomputable def f (x : ℝ) : ℝ := exp (-1 * x) - 3 * exp (-2 * x) + 2 * exp (-4 * x)

/-- The closed form of the series. -/
noncomputable def G (x : ℝ) : ℝ :=
  exp (-x) * (1 - exp (-x)) / ((1 + exp (-x)) * (1 + exp (-x) ^ 2))

lemma integrableOn_exp (c : ℝ) (hc : 0 < c) : IntegrableOn (fun x => exp (-c * x)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (by linarith) 0

lemma integral_exp (c : ℝ) (hc : 0 < c) : ∫ x in Ioi (0:ℝ), exp (-c * x) = c⁻¹ := by
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp [div_neg, neg_div]

lemma f_integrable : IntegrableOn f (Ioi 0) :=
  (((integrableOn_exp 1 one_pos).sub ((integrableOn_exp 2 two_pos).const_mul 3)).add
    ((integrableOn_exp 4 (by norm_num)).const_mul 2))

lemma f_integral : ∫ x in Ioi (0:ℝ), f x = 0 := by
  have hA : IntegrableOn (fun x => exp (-1 * x) - 3 * exp (-2 * x)) (Ioi 0) :=
    (integrableOn_exp 1 one_pos).sub ((integrableOn_exp 2 two_pos).const_mul 3)
  have hB : IntegrableOn (fun x => 2 * exp (-4 * x)) (Ioi 0) :=
    (integrableOn_exp 4 (by norm_num)).const_mul 2
  have hB3 : IntegrableOn (fun x => 3 * exp (-2 * x)) (Ioi 0) :=
    (integrableOn_exp 2 two_pos).const_mul 3
  unfold f
  rw [integral_add hA hB, integral_sub (integrableOn_exp 1 one_pos) hB3,
    integral_const_mul, integral_const_mul, integral_exp 1 one_pos, integral_exp 2 two_pos,
    integral_exp 4 (by norm_num)]
  norm_num

lemma scaled_integral (n : ℕ) : ∫ x in Ioi (0:ℝ), f (((n : ℝ) + 1) * x) = 0 := by
  rw [integral_comp_mul_left_Ioi f 0 (by positivity), mul_zero, f_integral, smul_zero]

lemma series_eq (x : ℝ) (hx : 0 < x) : ∑' n : ℕ, f (((n : ℝ) + 1) * x) = G x := by
  set y := exp (-x) with hy
  have hy0 : 0 < y := exp_pos _
  have hy1 : y < 1 := by rw [hy, Real.exp_lt_one_iff]; linarith
  have hpow : ∀ (c : ℕ) (n : ℕ), exp (-(c : ℝ) * (((n : ℝ) + 1) * x)) = (y ^ c) ^ (n + 1) := by
    intro c n
    rw [hy, ← exp_nat_mul, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hterm : ∀ n : ℕ, f (((n : ℝ) + 1) * x) =
      (y ^ 1) ^ (n + 1) - 3 * (y ^ 2) ^ (n + 1) + 2 * (y ^ 4) ^ (n + 1) := by
    intro n
    unfold f
    rw [← hpow 1, ← hpow 2, ← hpow 4]
    norm_num
  have geo : ∀ r : ℝ, 0 ≤ r → r < 1 → HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
    intro r h0 h1
    have := (hasSum_geometric_of_lt_one h0 h1).mul_left r
    simp only [← pow_succ'] at this
    rwa [div_eq_mul_inv]
  have h1 := geo (y ^ 1) (by positivity) (by simpa using hy1)
  have h2 := geo (y ^ 2) (by positivity) (pow_lt_one₀ hy0.le hy1 (by norm_num))
  have h4 := geo (y ^ 4) (by positivity) (pow_lt_one₀ hy0.le hy1 (by norm_num))
  have hs := (h1.sub (h2.mul_left 3)).add (h4.mul_left 2)
  simp_rw [hterm]
  rw [hs.tsum_eq]
  unfold G
  rw [← hy]
  have e1 : 1 - y ≠ 0 := by linarith
  have e2 : 1 - y ^ 2 ≠ 0 := by nlinarith
  have e4 : 1 - y ^ 4 ≠ 0 := by nlinarith [pow_pos hy0 2, pow_lt_one₀ hy0.le hy1 (by norm_num : 4 ≠ 0)]
  have e5 : (1 + y) * (1 + y ^ 2) ≠ 0 := by positivity
  field_simp
  ring

lemma G_pos (x : ℝ) (hx : 0 < x) : 0 < G x := by
  unfold G
  have hy0 : 0 < exp (-x) := exp_pos _
  have hy1 : exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  apply div_pos (mul_pos hy0 (by linarith)) (by positivity)

lemma G_le (x : ℝ) (hx : 0 < x) : G x ≤ exp (-x) := by
  unfold G
  have hy0 : 0 < exp (-x) := exp_pos _
  have hy1 : exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_pos hy0 2, pow_pos hy0 3, pow_pos hy0 4]

lemma G_integrable : IntegrableOn G (Ioi 0) := by
  have hc : Continuous G := by
    unfold G
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity
  refine Integrable.mono' (integrableOn_exp 1 one_pos) hc.aestronglyMeasurable.restrict ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_of_nonneg (G_pos x hx).le, neg_one_mul]
  exact G_le x hx

end OMA.MO287569Proof

open OMA.MO287569Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287569.main) := by
  intro H
  have hdecay : ∀ m : ℕ, f =O[atTop] (fun x : ℝ => x ^ (-(m : ℝ))) := by
    intro m
    have e1 := (isLittleO_exp_neg_mul_rpow_atTop one_pos (-(m : ℝ))).isBigO
    have e2 := ((isLittleO_exp_neg_mul_rpow_atTop two_pos (-(m : ℝ))).isBigO).const_mul_left 3
    have e4 := ((isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ) < 4)
      (-(m : ℝ))).isBigO).const_mul_left 2
    have hf_eq : f = (fun x => exp (-1 * x)) - (fun x => 3 * exp (-2 * x)) +
        (fun x => 2 * exp (-4 * x)) := by
      funext x; simp [f]
    rw [hf_eq]
    exact (e1.sub e2).add e4
  have hzero : f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (1 : ℝ)) := by
    refine IsBigO.of_bound 30 ?_
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 / 4 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hx0
    have hx0' : (0 : ℝ) < x := hx0
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0']
    have b1 := Real.abs_exp_sub_one_le (x := -1 * x) (by rw [abs_le]; constructor <;> linarith)
    have b2 := Real.abs_exp_sub_one_le (x := -2 * x) (by rw [abs_le]; constructor <;> linarith)
    have b4 := Real.abs_exp_sub_one_le (x := -4 * x) (by rw [abs_le]; constructor <;> linarith)
    have hf : f x = (exp (-1 * x) - 1) - 3 * (exp (-2 * x) - 1) + 2 * (exp (-4 * x) - 1) := by
      unfold f; ring
    rw [hf]
    rw [abs_le] at b1 b2 b4 ⊢
    rw [abs_of_neg (by linarith : -1 * x < 0)] at b1
    rw [abs_of_neg (by linarith : -2 * x < 0)] at b2
    rw [abs_of_neg (by linarith : -4 * x < 0)] at b4
    constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b4.1, b4.2]
  obtain ⟨h1, -⟩ := H f hdecay ⟨1, one_pos, hzero⟩ f_integrable f_integral
  simp only [scaled_integral, tsum_zero] at h1
  have hcongr : ∫ x in Ioi (0:ℝ), ∑' n : ℕ, f (((n : ℝ) + 1) * x) = ∫ x in Ioi (0:ℝ), G x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => series_eq x hx
  rw [hcongr] at h1
  have hpos : 0 < ∫ x in Ioi (0:ℝ), G x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => (G_pos x hx).le))
      G_integrable]
    have : Function.support G ∩ Ioi 0 = Ioi 0 := by
      ext x
      simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
      exact fun hx => (G_pos x hx).ne'
    rw [this, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  linarith
