import OMAStatements.S_mo_165318

open MeasureTheory Set InnerProductSpace
open scoped Real Convex

namespace OMA.P_mo_165318

open OMA.S_mo_165318

noncomputable section

def mode (n : ℕ) (θ : ℝ) : ℝ := Real.cos (↑n * θ)
def potential (n : ℕ) (b : ℝ) (z : ℂ) : ℝ := b * (z ^ n).re

lemma norm_point (θ : ℝ) : ‖point θ‖ = 1 := by simp [point]

lemma point_mode (n : ℕ) (θ : ℝ) : ((point θ) ^ n).re = mode n θ := by
  simp [point, circleMap, mode, ← Complex.exp_nat_mul, Complex.exp_re]

lemma radial (n : ℕ) (b r θ : ℝ) :
    potential n b ((r : ℂ) * point θ) = (b * mode n θ) * r ^ n := by
  rw [potential, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, point_mode]
  ring

lemma trace_potential (n : ℕ) (b θ : ℝ) : trace (potential n b) θ = b * mode n θ := by
  simp [trace, potential, point_mode]

lemma harmonic_potential (n : ℕ) (b : ℝ) :
    HarmonicOnNhd (potential n b) (Metric.ball (0 : ℂ) 1) := by
  intro z _
  have h : AnalyticAt ℂ (fun w : ℂ => (b : ℂ) * w ^ n) z := by fun_prop
  have hf : (fun w : ℂ => ((b : ℂ) * w ^ n).re) = potential n b := by
    funext w
    rw [Complex.re_ofReal_mul, potential]
  rw [← hf]
  exact h.harmonicAt_re

lemma boundaryNorm_mul (b : ℝ) (u : ℝ → ℝ) :
    boundaryNorm (fun θ => b * u θ) = |b| * boundaryNorm u := by
  simp only [boundaryNorm, abs_mul, intervalIntegral.integral_const_mul]

lemma bound_mode_above (n : ℕ) : boundaryNorm (mode n) ≤ 2 * π := by
  have hC : Continuous (fun θ => |mode n θ|) := by unfold mode; fun_prop
  unfold boundaryNorm
  calc
    _ ≤ ∫ _θ in (0 : ℝ)..2 * π, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by positivity) (hC.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro θ _
      exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    _ = _ := by simp

lemma integral_mode_zero {n : ℕ} (hn : n ≠ 0) : (∫ θ in (0 : ℝ)..2 * π, mode n θ) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold mode
  rw [intervalIntegral.integral_comp_mul_left Real.cos hn', mul_zero, integral_cos,
    Real.sin_zero, sub_zero]
  have he : (n : ℝ) * (2 * π) = ((2 * n : ℕ) : ℝ) * π := by push_cast; ring
  rw [he, Real.sin_nat_mul_pi, smul_zero]

lemma mode_two (n : ℕ) (θ : ℝ) : mode (2 * n) θ = 2 * (mode n θ) ^ 2 - 1 := by
  unfold mode
  push_cast
  rw [mul_assoc, Real.cos_two_mul]

lemma continuous_mode (n : ℕ) : Continuous (mode n) := by unfold mode; fun_prop

lemma bound_mode_below {n : ℕ} (hn : n ≠ 0) : π ≤ boundaryNorm (mode n) := by
  have hC := (continuous_mode n).pow 2
  have hA := (continuous_mode n).abs
  have hv : (∫ θ in (0 : ℝ)..2 * π, (mode n θ)^2) = π := by
    calc
      _ = ∫ θ in (0 : ℝ)..2 * π, (1 / 2 : ℝ) * (1 + mode (2 * n) θ) := by
        apply intervalIntegral.integral_congr
        intro θ _
        change (mode n θ)^2 = (1 / 2 : ℝ) * (1 + mode (2 * n) θ)
        rw [mode_two]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
            ((continuous_mode (2 * n)).intervalIntegrable _ _),
          integral_mode_zero (by omega)]
        simp
  rw [← hv]
  apply intervalIntegral.integral_mono_on (by positivity) (hC.intervalIntegrable _ _)
    (hA.intervalIntegrable _ _)
  intro θ _
  change mode n θ ^ 2 ≤ |mode n θ|
  have h1 : |mode n θ| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [← sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (mode n θ)) (sub_nonneg.mpr h1)]

lemma point_range : range point = Metric.sphere (0 : ℂ) 1 := by
  simp [point]

lemma point_one_turn : point '' Ioc 0 (2*π) = Metric.sphere (0 : ℂ) 1 := by
  simp [point]

lemma boundaryNorm_arclength (u : ℝ → ℝ) :
    boundaryNorm u = ∫ θ in 0..2 * π, |u θ| * ‖deriv point θ‖ := by
  unfold boundaryNorm
  apply intervalIntegral.integral_congr
  intro θ _
  have h : ‖deriv point θ‖ = 1 := by simp [point]
  change |u θ| = |u θ| * ‖deriv point θ‖
  rw [h, mul_one]

lemma mode_abs (n : ℕ) (θ : ℝ) : |mode n θ| ≤ 1 :=
  abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

lemma mode_three (n : ℕ) (θ : ℝ) : 2 * mode n θ * mode (2 * n) θ = mode (3 * n) θ + mode n θ := by
  unfold mode
  have h3 : (↑(3 * n) : ℝ) * θ = (n : ℝ) * θ + (↑(2 * n) : ℝ) * θ := by push_cast; ring
  have h1 : (n : ℝ) * θ = (↑(2 * n) : ℝ) * θ - (n : ℝ) * θ := by push_cast; ring
  calc
    _ = Real.cos ((n : ℝ) * θ + (↑(2 * n) : ℝ) * θ) +
        Real.cos ((↑(2 * n) : ℝ) * θ - (n : ℝ) * θ) := by
      rw [Real.cos_add, Real.cos_sub]
      ring
    _ = _ := by rw [← h3, ← h1]





def packet (n : ℕ) (b : ℝ) (θ : ℝ) : ℝ := 1/2 + b * mode n θ
def data (n : ℕ) (θ : ℝ) : ℝ := 1/2 + (3/8) * mode n θ + (1/32) * mode (2*n) θ

def poly (n : ℕ) (a b c d e : ℝ) :=
  potential 0 a + potential n b + potential (2*n) c + potential (3*n) d + potential (4*n) e

def polyTrace (n : ℕ) (a b c d e : ℝ) (θ : ℝ) : ℝ :=
  a + b * mode n θ + c * mode (2*n) θ + d * mode (3*n) θ + e * mode (4*n) θ

def polyNormal (n : ℕ) (b c d e : ℝ) (θ : ℝ) : ℝ :=
  (n : ℝ) * (b * mode n θ) + (2*n : ℕ) * (c * mode (2*n) θ) +
    (3*n : ℕ) * (d * mode (3*n) θ) + (4*n : ℕ) * (e * mode (4*n) θ)

lemma potential_hasDeriv (n : ℕ) (b θ : ℝ) :
    HasDerivAt (fun r : ℝ => potential n b ((r : ℂ) * point θ)) ((n : ℝ) * (b * mode n θ)) 1 := by
  simp_rw [radial]
  simpa [mul_comm] using (hasDerivAt_pow n (1 : ℝ)).const_mul (b * mode n θ)

lemma polyExt (n : ℕ) (a b c d e : ℝ) (u : ℝ → ℝ) (hu : ∀ θ, polyTrace n a b c d e θ = (u θ)^2) :
    SquareExtension u (poly n a b c d e) (polyNormal n b c d e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hC (j : ℕ) (x : ℝ) : Continuous (potential j x) := by unfold potential; fun_prop
    exact ((((hC _ _).add (hC _ _)).add (hC _ _)).add (hC _ _)).add (hC _ _)
  · exact ((((harmonic_potential _ _).add (harmonic_potential _ _)).add
      (harmonic_potential _ _)).add (harmonic_potential _ _)).add (harmonic_potential _ _)
  · intro θ
    rw [← hu θ]
    simp [trace, poly, potential, point_mode, polyTrace]
  · unfold polyNormal mode
    fun_prop
  · intro θ
    have h := ((((potential_hasDeriv 0 a θ).add (potential_hasDeriv n b θ)).add
      (potential_hasDeriv (2*n) c θ)).add (potential_hasDeriv (3*n) d θ)).add (potential_hasDeriv (4*n) e θ)
    convert h using 1 <;> first | rfl | simp [polyNormal]

lemma packetBound (n : ℕ) (b : ℝ) (hb : |b| ≤ 1/2) : ∀ θ, packet n b θ ∈ Icc 0 1 := by
  intro θ
  have h : |b * mode n θ| ≤ 1/2 := by
    rw [abs_mul]
    nlinarith [mul_nonneg (abs_nonneg b) (sub_nonneg.mpr (mode_abs n θ))]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  exact ⟨by unfold packet; linarith, by unfold packet; linarith⟩

lemma original_pair {n : ℕ} (hn : n ≠ 0) {b a : ℝ} (hb : |b| ≤ 1/2)
    (h1 : b + (1/2) * a*b = 3/8) (h2 : (1/2)*a*b^2 = 1/32) :
    IsResolvent (a / (2 * (n : ℝ))) (data n) (packet n b) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  refine ⟨by unfold packet mode; fun_prop, packetBound n b hb,
    _, _, polyExt n (1/4 + b^2/2) b (b^2/2) 0 0 _ ?_, ?_⟩
  · intro θ
    unfold polyTrace packet
    rw [mode_two]
    ring
  · intro θ
    have he : (a / (2 * (n : ℝ))) * polyNormal n b (b^2/2) 0 0 θ =
        (1/2) * a * (b * mode n θ + b^2 * mode (2*n) θ) := by
      unfold polyNormal
      push_cast
      field_simp [hn']; ring
    rw [he]
    unfold packet data
    linear_combination mode n θ * h1 + mode (2*n) θ * h2

lemma data_admissible (n : ℕ) : Admissible (data n) := by
  have hbound θ : data n θ ∈ Icc 0 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (mode_abs n θ)
    obtain ⟨hl', hu'⟩ := abs_le.mp (mode_abs (2*n) θ)
    exact ⟨by unfold data; linarith, by unfold data; linarith⟩
  refine ⟨by unfold data mode; fun_prop, hbound, _, _,
    polyExt n (1/4 + ((3/8 : ℝ)^2 + (1/32 : ℝ)^2)/2) (3/8 + (3/8)*(1/32))
      (1/32 + (3/8)^2/2) ((3/8)*(1/32)) ((1/32)^2/2) _ ?_⟩
  intro θ
  have h2 := mode_two n θ
  have h4 := mode_two (2*n) θ
  rw [show 2*(2*n) = 4*n by omega] at h4
  have h3 := mode_three n θ
  unfold polyTrace data
  linear_combination ((3/8 : ℝ)^2/2)*h2 + ((1/32 : ℝ)^2/2)*h4 - ((3/8 : ℝ)*(1/32))*h3

lemma dist_packet (n : ℕ) :
    boundaryNorm (fun θ => packet n (1/4) θ - packet n (1/8) θ) = (1/8) * boundaryNorm (mode n) := by
  have hf : (fun θ => packet n (1/4) θ - packet n (1/8) θ) = fun θ => (1/8) * mode n θ := by
    funext θ
    unfold packet
    ring
  rw [hf, boundaryNorm_mul]
  norm_num

lemma bound_data (n : ℕ) : boundaryNorm (data n) ≤ 2 * π := by
  obtain ⟨hc, hb, _⟩ := data_admissible n
  unfold boundaryNorm
  calc
    _ ≤ ∫ _θ in (0 : ℝ)..2 * π, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by positivity) (hc.abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      exact fun θ _ => (abs_of_nonneg (hb θ).1).le.trans (hb θ).2
    _ = _ := by simp

lemma counterexample (K : ℝ) (hK : 0 ≤ K) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ g u v : ℝ → ℝ,
      Admissible g ∧ boundaryNorm g ≤ 2 * π ∧ IsResolvent τ g u ∧ IsResolvent (4 * τ) g v ∧
      τ * K < boundaryNorm (fun θ => u θ - v θ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * K / π)
  have hP : 0 < π := Real.pi_pos
  have hnR : (0 : ℝ) < n := (div_nonneg (by positivity) hP.le).trans_lt hn
  have hn0 : n ≠ 0 := by exact_mod_cast hnR.ne'
  let τ : ℝ := 1 / (2 * (n : ℝ))
  refine ⟨τ, by dsimp [τ]; positivity, data n, packet n (1/4), packet n (1/8),
    data_admissible n, bound_data n, ?_, ?_, ?_⟩
  · apply original_pair (a := 1) hn0 <;> norm_num
  · convert original_pair (a := 4) hn0 (b := 1/8) (by norm_num) (by norm_num) (by norm_num) using 1
    dsimp [τ]
    ring
  · rw [dist_packet]
    have hC : 4*K < (n : ℝ) * π := (div_lt_iff₀ hP).mp hn
    have hτ : τ * K < π / 8 := by
      have he : τ * K = K / (2 * (n : ℝ)) := by dsimp [τ]; ring
      rw [he, div_lt_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
      nlinarith
    exact hτ.trans_le (by linarith [bound_mode_below hn0])

lemma harmonic_zero_le {U : ℂ → ℝ} (hc : Continuous U) (hh : HarmonicOnNhd U disk)
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) 1, U z ≤ 0) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, U z ≤ 0 := by
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hc.continuousOn
  have hx0 : U x ≤ 0 := by
    by_cases hin : x ∈ disk
    · obtain ⟨F, hF, hFr⟩ := hh.exists_analyticOnNhd_ball_re_eq
      let G (z : ℂ) := Complex.exp (F z)
      have hG : AnalyticOnNhd ℂ G disk := by
        intro z hz
        have ha : AnalyticAt ℂ Complex.exp (F z) := by fun_prop
        exact ha.comp (hF z hz)
      have hnorm (z : ℂ) (hz : z ∈ disk) : ‖G z‖ = Real.exp (U z) := by
        change ‖Complex.exp (F z)‖ = Real.exp (U z)
        rw [Complex.norm_exp]
        exact congrArg Real.exp (hFr hz)
      have hn : ∀ᶠ z in nhds x, z ∈ disk := Metric.isOpen_ball.mem_nhds hin
      have hmax : IsLocalMax (norm ∘ G) x := by
        filter_upwards [hn] with z hz
        change ‖G z‖ ≤ ‖G x‖
        rw [hnorm z hz, hnorm x hin]
        exact Real.exp_le_exp.mpr (hm (Metric.ball_subset_closedBall hz))
      have hd : ∀ᶠ z in nhds x, DifferentiableAt ℂ G z := hn.mono fun z hz => (hG z hz).differentiableAt
      have heq := Complex.eventually_eq_of_isLocalMax_norm hd hmax
      have hconst : AnalyticOnNhd ℂ (fun _ : ℂ => G x) disk := by
        intro z hz
        fun_prop
      have hGc := hG.eqOn_of_preconnected_of_eventuallyEq hconst
        (convex_ball (0 : ℂ) 1).isPreconnected hin heq
      have hU (z : ℂ) (hz : z ∈ disk) : U z = U x := by
        apply Real.exp_injective
        rw [← hnorm z hz, ← hnorm x hin, hGc hz]
      have hcl : closure disk ⊆ {z | U z = U x} :=
        closure_minimal hU (isClosed_eq hc continuous_const)
      have hz : (1 : ℂ) ∈ closure disk := by
        rw [disk, closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
        simp [Metric.mem_closedBall]
      have hh1 : U 1 = U x := hcl hz
      rw [← hh1]
      exact hb 1 (by simp)
    · apply hb
      simp only [Metric.mem_closedBall] at hx
      simp only [disk, Metric.mem_ball] at hin
      exact le_antisymm hx (le_of_not_gt hin)
  exact fun z hz => (hm hz).trans hx0

lemma extension_eq_closedBall {u d e : ℝ → ℝ} {U V : ℂ → ℝ}
    (hU : SquareExtension u U d) (hV : SquareExtension u V e) :
    EqOn U V (Metric.closedBall (0 : ℂ) 1) := by
  have hboundary : EqOn U V (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    rw [← point_range] at hz
    obtain ⟨θ, rfl⟩ := hz
    change trace U θ = trace V θ
    rw [hU.2.2.1 θ, hV.2.2.1 θ]
  have hUV := harmonic_zero_le (U := U - V) (hU.1.sub hV.1) (hU.2.1.sub hV.2.1)
    (fun z hz => sub_nonpos.mpr (hboundary hz).le)
  have hVU := harmonic_zero_le (U := V - U) (hV.1.sub hU.1) (hV.2.1.sub hU.2.1)
    (fun z hz => sub_nonpos.mpr (hboundary hz).ge)
  exact fun z hz => le_antisymm (sub_nonpos.mp (hUV z hz)) (sub_nonpos.mp (hVU z hz))

lemma normal_unique {u d e : ℝ → ℝ} {U V : ℂ → ℝ}
    (hU : SquareExtension u U d) (hV : SquareExtension u V e) : d = e := by
  funext θ
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hUV : ∀ r ∈ Icc (0 : ℝ) 1, U ((r : ℂ) * point θ) = V ((r : ℂ) * point θ) := by
    intro r hr
    apply extension_eq_closedBall hU hV
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_point, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  have hd := (hU.2.2.2.2 θ).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have he := (hV.2.2.2.2 θ).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 1 := uniqueDiffOn_Icc zero_lt_one 1 h1
  exact ((hd.derivWithin hu).symm.trans (derivWithin_congr hUV (hUV 1 h1))).trans (he.derivWithin hu)

lemma max_sphere_le {W : ℂ → ℝ} (hc : Continuous W) (hh : HarmonicOnNhd W disk) {x : ℂ}
    (hmax : IsMaxOn W (Metric.sphere (0 : ℂ) 1) x) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, W z ≤ W x := by
  have hconst : HarmonicOnNhd (fun _ : ℂ => W x) disk := by
    simpa [potential, disk] using harmonic_potential 0 (W x)
  have hh' := harmonic_zero_le (U := W - fun _ => W x) (hc.sub continuous_const) (hh.sub hconst)
    (fun z hz => sub_nonpos.mpr (hmax hz))
  exact fun z hz => sub_nonpos.mp (hh' z hz)

lemma resolvent_le {τ : ℝ} (hτ : 0 < τ) {g u v : ℝ → ℝ}
    (hu : IsResolvent τ g u) (hv : IsResolvent τ g v) : ∀ θ, u θ ≤ v θ := by
  obtain ⟨_, huBound, U, d, hU, hUd⟩ := hu
  obtain ⟨_, hvBound, V, e, hV, hVe⟩ := hv
  let W := U - V
  obtain ⟨x, hx, hm⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, by simp⟩ (hU.1.sub hV.1).continuousOn
  have hmax : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, W z ≤ W x :=
    max_sphere_le (hU.1.sub hV.1) (hU.2.1.sub hV.2.1) hm
  rw [← point_range] at hx
  obtain ⟨α, rfl⟩ := hx
  have hposCone : (-1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 1 := by
    apply mem_posTangentConeAt_of_segment_subset
    have hh : (1 : ℝ) + -1 = 0 := by norm_num
    rw [hh, segment_symm]
    simp [segment_eq_Icc]
  have hmRad : IsMaxOn (fun r : ℝ => W ((r : ℂ) * point α)) (Icc 0 1) 1 := by
    intro r hr
    change W ((r : ℂ) * point α) ≤ W ((1 : ℂ) * point α)
    rw [one_mul]
    apply hmax
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_point, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  have hdr := (hU.2.2.2.2 α).sub (hV.2.2.2.2 α)
  have hnon := hmRad.localize.hasFDerivWithinAt_nonpos hdr.hasDerivWithinAt.hasFDerivWithinAt hposCone
  have hde : 0 ≤ d α - e α := by simpa using hnon
  have huv : u α ≤ v α := by
    nlinarith [mul_nonneg hτ.le hde, hUd α, hVe α]
  have hWα : W (point α) ≤ 0 := by
    change trace U α - trace V α ≤ 0
    rw [hU.2.2.1 α, hV.2.2.1 α]
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) (add_nonneg (huBound α).1 (hvBound α).1)]
  intro θ
  have heq : W (point θ) ≤ 0 :=
    (hmax _ (by simp [Metric.mem_closedBall, norm_point])).trans hWα
  change trace U θ - trace V θ ≤ 0 at heq
  rw [hU.2.2.1 θ, hV.2.2.1 θ] at heq
  nlinarith [(huBound θ).1, (hvBound θ).1]

lemma resolvent_unique {τ : ℝ} (hτ : 0 < τ) {g u v : ℝ → ℝ}
    (hu : IsResolvent τ g u) (hv : IsResolvent τ g v) : u = v := by
  funext θ
  exact le_antisymm (resolvent_le hτ hu hv θ) (resolvent_le hτ hv hu θ)

lemma no_estimate : ¬ ∃ M : ℝ, 0 ≤ M ∧ ∃ L : ℝ → ℝ, Monotone L ∧
    (∀ r ≥ 0, 0 ≤ L r) ∧ ∀ τ > 0, ∀ g u v : ℝ → ℝ, Admissible g →
      IsResolvent τ g u → IsResolvent (4 * τ) g v →
        boundaryNorm (fun θ => u θ - v θ) ≤ τ * M * L (boundaryNorm g) := by
  rintro ⟨M, hM, L, hL, hL0, h⟩
  have hK : 0 ≤ M * L (2 * π) := mul_nonneg hM (hL0 _ (by positivity))
  obtain ⟨τ, hτ, g, u, v, hg, hnorm, hu, hv, hdist⟩ := counterexample _ hK
  apply not_le_of_gt hdist
  exact (h τ hτ g u v hg hu hv).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL hnorm) (mul_nonneg hτ.le hM))

lemma trace_independent {u : ℝ → ℝ} (hu : Admissible u) {θ φ : ℝ} (h : point θ = point φ) :
    u θ = u φ := by
  obtain ⟨_, hb, U, d, hU⟩ := hu
  have h' : (u θ)^2 = (u φ)^2 := by
    rw [← hU.2.2.1 θ, ← hU.2.2.1 φ]
    exact congrArg U h
  nlinarith [(hb θ).1, (hb φ).1]

end
end OMA.P_mo_165318


theorem OMA.solution : type_of% @OMA.S_mo_165318.main :=
  ⟨fun _ _ _ _ _ => OMA.P_mo_165318.normal_unique,
    fun _ hτ _ _ _ => OMA.P_mo_165318.resolvent_unique hτ,
    OMA.P_mo_165318.no_estimate⟩
