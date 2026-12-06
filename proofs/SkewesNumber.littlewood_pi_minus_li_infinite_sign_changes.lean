import FormalConjectures.Wikipedia.SkewesNumber
import Mathlib

/-! Transfer weighted prime-power oscillations to integer prime-counting sign changes. -/

namespace OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R2

open ArithmeticFunction Real
open scoped Interval

private theorem weighted_count_decomp (x : ℝ) :
    (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, vonMangoldt k / Real.log (k : ℝ)) = (Nat.primeCounting ⌊x⌋₊ : ℝ) + (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬n.Prime, vonMangoldt n / Real.log (n : ℝ)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Ioc 0 ⌊x⌋₊)
    (p := Nat.Prime) (f := fun n => vonMangoldt n / Real.log (n : ℝ))]
  have hp : (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime = Nat.primesLE ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hb⟩, hn⟩ => ⟨hb, hn⟩, fun ⟨hb, hn⟩ => ⟨⟨hn.pos, hb⟩, hn⟩⟩
  rw [hp, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) ?_,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]
  intro n hn
  have hprime := (Nat.mem_primesLE.mp hn).2
  rw [vonMangoldt_apply_prime hprime, div_self (Real.log_pos (by exact_mod_cast hprime.one_lt)).ne']

private theorem weighted_count_ge (x : ℝ) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, vonMangoldt k / Real.log (k : ℝ)) := by
  rw [weighted_count_decomp]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg _))

private theorem low_weight (n : ℕ) :
    vonMangoldt n / Real.log (n : ℝ) ≤ vonMangoldt n / Real.log 2 := by
  rcases n with _ | _ | n
  · simp
  · simp
  · refine div_le_div_of_nonneg_left vonMangoldt_nonneg (Real.log_pos one_lt_two) ?_
    exact Real.log_le_log (by norm_num) (by exact_mod_cast Nat.le_add_left 2 n)

private theorem log_interval {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    0 ≤ Real.logIntegral b - Real.logIntegral a ∧
      Real.logIntegral b - Real.logIntegral a ≤ (b - a) / Real.log 2 := by
  have hi {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    apply continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_
    · intro t ht
      exact (by linarith [ht.1] : t ≠ 0)
    · intro t ht
      exact (Real.log_pos (by linarith [ht.1])).ne'
  have hdiff : Real.logIntegral b - Real.logIntegral a =
      ∫ t in a..b, 1 / Real.log t := by
    unfold Real.logIntegral
    have heq := intervalIntegral.integral_add_adjacent_intervals (hi le_rfl ha) (hi ha hab)
    linarith
  rw [hdiff]
  constructor
  · exact intervalIntegral.integral_nonneg hab fun t ht =>
      one_div_nonneg.mpr (Real.log_nonneg (by linarith [ht.1]))
  · have hmono := intervalIntegral.integral_mono_on hab (hi ha hab)
      (intervalIntegrable_const (c := (Real.log 2)⁻¹)) (fun t ht => by
        rw [one_div]
        exact inv_anti₀ (Real.log_pos one_lt_two)
          (Real.log_le_log (by norm_num) (ha.trans ht.1)))
    simpa [intervalIntegral.integral_const, div_eq_mul_inv, smul_eq_mul] using hmono

private theorem weighted_count_le :
    ∃ B : ℝ, ∀ x ≥ 2, (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, vonMangoldt k / Real.log (k : ℝ)) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) +
      B * (Real.sqrt x / Real.log x) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := max 0 C
  have hD (y : ℝ) : Chebyshev.psi y - Chebyshev.theta y ≤ D * Real.sqrt y :=
    (hC y).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.sqrt_nonneg y))
  refine ⟨4 * D / Real.log 2 + 2 * D, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
  have h2log : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  let s := (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime)
  let a := s.filter (fun n => n ≤ ⌊Real.sqrt x⌋₊)
  let b := s.filter (fun n => ¬n ≤ ⌊Real.sqrt x⌋₊)
  have ha : a = (Finset.Ioc 0 ⌊Real.sqrt x⌋₊).filter (fun n : ℕ => ¬n.Prime) := by
    have hf : ⌊Real.sqrt x⌋₊ ≤ ⌊x⌋₊ :=
      Nat.floor_mono (Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith⟩)
    ext n
    simp only [a, s, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨hp, hn⟩, hb⟩ => ⟨⟨hp.1, hb⟩, hn⟩,
      fun ⟨⟨hp, hb⟩, hn⟩ => ⟨⟨⟨hp, hb.trans hf⟩, hn⟩, hb⟩⟩
  have hlow : ∑ n ∈ a, vonMangoldt n / Real.log (n : ℝ) ≤ D * Real.sqrt (Real.sqrt x) /
      Real.log 2 := by
    calc
      _ ≤ ∑ n ∈ a, vonMangoldt n / Real.log 2 :=
        Finset.sum_le_sum fun n _ => low_weight n
      _ = (Chebyshev.psi (Real.sqrt x) - Chebyshev.theta (Real.sqrt x)) / Real.log 2 := by
        rw [← Finset.sum_div, ha, ← Chebyshev.psi_sub_theta_eq_sum_not_prime]
      _ ≤ _ := div_le_div_of_nonneg_right (hD _) h2log.le
  have hhigh : ∑ n ∈ b, vonMangoldt n / Real.log (n : ℝ) ≤
      D * Real.sqrt x / (Real.log x / 2) := by
    calc
      _ ≤ ∑ n ∈ b, vonMangoldt n / (Real.log x / 2) := by
        apply Finset.sum_le_sum
        intro n hn
        have hlt : Real.sqrt x < (n : ℝ) := by
          apply (Nat.floor_lt (Real.sqrt_nonneg x)).mp
          exact Nat.lt_of_not_ge (Finset.mem_filter.mp hn).2
        apply div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity)
        calc
          Real.log x / 2 = Real.log (Real.sqrt x) := (Real.log_sqrt hx0).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log hsqrt hlt.le
      _ ≤ ∑ n ∈ s, vonMangoldt n / (Real.log x / 2) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
      _ = (Chebyshev.psi x - Chebyshev.theta x) / (Real.log x / 2) := by
        rw [← Finset.sum_div, Chebyshev.psi_sub_theta_eq_sum_not_prime]
      _ ≤ _ := div_le_div_of_nonneg_right (hD _) (by positivity)
  have hs : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]
    congr 1
    norm_num
  have hproduct : Real.sqrt (Real.sqrt x) * (Real.sqrt (Real.sqrt x)) = Real.sqrt x := by
    nlinarith [Real.sq_sqrt (Real.sqrt_nonneg x)]
  have hsize : Real.sqrt (Real.sqrt x) * Real.log x ≤ 4 * Real.sqrt x := by
    have hlog := Real.log_le_rpow_div (x := x) (ε := 1 / 4) hx0 (by norm_num)
    rw [← hs] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (Real.sqrt x))
    calc
      _ ≤ Real.sqrt (Real.sqrt x) * (Real.sqrt (Real.sqrt x) / (1 / 4)) := hm
      _ = _ := by linear_combination 4 * hproduct
  have hsmall : D * Real.sqrt (Real.sqrt x) / Real.log 2 ≤
      (4 * D / Real.log 2) * (Real.sqrt x / Real.log x) := by
    have hD0 : 0 ≤ D := le_max_left _ _
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hsize hD0]
  rw [weighted_count_decomp]
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) + (∑ n ∈ s, vonMangoldt n / Real.log (n : ℝ)) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun n => n ≤ ⌊Real.sqrt x⌋₊)]
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) +
    ((∑ n ∈ a, vonMangoldt n / Real.log (n : ℝ)) +
      (∑ n ∈ b, vonMangoldt n / Real.log (n : ℝ))) ≤ _
  rw [add_mul]
  have hh : D * Real.sqrt x / (Real.log x / 2) = 2 * D * (Real.sqrt x / Real.log x) := by ring
  linarith [hlow.trans hsmall, hhigh.trans_eq hh]

-- The weighted prime-power count has positive and negative oscillations of
-- unbounded size on the sqrt(x)/log(x) scale.  Only a constant margin is
-- needed on the negative side.
def H1 : Prop :=
  ∀ B X : ℝ, ∃ x ≥ max 2 X,
    Real.logIntegral x + B * (Real.sqrt x / Real.log x) <
      (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, vonMangoldt k / Real.log (k : ℝ))

def H2 : Prop :=
  ∀ X : ℝ, ∃ x ≥ max 2 X,
    (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, vonMangoldt k / Real.log (k : ℝ)) + (Real.log 2)⁻¹ <
      Real.logIntegral x

theorem main : H1 → H2 → type_of% @SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes := by
  intro habove hbelow
  constructor
  · obtain ⟨B, hB⟩ := weighted_count_le
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨x, hx, hs⟩ := habove B (N + 1 : ℕ)
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx2
    have hn : N + 1 ≤ ⌊x⌋₊ := Nat.le_floor ((le_max_right _ _).trans hx)
    have hr := log_interval (by exact_mod_cast hn2) (Nat.floor_le (by linarith [hx2]))
    have hb := hB x hx2
    exact ⟨⌊x⌋₊, ⟨hn2, by linarith [hr.1]⟩, by omega⟩
  · apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨x, hx, hs⟩ := hbelow (N + 1 : ℕ)
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx2
    have hn : N + 1 ≤ ⌊x⌋₊ := Nat.le_floor ((le_max_right _ _).trans hx)
    have hr := log_interval (by exact_mod_cast hn2) (Nat.floor_le (by linarith [hx2]))
    have hshort : (x - (⌊x⌋₊ : ℝ)) / Real.log 2 ≤ (Real.log 2)⁻¹ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one x])
        (Real.log_pos one_lt_two).le
    have hp := weighted_count_ge x
    exact ⟨⌊x⌋₊, ⟨hn2, by linarith [hr.2.trans hshort]⟩, by omega⟩

end OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R2

/-!
# Proof of `SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes.R2.H1`

Proves that for every `B : ℝ` and `X : ℝ`, there exists `x ≥ max 2 X` such that
`Real.logIntegral x + B * (Real.sqrt x / Real.log x) < ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, vonMangoldt k / Real.log k`.

Combined with `R2.H2`, this closes Littlewood's 1914 theorem on infinitely many sign changes
of `π(x) - li(x)`.

Proof architecture (adapted from merged `proofs/ChebyshevBias.littlewood_mod_four_sign_changes.R1.H2.lean`
from `L(s, χ₄)` to `zetaReg s = (s - 1) * ζ(s)` and `xiZeta s = s * (s - 1) * Λ₀(s) + 1`):
- Part A (`landau_zero_free_upper`): Landau one-sided singularity argument forces `zetaReg s ≠ 0` on `Re s > 1/2`.
- Part B1 (`critical_line_zero_count_param`): Parameterized critical-line zero count via Jensen + `xiZeta` functional equation.
- Part B2 (`sum_inv_sq_zeros_bounded`): Uniform bound on `∑ m(γ) / (1/4 + γ^2)`.
- Part C (`fejer_explicit_formula_upper`): Flipped-sign Fejer explicit formula via `M(s) = zetaReg(s) * exp(E_full(s))`.
- Part D (`OMA.solution`): Compact-group recurrence (`mapClusterPt_one_atTop_pow`) yields contradiction.
-/

namespace SkewesH1Proof

open Complex Filter MeasureTheory Set Topology ArithmeticFunction Finset Real
open scoped BigOperators Nat

/- ### Section 1: Regularized zeta `(s - 1) * ζ(s)` and real-axis nonvanishing -/

noncomputable def zetaReg (s : ℂ) : ℂ :=
  Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1 s

lemma zetaReg_one : zetaReg 1 = 1 := by
  simp [zetaReg]

lemma zetaReg_of_ne_one {s : ℂ} (hs : s ≠ 1) : zetaReg s = (s - 1) * riemannZeta s := by
  simp [zetaReg, hs]

lemma zetaReg_differentiable : Differentiable ℂ zetaReg := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · have h1 : DifferentiableAt ℂ (fun z : ℂ => (z - 1) * riemannZeta z) s :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact zetaReg_of_ne_one hz
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ 1 := hz
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) z :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz')
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz')
        fun w hw => zetaReg_of_ne_one hw)
    · change ContinuousAt (Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1) 1
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one

lemma zetaReg_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaReg s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hne
  · simp [zetaReg]
  · rw [zetaReg_of_ne_one hne]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_le_re hs)

noncomputable def etaTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)

lemma etaTerm_eq_integral (k : ℕ) (s : ℂ) :
    etaTerm k s = s * ∫ t in ((2 * k + 1 : ℕ) : ℝ)..((2 * k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1)) := by
  have ha : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hab : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hderiv : ∀ t ∈ Set.uIcc ((2 * k + 1 : ℕ) : ℝ) ((2 * k + 2 : ℕ) : ℝ),
      HasDerivAt (fun u : ℝ => -((u : ℂ) ^ (-s))) (s * (t : ℂ) ^ (-(s + 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1) * 1) t :=
      ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [htpos]))).comp_ofReal
    have h3 := h2.neg
    refine h3.congr_deriv ?_
    have hexp : -s - 1 = -(s + 1) := by ring
    rw [hexp]; ring
  have hcont : ContinuousOn (fun t : ℝ => s * (t : ℂ) ^ (-(s + 1)))
      (Set.uIcc ((2 * k + 1 : ℕ) : ℝ) ((2 * k + 2 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.mul fun t ht => ?_
    exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]; unfold etaTerm; simp only [Complex.ofReal_natCast]; ring

lemma norm_etaTerm_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖etaTerm k s‖ ≤ ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  rw [etaTerm_eq_integral, norm_mul]
  have ha : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hab : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hlen : |((2 * k + 2 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ)| = 1 := by
    have : ((2 * k + 2 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [this, abs_one]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)))
    (a := ((2 * k + 1 : ℕ) : ℝ)) (b := ((2 * k + 2 : ℕ) : ℝ))
    (f := fun t : ℝ => (t : ℂ) ^ (-(s + 1))) fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      have htpos : 0 < t := lt_trans ha ht.1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
      exact Real.rpow_le_rpow_of_nonpos ha ht.1.le (by linarith)
  rw [hlen, mul_one] at hbd
  exact hbd

lemma summable_etaTerm_bound {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-(δ + 1)))) := by
    have := Real.summable_nat_rpow_inv.mpr (show 1 < δ + 1 by linarith)
    refine this.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  exact h1.comp_injective (fun a b h => by omega)

lemma etaSum_differentiableOn :
    DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, etaTerm k s) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hre0 : 0 < s₀.re := hs₀
  set δ := s₀.re / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  let U : Set ℂ := Metric.ball s₀ δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_mem : s₀ ∈ U := Metric.mem_ball_self hδ
  have hM : Summable (fun k : ℕ => (‖s₀‖ + δ) * ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1))) :=
    (summable_etaTerm_bound hδ).mul_left (‖s₀‖ + δ)
  have hdiff_k : ∀ k : ℕ, DifferentiableOn ℂ (etaTerm k) U := by
    intro k z _
    have h1 : 0 < (((2 * k + 1 : ℕ) : ℂ)).re := by simp; positivity
    have h2 : 0 < (((2 * k + 2 : ℕ) : ℂ)).re := by simp; positivity
    exact (((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).sub
      ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2))).differentiableWithinAt
  have hbd : ∀ k : ℕ, ∀ z ∈ U, ‖etaTerm k z‖ ≤ (‖s₀‖ + δ) * ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) := by
    intro k z hz
    have hdist : ‖z - s₀‖ < δ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
    have hzre : δ < z.re := by
      have h1 := Complex.abs_re_le_norm (z - s₀)
      simp only [Complex.sub_re] at h1
      have hlt := (abs_lt.mp (lt_of_le_of_lt h1 hdist)).1
      linarith [hδ_def]
    have hznorm : ‖z‖ ≤ ‖s₀‖ + δ := by
      calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ ‖s₀‖ + δ := by linarith
    have hpow : ((2 * k + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)) (by linarith)
    exact (norm_etaTerm_le k (lt_trans hδ hzre)).trans
      (mul_le_mul hznorm hpow (Real.rpow_nonneg (by positivity) _) (by positivity))
  have hhol : DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, etaTerm k s) U :=
    differentiableOn_tsum_of_summable_norm hM hdiff_k hU_open hbd
  exact (hhol.differentiableAt (hU_open.mem_nhds hU_mem)).differentiableWithinAt

lemma eta_eq_tsum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = ∑' k : ℕ, etaTerm k s := by
  have hζ : riemannZeta s = ∑' n : ℕ, (n : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    refine tsum_congr fun n => ?_
    rw [one_div, Complex.cpow_neg]
  have hsum_all : Summable (fun n : ℕ => (n : ℂ) ^ (-s)) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-s.re))) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hs
    refine Summable.of_norm_bounded h1 fun n => ?_
    rcases n with _ | n
    · rw [Nat.cast_zero, Nat.cast_zero, Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this; linarith),
        norm_zero]; exact Real.rpow_nonneg (le_refl 0) _
    · rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  have hsum_odd : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) :=
    hsum_all.comp_injective (fun a b h => by omega)
  have hsum_even : Summable (fun k : ℕ => ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) :=
    hsum_all.comp_injective (fun a b h => by omega)
  have h0 : ((0 : ℕ) : ℂ) ^ (-s) = 0 := by
    rw [Nat.cast_zero]
    exact Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this; linarith)
  have hsplit : ∑' n : ℕ, (n : ℂ) ^ (-s) =
      (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) + (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) := by
    rw [hsum_all.tsum_eq_zero_add, h0, zero_add]
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
      hsum_all.comp_injective Nat.succ_injective
    have heven_odd := tsum_even_add_odd
      (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s))
      (hshift.comp_injective (fun a b h => by omega))
      (hshift.comp_injective (fun a b h => by omega))
    rw [← heven_odd]
  have heven_eq : ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s) =
      (2 : ℂ) ^ (-s) * ∑' n : ℕ, (n : ℂ) ^ (-s) := by
    rw [hsum_all.tsum_eq_zero_add, h0, zero_add, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have h2 : ((2 * k + 2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) * (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have htsum_sub : ∑' k : ℕ, etaTerm k s =
      (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) - (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) :=
    hsum_odd.tsum_sub hsum_even
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [hζ, htsum_sub, h2pow]
  have hodd_eq : (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) =
      (∑' n : ℕ, (n : ℂ) ^ (-s)) - (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) := by
    rw [hsplit]; ring
  rw [hodd_eq, heven_eq]; ring

lemma zetaReg_real_ne_zero {σ : ℝ} (hσ : 0 < σ) : zetaReg (σ : ℂ) ≠ 0 := by
  by_cases h1 : 1 ≤ σ
  · exact zetaReg_ne_zero_of_one_le_re (by simp [h1])
  · push Not at h1
    let lhs : ℂ → ℂ := Function.update (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 1 (Real.log 2 : ℂ)
    have hlhs_diff : DifferentiableOn ℂ lhs {s : ℂ | 0 < s.re} := by
      intro s _
      rcases ne_or_eq s 1 with hs | rfl
      · have h1' : DifferentiableAt ℂ (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) s :=
          ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
            ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp)))).mul
            (differentiableAt_riemannZeta hs)
        exact (h1'.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hs)
          fun z hz => Function.update_of_ne (show z ≠ 1 from hz) _ _)).differentiableWithinAt
      · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt.differentiableWithinAt
        · filter_upwards [self_mem_nhdsWithin] with z hz
          have hz' : z ≠ 1 := hz
          have h1' : DifferentiableAt ℂ (fun w : ℂ => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w) z :=
            ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
              ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp)))).mul
              (differentiableAt_riemannZeta hz')
          exact h1'.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz')
            fun w hw => Function.update_of_ne (show w ≠ 1 from hw) _ _)
        · change ContinuousAt (Function.update (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 1 (Real.log 2 : ℂ)) 1
          rw [continuousAt_update_same]
          have hd : HasDerivAt (fun z : ℂ => -(2 : ℂ) ^ (1 - z)) (Real.log 2 : ℂ) 1 := by
            have hsub : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) 1 :=
              ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))).congr_deriv (by ring)
            have hc := (hsub.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).neg
            refine hc.congr_deriv ?_
            rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]; simp
          have hslope : Tendsto (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) / (z - 1)) (𝓝[≠] 1) (𝓝 (Real.log 2 : ℂ)) := by
            have h2' := hasDerivAt_iff_tendsto_slope.mp hd
            refine h2'.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with z hz
            simp only [slope_def_field, sub_self, Complex.cpow_zero, sub_neg_eq_add]
            ring
          have hprod := hslope.mul riemannZeta_residue_one
          rw [mul_one] at hprod
          refine hprod.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hz0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
          field_simp [hz0]
    have heq_all : ∀ s : ℂ, 0 < s.re → lhs s = ∑' k : ℕ, etaTerm k s := by
      have hopen : IsOpen {s : ℂ | 0 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
      have hconn : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
      have han1 : AnalyticOnNhd ℂ lhs {s : ℂ | 0 < s.re} := hlhs_diff.analyticOnNhd hopen
      have han2 : AnalyticOnNhd ℂ (fun s => ∑' k : ℕ, etaTerm k s) {s : ℂ | 0 < s.re} :=
        etaSum_differentiableOn.analyticOnNhd hopen
      have hev : lhs =ᶠ[𝓝 (2 : ℂ)] (fun s => ∑' k : ℕ, etaTerm k s) := by
        filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
        have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
        simp only [lhs, Function.update_of_ne hz1]
        exact eta_eq_tsum_of_one_lt_re hz
      exact fun s hs => han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn (by simp : (2 : ℂ) ∈ {s : ℂ | 0 < s.re}) hev hs
    have hσ_eq := heq_all (σ : ℂ) (by simp [hσ])
    have hσ_ne1 : (σ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp only [lhs, Function.update_of_ne hσ_ne1] at hσ_eq
    have hre_pos : 0 < (∑' k : ℕ, etaTerm k (σ : ℂ)).re := by
      have hterm_re : ∀ k : ℕ, (etaTerm k (σ : ℂ)).re =
          ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) := by
        intro k; unfold etaTerm
        rw [Complex.sub_re, ← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
          Complex.ofReal_re, Complex.ofReal_re]
      have hsumm : Summable (fun k : ℕ => etaTerm k (σ : ℂ)) := by
        refine Summable.of_norm_bounded (g := fun k => ‖(σ : ℂ)‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1)))
          ((summable_etaTerm_bound hσ).mul_left _) fun k => ?_
        have h1 := norm_etaTerm_le k (by rw [Complex.ofReal_re]; exact hσ)
        rw [Complex.ofReal_re] at h1
        exact h1
      rw [Complex.re_tsum hsumm]
      simp_rw [hterm_re]
      have hnn : ∀ k : ℕ, 0 ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) := fun k => by
        have hle : ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)) (by linarith)
        linarith
      have h0pos : 0 < ((2 * 0 + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * 0 + 2 : ℕ) : ℝ) ^ (-σ) := by
        have hlt : ((2 : ℝ) ^ (-σ)) < (1 : ℝ) ^ (-σ) := by
          rw [Real.one_rpow, Real.rpow_neg (by norm_num)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hσ)
        simpa using sub_pos.mpr hlt
      have hre_summ : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) := by
        simpa [hterm_re] using Complex.reCLM.summable hsumm
      exact lt_of_lt_of_le h0pos (hre_summ.le_tsum 0 fun k _ => hnn k)
    intro hzero
    rw [zetaReg_of_ne_one hσ_ne1] at hzero
    rcases mul_eq_zero.mp hzero with hsub | hζ0
    · exact hσ_ne1 (sub_eq_zero.mp hsub)
    · rw [hζ0, mul_zero] at hσ_eq
      rw [← hσ_eq, Complex.zero_re] at hre_pos
      exact lt_irrefl 0 hre_pos


/- ### Section 2: Holomorphic antiderivative and logarithm on convex open sets -/

lemma exists_holomorphic_antideriv_on_convex {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) {c : ℂ} (hc : c ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ F : ℂ → ℂ, F c = 0 ∧ ∀ z ∈ U, HasDerivAt F (f z) z := by
  let F : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..1, f (c + (t : ℂ) * (z - c)) * (z - c)
  refine ⟨F, by simp [F], fun z0 hz0 => ?_⟩
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp hU z0 hz0
  have hball_half : Metric.closedBall z0 (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let K : Set ℂ := (fun p : ℝ × ℂ => c + (p.1 : ℂ) * (p.2 - c)) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z0 (r / 2))
  have hK_sub : K ⊆ U := by
    rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    dsimp only
    have h1 : c + (t : ℂ) * (w - c) = (1 - t) • c + t • w := by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [h1]
    exact hconv hc (hball_half hw) (by linarith [ht.2]) ht.1 (by ring)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall z0 (r / 2))).image (by fun_prop)
  have hfc_cont : ContinuousOn f K := (hf.continuousOn).mono hK_sub
  have hdf_diff : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hdf_cont : ContinuousOn (deriv f) K := (hdf_diff.continuousOn).mono hK_sub
  obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn hfc_cont
  obtain ⟨M2, hM2⟩ := hK_comp.exists_bound_of_continuousOn hdf_cont
  let B : ℝ := max 0 M2 * (‖z0 - c‖ + r / 2) + max 0 M1
  let G : ℂ → ℝ → ℂ := fun z t => f (c + (t : ℂ) * (z - c)) * (z - c)
  let G' : ℂ → ℝ → ℂ := fun z t =>
    deriv f (c + (t : ℂ) * (z - c)) * (t : ℂ) * (z - c) + f (c + (t : ℂ) * (z - c))
  have hmemK : ∀ z ∈ Metric.ball z0 (r / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c + (t : ℂ) * (z - c) ∈ K := fun z hz t ht =>
    ⟨(t, z), ⟨ht, Metric.ball_subset_closedBall hz⟩, rfl⟩
  have hG_deriv : ∀ z ∈ Metric.ball z0 (r / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun w => G w t) (G' z t) z := by
    intro z hz t ht
    have hpt : c + (t : ℂ) * (z - c) ∈ U := hK_sub (hmemK z hz t ht)
    have hf_at : HasDerivAt f (deriv f (c + (t : ℂ) * (z - c))) (c + (t : ℂ) * (z - c)) :=
      (hf.differentiableAt (hU.mem_nhds hpt)).hasDerivAt
    have hin : HasDerivAt (fun w => c + (t : ℂ) * (w - c)) (t : ℂ) z := by
      have h1 := ((hasDerivAt_id z).sub_const c).const_mul (t : ℂ)
      simpa using h1.const_add c
    have hcomp := hf_at.comp z hin
    have hsub : HasDerivAt (fun w => w - c) 1 z := (hasDerivAt_id z).sub_const c
    have hmul := hcomp.mul hsub
    refine hmul.congr_deriv ?_
    dsimp [G']; ring
  have hG_bound : ∀ z ∈ Metric.ball z0 (r / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖G' z t‖ ≤ B := by
    intro z hz t ht
    have hpt := hmemK z hz t ht
    have h1 : ‖deriv f (c + (t : ℂ) * (z - c))‖ ≤ max 0 M2 :=
      le_trans (hM2 _ hpt) (le_max_right _ _)
    have h2 : ‖f (c + (t : ℂ) * (z - c))‖ ≤ max 0 M1 :=
      le_trans (hM1 _ hpt) (le_max_right _ _)
    have h3 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    have h4 : ‖z - c‖ ≤ ‖z0 - c‖ + r / 2 := by
      have hzdist : ‖z - z0‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z - c‖ = ‖(z - z0) + (z0 - c)‖ := by ring_nf
        _ ≤ ‖z - z0‖ + ‖z0 - c‖ := norm_add_le _ _
        _ ≤ ‖z0 - c‖ + r / 2 := by linarith
    dsimp [G']
    calc
      ‖deriv f (c + (t : ℂ) * (z - c)) * (t : ℂ) * (z - c) + f (c + (t : ℂ) * (z - c))‖
          ≤ ‖deriv f (c + (t : ℂ) * (z - c)) * (t : ℂ) * (z - c)‖ +
              ‖f (c + (t : ℂ) * (z - c))‖ := norm_add_le _ _
      _ = ‖deriv f (c + (t : ℂ) * (z - c))‖ * ‖(t : ℂ)‖ * ‖z - c‖ +
              ‖f (c + (t : ℂ) * (z - c))‖ := by rw [norm_mul, norm_mul]
      _ ≤ (max 0 M2) * 1 * (‖z0 - c‖ + r / 2) + max 0 M1 := by
            have hmul1 : ‖deriv f (c + (t : ℂ) * (z - c))‖ * ‖(t : ℂ)‖ ≤ max 0 M2 * 1 :=
              mul_le_mul h1 h3 (norm_nonneg _) (le_max_left _ _)
            exact add_le_add (mul_le_mul hmul1 h4 (norm_nonneg _) (by positivity)) h2
      _ = B := by dsimp [B]; ring
  have hcont_G : ∀ z ∈ Metric.ball z0 (r / 2), ContinuousOn (G z) (Set.Icc 0 1) := fun z hz =>
    (hfc_cont.comp (by fun_prop) (fun t ht => hmemK z hz t ht)).mul continuousOn_const
  have hcont_G' : ContinuousOn (G' z0) (Set.Icc 0 1) := by
    have hz0m : z0 ∈ Metric.ball z0 (r / 2) := Metric.mem_ball_self (by positivity)
    exact (((hdf_cont.comp (by fun_prop) (fun t ht => hmemK z0 hz0m t ht)).mul
      (Complex.continuous_ofReal.continuousOn)).mul continuousOn_const).add
      (hfc_cont.comp (by fun_prop) (fun t ht => hmemK z0 hz0m t ht))
  have hz0m : z0 ∈ Metric.ball z0 (r / 2) := Metric.mem_ball_self (by positivity)
  have hciB : IntervalIntegrable (fun _ : ℝ => B) volume 0 1 := intervalIntegrable_const
  have hdiff_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball z0 (r / 2)) (bound := fun _ => B)
    (Metric.isOpen_ball.mem_nhds hz0m)
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz0m) fun z hz =>
      ((hcont_G z hz).mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    ((hcont_G z0 hz0m).intervalIntegrable_of_Icc zero_le_one)
    ((hcont_G'.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht z hz =>
      hG_bound z hz t (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le zero_le_one] at ht)))
    hciB
    (Filter.Eventually.of_forall fun t ht z hz =>
      hG_deriv z hz t (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le zero_le_one] at ht)))).2
  have hftc_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (s : ℂ) * f (c + (s : ℂ) * (z0 - c))) (G' z0 t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpt : c + (t : ℂ) * (z0 - c) ∈ U := hK_sub (hmemK z0 hz0m t ht)
    have hf_at : HasDerivAt f (deriv f (c + (t : ℂ) * (z0 - c))) (c + (t : ℂ) * (z0 - c)) :=
      (hf.differentiableAt (hU.mem_nhds hpt)).hasDerivAt
    have hin : HasDerivAt (fun s : ℝ => c + (s : ℂ) * (z0 - c)) (z0 - c) t := by
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h1 := (h0.mul_const (z0 - c)).const_add c
      simpa using h1
    have hcomp := hf_at.comp t hin
    have hmul := (Complex.ofRealCLM.hasDerivAt (x := t)).mul hcomp
    refine hmul.congr_deriv ?_
    dsimp [G']; ring
  have hint_ftc : IntervalIntegrable (G' z0) volume 0 1 :=
    hcont_G'.intervalIntegrable_of_Icc zero_le_one
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_deriv hint_ftc
  have hval : ∫ t in (0 : ℝ)..1, G' z0 t = f z0 := by
    rw [heval]; simp
  exact hdiff_int.congr_deriv hval

lemma exists_holomorphic_log_on_convex {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) {c : ℂ} (hc : c ∈ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hne : ∀ z ∈ U, f z ≠ 0) (v0 : ℂ) (hv0 : Complex.exp v0 = f c) :
    ∃ L : ℂ → ℂ, L c = v0 ∧ (∀ z ∈ U, HasDerivAt L (deriv f z / f z) z) ∧
      ∀ z ∈ U, Complex.exp (L z) = f z := by
  have hld : DifferentiableOn ℂ (fun z => deriv f z / f z) U :=
    (hf.deriv hU).div hf hne
  obtain ⟨F, hFc, hFderiv⟩ := exists_holomorphic_antideriv_on_convex hU hconv hc hld
  let L : ℂ → ℂ := fun z => v0 + F z
  have hLderiv : ∀ z ∈ U, HasDerivAt L (deriv f z / f z) z := fun z hz =>
    (hFderiv z hz).const_add v0
  have hconst : ∀ z ∈ U, f z * Complex.exp (-L z) = 1 := by
    have hQd : ∀ z ∈ U, HasDerivAt (fun w => f w * Complex.exp (-L w)) 0 z := by
      intro z hz
      have hf' := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      have hE' : HasDerivAt (fun w => Complex.exp (-L w))
          (Complex.exp (-L z) * -(deriv f z / f z)) z := ((hLderiv z hz).neg).cexp
      have hmul : HasDerivAt (fun w => f w * Complex.exp (-L w))
          (deriv f z * Complex.exp (-L z) + f z * (Complex.exp (-L z) * -(deriv f z / f z))) z :=
        hf'.mul hE'
      have hzero : deriv f z * Complex.exp (-L z) +
          f z * (Complex.exp (-L z) * -(deriv f z / f z)) = 0 := by
        have hfz := hne z hz
        field_simp [hfz]; ring
      exact hmul.congr_deriv hzero
    intro z hz
    have hQeq := hconv.is_const_of_fderivWithin_eq_zero
      (f := fun w => f w * Complex.exp (-L w))
      (fun w hw => (hQd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen hU hw, (hQd w hw).hasFDerivAt.fderiv]; simp)
      hz hc
    rw [hQeq]
    simp [L, hFc, ← hv0, ← Complex.exp_add]
  refine ⟨L, by simp [L, hFc], hLderiv, fun z hz => ?_⟩
  have h1 := hconst z hz
  calc
    Complex.exp (L z) = 1 * Complex.exp (L z) := (one_mul _).symm
    _ = (f z * Complex.exp (-L z)) * Complex.exp (L z) := by rw [h1]
    _ = f z * (Complex.exp (-L z) * Complex.exp (L z)) := by ring
    _ = f z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

lemma exists_holomorphic_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) (hne : ∀ z ∈ Metric.ball c R, f z ≠ 0)
    (v0 : ℂ) (hv0 : Complex.exp v0 = f c) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball c R) ∧
      F c = v0 ∧ ∀ z ∈ Metric.ball c R, Complex.exp (F z) = f z := by
  obtain ⟨F, hFc, hFd, hFexp⟩ := exists_holomorphic_log_on_convex Metric.isOpen_ball
    (convex_ball c R) (Metric.mem_ball_self hR) hf hne v0 hv0
  exact ⟨F, fun z hz => (hFd z hz).differentiableAt.differentiableWithinAt, hFc, hFexp⟩

/- ### Section 3: Mellin transforms of `piWeight` and `Real.logIntegral` -/

noncomputable def piWeight (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, vonMangoldt k / Real.log (k : ℝ)

noncomputable def Hfun (t : ℝ) : ℝ :=
  piWeight t + (Real.log 2)⁻¹ - Real.logIntegral t

lemma measurable_piWeight : Measurable piWeight := by
  have : piWeight = (fun n : ℕ => ∑ k ∈ Finset.Ioc 0 n, vonMangoldt k / Real.log (k : ℝ)) ∘ Nat.floor := rfl
  rw [this]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor

lemma hasDerivAt_logIntegral {x : ℝ} (hx : 1 < x) :
    HasDerivAt Real.logIntegral (1 / Real.log x) x := by
  have hcont : ContinuousOn (fun u : ℝ => 1 / Real.log u) (Set.Ioi (1 : ℝ)) := by
    refine continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_
    · intro u hu; exact (zero_lt_one.trans hu).ne'
    · intro u hu; exact (Real.log_pos hu).ne'
  have hint : IntervalIntegrable (fun u : ℝ => 1 / Real.log u) volume 2 x := by
    refine (hcont.mono ?_).intervalIntegrable
    intro u hu
    rcases le_total 2 x with h2x | hx2
    · rw [Set.uIcc_of_le h2x] at hu; exact lt_of_lt_of_le one_lt_two hu.1
    · rw [Set.uIcc_comm, Set.uIcc_of_le hx2] at hu; exact lt_of_lt_of_le hx hu.1
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint
    (by
      rw [← nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds hx)]
      exact hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi x)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hx))
  have heq : Real.logIntegral = fun u : ℝ => Real.logIntegralTwo + ∫ t in (2 : ℝ)..u, 1 / Real.log t :=
    funext fun _ => rfl
  rw [heq]
  exact hderiv.const_add Real.logIntegralTwo

lemma continuousOn_logIntegral_Ioi : ContinuousOn Real.logIntegral (Set.Ioi (1 : ℝ)) :=
  fun _ hx => (hasDerivAt_logIntegral hx).continuousAt.continuousWithinAt

lemma aestronglyMeasurable_Hfun {N : ℕ} (hN : 3 ≤ N) :
    AEStronglyMeasurable Hfun (volume.restrict (Set.Ioi (N : ℝ))) := by
  have hsub : Set.Ioi (N : ℝ) ⊆ Set.Ioi (1 : ℝ) := Set.Ioi_subset_Ioi (by exact_mod_cast (by omega : 1 ≤ N))
  have hli : AEStronglyMeasurable Real.logIntegral (volume.restrict (Set.Ioi (N : ℝ))) :=
    (continuousOn_logIntegral_Ioi.mono hsub).aestronglyMeasurable measurableSet_Ioi
  exact ((measurable_piWeight.aestronglyMeasurable).add aestronglyMeasurable_const).sub hli

lemma abs_piWeight_le {t : ℝ} (ht : 0 ≤ t) : |piWeight t| ≤ t := by
  have hnn : 0 ≤ piWeight t := Finset.sum_nonneg fun k _ =>
    div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg k)
  rw [abs_of_nonneg hnn]
  have hle : piWeight t ≤ (⌊t⌋₊ : ℝ) := by
    calc piWeight t ≤ ∑ _k ∈ Finset.Ioc 0 ⌊t⌋₊, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ioc.mp hk).1
          by_cases hk2 : k = 1
          · subst hk2; simp
          · have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
            exact (div_le_one hlogpos).mpr vonMangoldt_le_log
      _ = (⌊t⌋₊ : ℝ) := by simp
  exact hle.trans (Nat.floor_le ht)

lemma abs_logIntegral_le {t : ℝ} (ht : 2 ≤ t) :
    |Real.logIntegral t| ≤ (|Real.logIntegralTwo| + 2) * t := by
  have hcont : ContinuousOn (fun u : ℝ => 1 / Real.log u) (Set.Icc 2 t) := by
    refine continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_
    · intro u hu; exact ne_of_gt (by linarith [hu.1])
    · intro u hu; exact (Real.log_pos (by linarith [hu.1])).ne'
  have hint_nn : 0 ≤ ∫ u in (2 : ℝ)..t, 1 / Real.log u :=
    intervalIntegral.integral_nonneg ht fun u hu =>
      one_div_nonneg.mpr (Real.log_nonneg (by linarith [hu.1]))
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmono := intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable_of_Icc ht)
    (intervalIntegrable_const (μ := volume) (c := (2 : ℝ))) fun u hu => by
      have hlu : (1 / 2 : ℝ) < Real.log u := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hu.1)
      rw [div_le_iff₀ (by linarith)]; linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hint_le : |∫ u in (2 : ℝ)..t, 1 / Real.log u| ≤ 2 * t := by
    rw [abs_of_nonneg hint_nn]; linarith
  have h1 : |Real.logIntegralTwo| ≤ |Real.logIntegralTwo| * t :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  rw [Real.logIntegral]
  calc |Real.logIntegralTwo + ∫ u in (2 : ℝ)..t, 1 / Real.log u|
      ≤ |Real.logIntegralTwo| + |∫ u in (2 : ℝ)..t, 1 / Real.log u| := abs_add_le _ _
    _ ≤ |Real.logIntegralTwo| * t + 2 * t := add_le_add h1 hint_le
    _ = (|Real.logIntegralTwo| + 2) * t := by ring

lemma abs_Hfun_le {t : ℝ} (ht : 2 ≤ t) : |Hfun t| ≤ (|Real.logIntegralTwo| + 4) * t := by
  have h1 := abs_piWeight_le (by linarith : 0 ≤ t)
  have h2 := abs_logIntegral_le ht
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hinv : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have hinv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (by linarith)
  dsimp [Hfun]
  calc |piWeight t + (Real.log 2)⁻¹ - Real.logIntegral t|
      ≤ |piWeight t + (Real.log 2)⁻¹| + |Real.logIntegral t| := abs_sub _ _
    _ ≤ |piWeight t| + |(Real.log 2)⁻¹| + |Real.logIntegral t| := by gcongr; exact abs_add_le _ _
    _ = |piWeight t| + (Real.log 2)⁻¹ + |Real.logIntegral t| := by rw [abs_of_nonneg hinv_nn]
    _ ≤ t + 2 + (|Real.logIntegralTwo| + 2) * t := by linarith
    _ ≤ (|Real.logIntegralTwo| + 4) * t := by linarith

lemma riemannZeta_eq_exp_mul_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = Complex.exp (s * ∫ t in Set.Ioi (1 : ℝ),
      (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  have h1 : riemannZeta s = (1 : DirichletCharacter ℂ 1).LFunction s := by
    rw [DirichletCharacter.LFunction_modOne_eq]
  rw [h1, DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hs,
    ← DirichletCharacter.LSeries_eq_exp_LSeries (1 : DirichletCharacter ℂ 1) hs]
  congr 1
  have hcongr : (fun n : ℕ => (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * (vonMangoldt n : ℂ) /
      (Real.log n : ℂ)) = (fun n : ℕ => ((vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) := by
    ext n
    have h1n : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
      exact MulChar.one_apply hu
    rw [h1n, one_mul]; push_cast; rfl
  rw [hcongr]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖((vonMangoldt k / Real.log (k : ℝ) : ℝ) : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_of_le atTop fun n => ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    calc ∑ k ∈ Finset.Icc 1 n, ‖((vonMangoldt k / Real.log (k : ℝ) : ℝ) : ℂ)‖
        ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg k))]
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          by_cases hk2 : k = 1
          · subst hk2; simp
          · exact (div_le_one (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))).mpr vonMangoldt_le_log
      _ = (n : ℝ) := by simp
  rw [LSeries_eq_mul_integral' (fun n => ((vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) zero_le_one hs hO]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hIcc : Finset.Icc 1 ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by ext k; simp; omega
  rw [hIcc, ← Complex.ofReal_sum]; rfl

lemma integrableOn_piWeight_cpow {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have h1 : Measurable (fun t : ℝ => (piWeight t : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_piWeight
    have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
    exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)
  have hint : IntegrableOn (fun t : ℝ => t ^ (-s.re)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
  calc |piWeight t| * t ^ (-(s.re + 1))
      ≤ t * t ^ (-(s.re + 1)) := mul_le_mul_of_nonneg_right (abs_piWeight_le htpos.le) (Real.rpow_nonneg htpos.le _)
    _ = t ^ (1 : ℝ) * t ^ (-(s.re + 1)) := by rw [Real.rpow_one]
    _ = t ^ (-s.re) := by rw [← Real.rpow_add htpos]; congr 1; ring

lemma integral_Ioc_piWeight_eq_sum (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    s * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      ∑ m ∈ Finset.Ico 1 N, (piWeight (m : ℝ) : ℂ) * (((m : ℂ) ^ (-s)) - (((m + 1 : ℕ) : ℂ) ^ (-s))) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hpiece : s * ∫ t in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (piWeight (m : ℝ) : ℂ) * (((m : ℂ) ^ (-s)) - (((m + 1 : ℕ) : ℂ) ^ (-s))) := by
      have hcongr : ∫ t in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
          (piWeight (m : ℝ) : ℂ) * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1)) := by
        rw [← intervalIntegral.integral_of_le hm1, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ t ∂volume, t ≠ ((m + 1 : ℕ) : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hne] with t ht hmem
        rw [Set.uIoc_of_le hm1] at hmem
        have hfl : ⌊t⌋₊ = m := by
          have hlt : t < ((m + 1 : ℕ) : ℝ) := lt_of_le_of_ne hmem.2 ht
          exact (Nat.floor_eq_iff (by linarith [hmem.1])).mpr ⟨hmem.1.le, by simpa using hlt⟩
        simp [piWeight, hfl]
      rw [hcongr]
      have hderiv : ∀ t ∈ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ),
          HasDerivAt (fun u : ℝ => -((u : ℂ) ^ (-s))) (s * (t : ℂ) ^ (-(s + 1))) t := by
        intro t ht
        rw [Set.uIcc_of_le hm1] at ht
        have htpos : 0 < t := by linarith [ht.1]
        have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1) * 1) t :=
          ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [htpos]))).comp_ofReal
        refine h2.neg.congr_deriv ?_
        have : -s - 1 = -(s + 1) := by ring
        rw [this]; ring
      have hcont : ContinuousOn (fun t : ℝ => s * (t : ℂ) ^ (-(s + 1))) (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
        rw [Set.uIcc_of_le hm1]
        refine continuousOn_const.mul fun t ht => ?_
        exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (by linarith [ht.1]))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      rw [intervalIntegral.integral_const_mul] at hftc
      calc s * ((piWeight (m : ℝ) : ℂ) * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1)))
          = (piWeight (m : ℝ) : ℂ) * (s * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1))) := by ring
        _ = (piWeight (m : ℝ) : ℂ) * ((((m : ℂ) ^ (-s)) - (((m + 1 : ℕ) : ℂ) ^ (-s)))) := by
            rw [hftc]; simp only [Complex.ofReal_natCast]; ring
    have hint1 : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioc (1 : ℝ) (m : ℝ)) := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioc (1 : ℝ) (m : ℝ))) := by
        have h1 : Measurable (fun t : ℝ => (piWeight t : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp measurable_piWeight
        have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioc (1 : ℝ) (m : ℝ)) := fun t ht =>
          (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
        exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioc)
      refine (integrableOn_const (C := (m : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht1 : 1 < t := ht.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht1), neg_re, add_re, one_re]
      calc |piWeight t| * t ^ (-(s.re + 1))
          ≤ t * 1 := mul_le_mul (abs_piWeight_le (by linarith))
            (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith))
            (Real.rpow_nonneg (by linarith) _) (by linarith)
        _ ≤ (m : ℝ) := by linarith [ht.2]
    have hint2 : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ))) := by
        have h1 : Measurable (fun t : ℝ => (piWeight t : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp measurable_piWeight
        have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := fun t ht =>
          (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (by linarith [ht.1]))).continuousWithinAt
        exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioc)
      refine (integrableOn_const (C := ((m + 1 : ℕ) : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht1 : 1 < t := by linarith [ht.1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht1), neg_re, add_re, one_re]
      calc |piWeight t| * t ^ (-(s.re + 1))
          ≤ t * 1 := mul_le_mul (abs_piWeight_le (by linarith))
            (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith))
            (Real.rpow_nonneg (by linarith) _) (by linarith)
        _ ≤ ((m + 1 : ℕ) : ℝ) := by linarith [ht.2]
    rw [← Set.Ioc_union_Ioc_eq_Ioc h1m hm1,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2,
      mul_add, ih, hpiece, Finset.sum_Ico_succ_top hm]

lemma integral_Ioi_const_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-(s + 1)) = (N : ℂ) ^ (-s) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hre : (-(s + 1)).re < -1 := by simp only [neg_re, add_re, one_re]; linarith
  have h1 := integral_Ioi_cpow_of_lt hre (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < (N : ℝ))
  have hexp : -(s + 1) + 1 = -s := by ring
  rw [h1, hexp]
  simp only [Complex.ofReal_natCast]
  field_simp [hs0]

lemma integrableOn_logIntegral_cpow {N : ℕ} (hN : 3 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (N : ℝ))) := by
    have h1 : ContinuousOn (fun t : ℝ => (Real.logIntegral t : ℂ)) (Set.Ioi (N : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_logIntegral_Ioi.mono (Set.Ioi_subset_Ioi hN1.le))
    have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN1, ht.out])))).continuousWithinAt
    exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ => (|Real.logIntegralTwo| + 2) * t ^ (-s.re)) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity : (0 : ℝ) < (N : ℝ))).const_mul (|Real.logIntegralTwo| + 2)
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := le_trans (by exact_mod_cast (show 2 ≤ N by omega)) ht.le
  have htpos : 0 < t := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
  calc |Real.logIntegral t| * t ^ (-(s.re + 1))
      ≤ ((|Real.logIntegralTwo| + 2) * t) * t ^ (-(s.re + 1)) := mul_le_mul_of_nonneg_right (abs_logIntegral_le ht2) (Real.rpow_nonneg htpos.le _)
    _ = (|Real.logIntegralTwo| + 2) * (t ^ (1 : ℝ) * t ^ (-(s.re + 1))) := by rw [Real.rpow_one]; ring
    _ = (|Real.logIntegralTwo| + 2) * t ^ (-s.re) := by rw [← Real.rpow_add htpos]; congr 2; ring

lemma integrableOn_cpow_div_log {N : ℕ} (hN : 3 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s) / (Real.log t : ℂ)) (Set.Ioi (N : ℝ)) := by
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s) / (Real.log t : ℂ))
      (volume.restrict (Set.Ioi (N : ℝ))) := by
    have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN2, ht.out])))).continuousWithinAt
    have h2 : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Ioi (N : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [hN2, ht.out]))
    exact (h1.div h2 fun t ht => Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [hN2, ht.out])).ne').aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ => 2 * t ^ (-s.re)) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity : (0 : ℝ) < (N : ℝ))).const_mul 2
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 < t := lt_trans hN2 ht
  have htpos : 0 < t := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log t := lt_trans (by linarith [Real.log_two_gt_d9]) (Real.log_lt_log (by norm_num) ht2)
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.rpow_nonneg htpos.le (-s.re)]

lemma integral_Ioi_logIntegral_eq {N : ℕ} (hN : 3 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) +
      ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (Real.log t : ℂ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Integration by parts on [N, R] for R ≥ N
  have hibp : ∀ R : ℝ, (N : ℝ) ≤ R →
      s * ∫ t in (N : ℝ)..R, (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) - (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s) +
        ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (Real.log t : ℂ) := by
    intro R hNR
    have hderiv : ∀ t ∈ Set.uIcc (N : ℝ) R,
        HasDerivAt (fun u : ℝ => -(Real.logIntegral u : ℂ) * (u : ℂ) ^ (-s))
          (-(t : ℂ) ^ (-s) / (Real.log t : ℂ) + s * ((Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) t := by
      intro t ht
      rw [Set.uIcc_of_le hNR] at ht
      have ht1 : 1 < t := lt_of_lt_of_le hN1 ht.1
      have htpos : 0 < t := zero_lt_one.trans ht1
      have hli_d : HasDerivAt (fun u : ℝ => (Real.logIntegral u : ℂ)) ((1 / Real.log t : ℝ) : ℂ) t :=
        (hasDerivAt_logIntegral ht1).ofReal_comp
      have hpow_d : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1) * 1) t :=
        ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [htpos]))).comp_ofReal
      have hmul := (hli_d.neg).mul hpow_d
      refine hmul.congr_deriv ?_
      have h1 : (Real.log t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos ht1).ne'
      have hexp : -s - 1 = -(s + 1) := by ring
      simp only [Pi.neg_apply]
      rw [hexp]; push_cast; field_simp [h1]
    have hcont1 : ContinuousOn (fun t : ℝ => -(t : ℂ) ^ (-s) / (Real.log t : ℂ)) (Set.uIcc (N : ℝ) R) := by
      rw [Set.uIcc_of_le hNR]
      have ha : ContinuousOn (fun t : ℝ => -(t : ℂ) ^ (-s)) (Set.Icc (N : ℝ) R) := fun t ht =>
        (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN1, ht.1])))).neg.continuousWithinAt
      have hb : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Icc (N : ℝ) R) :=
        Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [hN1, ht.1]))
      exact ha.div hb fun t ht => Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [hN1, ht.1])).ne'
    have hcont2 : ContinuousOn (fun t : ℝ => s * ((Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) (Set.uIcc (N : ℝ) R) := by
      rw [Set.uIcc_of_le hNR]
      have ha : ContinuousOn (fun t : ℝ => (Real.logIntegral t : ℂ)) (Set.Icc (N : ℝ) R) :=
        Complex.continuous_ofReal.comp_continuousOn (continuousOn_logIntegral_Ioi.mono fun t ht => show (1 : ℝ) < t by linarith [hN1, ht.1])
      have hb : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Icc (N : ℝ) R) := fun t ht =>
        (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN1, ht.1])))).continuousWithinAt
      exact continuousOn_const.mul (ha.mul hb)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont1.add hcont2).intervalIntegrable
    rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable,
      intervalIntegral.integral_const_mul] at hftc
    have hneg_int : ∫ t in (N : ℝ)..R, -(t : ℂ) ^ (-s) / (Real.log t : ℂ) =
        -(∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (Real.log t : ℂ)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hneg_int] at hftc
    simp only [Complex.ofReal_natCast] at hftc
    linear_combination hftc
  -- Take R → ∞
  have hLHS : Tendsto (fun R : ℝ => s * ∫ t in (N : ℝ)..R, (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      atTop (𝓝 (s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) :=
    (intervalIntegral_tendsto_integral_Ioi (N : ℝ) (integrableOn_logIntegral_cpow hN hs) tendsto_id).const_mul s
  have hInt2 : Tendsto (fun R : ℝ => ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (Real.log t : ℂ))
      atTop (𝓝 (∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (Real.log t : ℂ))) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) (integrableOn_cpow_div_log hN hs) tendsto_id
  have hbdry : Tendsto (fun R : ℝ => (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun R : ℝ => (|Real.logIntegralTwo| + 2) * R ^ (1 - s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => (|Real.logIntegralTwo| + 2) * R ^ (-(s.re - 1))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).const_mul (|Real.logIntegralTwo| + 2)
      refine h1.congr fun R => by congr 2; ring
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    have hRpos : 0 < R := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hRpos, neg_re]
    calc |Real.logIntegral R| * R ^ (-s.re)
        ≤ ((|Real.logIntegralTwo| + 2) * R) * R ^ (-s.re) := mul_le_mul_of_nonneg_right (abs_logIntegral_le hR) (Real.rpow_nonneg hRpos.le _)
      _ = (|Real.logIntegralTwo| + 2) * (R ^ (1 : ℝ) * R ^ (-s.re)) := by rw [Real.rpow_one]; ring
      _ = (|Real.logIntegralTwo| + 2) * R ^ (1 - s.re) := by rw [← Real.rpow_add hRpos, sub_eq_add_neg]
  have hRHS : Tendsto (fun R : ℝ => (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) -
      (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s) +
      ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (Real.log t : ℂ))
      atTop (𝓝 ((Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) +
      ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (Real.log t : ℂ))) := by
    simpa using ((tendsto_const_nhds.sub hbdry).add hInt2)
  have hev : (fun R : ℝ => s * ∫ t in (N : ℝ)..R, (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) =ᶠ[atTop]
      (fun R : ℝ => (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) - (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s) +
      ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (Real.log t : ℂ)) :=
    Filter.eventually_of_mem (eventually_ge_atTop (N : ℝ)) hibp
  exact tendsto_nhds_unique (hLHS.congr' hev) hRHS

lemma hasDerivAt_integral_cpow_div_log {N : ℕ} (hN : 3 ≤ N) {s₀ : ℂ} (hs₀ : 1 < s₀.re) :
    HasDerivAt (fun s : ℂ => ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (Real.log t : ℂ))
      (-(N : ℂ) ^ (1 - s₀) / (s₀ - 1)) s₀ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  set δ := (s₀.re - 1) / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t => (t : ℂ) ^ (-s) / (Real.log t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun s t => -((t : ℂ) ^ (-s))
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s => by
    have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN2, ht.out])))).continuousWithinAt
    have h2 : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Ioi (N : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [hN2, ht.out]))
    exact (h1.div h2 fun t ht => Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [hN2, ht.out])).ne').aestronglyMeasurable measurableSet_Ioi
  have hmeas' : AEStronglyMeasurable (F' s₀) μ := by
    have h1 : ContinuousOn (fun t : ℝ => -((t : ℂ) ^ (-s₀))) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN2, ht.out])))).neg.continuousWithinAt
    exact h1.aestronglyMeasurable measurableSet_Ioi
  have hbound_int : Integrable (fun t : ℝ => t ^ (-(1 + δ))) μ :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  have hbound : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ, ‖F' s t‖ ≤ t ^ (-(1 + δ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := by linarith [hN2, ht.out]
    have htpos : 0 < t := zero_lt_one.trans ht1
    have hsre : 1 + δ ≤ s.re := by
      have h1 := Complex.abs_re_le_norm (s - s₀)
      simp only [Complex.sub_re, Complex.re_ofNat] at h1
      have h2 : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
      linarith [hδ_def]
    dsimp [F']
    rw [norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
  have hdiff : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have htpos : 0 < t := lt_trans hNpos ht
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
    have hlogne : (Real.log t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [hN2, ht.out])).ne'
    have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-z)) ((t : ℂ) ^ (-s) * Complex.log (t : ℂ) * (-1)) s :=
      (hasDerivAt_id s).neg.const_cpow (Or.inl htne)
    rw [← Complex.ofReal_log htpos.le] at h1
    have h2 := h1.div_const (Real.log t : ℂ)
    refine h2.congr_deriv ?_
    dsimp [F']; field_simp [hlogne]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Eventually.of_forall hmeas) (integrableOn_cpow_div_log hN hs₀) hmeas' hbound hbound_int hdiff).2
  have hval : ∫ t, F' s₀ t ∂μ = -(N : ℂ) ^ (1 - s₀) / (s₀ - 1) := by
    have hre : (-s₀).re < -1 := by simp only [neg_re]; linarith
    have hint := integral_Ioi_cpow_of_lt hre hNpos
    have hneg : ∫ t, F' s₀ t ∂μ = -(∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s₀)) := by
      dsimp [F', μ]; rw [integral_neg]
    rw [hneg, hint]
    have h1 : -s₀ + 1 = 1 - s₀ := by ring
    have hne : s₀ - 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hne2 : 1 - s₀ ≠ 0 := fun h => hne (by linear_combination -h)
    rw [h1]; simp only [Complex.ofReal_natCast]; field_simp [hne, hne2]; ring
  rw [hval] at hres
  exact hres

lemma exists_entire_logIntegral_mellin (N : ℕ) (hN : 3 ≤ N) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
      ∀ s : ℂ, 1 < s.re →
        Complex.exp (s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
          (s - 1)⁻¹ * Complex.exp (E s) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  let h : ℂ → ℂ := Function.update (fun z : ℂ => (1 - (N : ℂ) ^ (1 - z)) / (z - 1)) 1 (Real.log N : ℂ)
  have hh_diff : Differentiable ℂ h := by
    intro s
    rcases ne_or_eq s 1 with hs | rfl
    · have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 - (N : ℂ) ^ (1 - z)) / (z - 1)) s :=
        ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
          ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp [hNpos])))).div
          (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs)
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hs)
        fun z hz => Function.update_of_ne (show z ≠ 1 from hz) _ _)
    · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : z ≠ 1 := hz
        have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 - (N : ℂ) ^ (1 - w)) / (w - 1)) z :=
          ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
            ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp [hNpos])))).div
            (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz')
        exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz')
          fun w hw => Function.update_of_ne (show w ≠ 1 from hw) _ _)
      · change ContinuousAt (Function.update (fun z : ℂ => (1 - (N : ℂ) ^ (1 - z)) / (z - 1)) 1 (Real.log N : ℂ)) 1
        rw [continuousAt_update_same]
        have hd : HasDerivAt (fun z : ℂ => -(N : ℂ) ^ (1 - z)) (Real.log N : ℂ) 1 := by
          have hsub : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) 1 :=
            ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))).congr_deriv (by ring)
          have hc := (hsub.const_cpow (Or.inl hNne)).neg
          refine hc.congr_deriv ?_
          rw [Complex.ofReal_log hNpos.le]; simp
        have h2 := hasDerivAt_iff_tendsto_slope.mp hd
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [slope_def_field, sub_self, Complex.cpow_zero, sub_neg_eq_add]
        ring
  obtain ⟨E₁, hE₁_zero, hE₁_deriv⟩ := exists_holomorphic_antideriv_on_convex isOpen_univ convex_univ
    (Set.mem_univ (2 : ℂ)) hh_diff.differentiableOn
  let J : ℂ → ℂ := fun s => ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (Real.log t : ℂ)
  let E : ℂ → ℂ := fun s => (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) + J 2 + E₁ s
  have hE_diff : Differentiable ℂ E := fun s =>
    (((differentiableAt_const _).mul ((differentiableAt_const _).cpow differentiableAt_id.neg
      (Or.inl (by simp [hNpos])))).add (differentiableAt_const _)).add (hE₁_deriv s (Set.mem_univ s)).differentiableAt
  refine ⟨E, hE_diff, fun s hs => ?_⟩
  rw [integral_Ioi_logIntegral_eq hN hs]
  have hQ_eq : (s - 1) * Complex.exp (J s - (J 2 + E₁ s)) = 1 := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have hconv : Convex ℝ {z : ℂ | 1 < z.re} := convex_halfSpace_re_gt 1
    have hQd : ∀ z ∈ {w : ℂ | 1 < w.re}, HasDerivAt (fun w : ℂ => (w - 1) * Complex.exp (J w - (J 2 + E₁ w))) 0 z := by
      intro z hz
      have hz1 : z ≠ 1 := fun heq => by rw [heq] at hz; simp at hz
      have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hJd : HasDerivAt J (-(N : ℂ) ^ (1 - z) / (z - 1)) z := hasDerivAt_integral_cpow_div_log hN hz
      have hEd : HasDerivAt (fun w => J 2 + E₁ w) (h z) z := (hE₁_deriv z (Set.mem_univ z)).const_add (J 2)
      have hexp_d := (hJd.sub hEd).cexp
      have hmul := ((hasDerivAt_id z).sub_const 1).mul hexp_d
      refine hmul.congr_deriv ?_
      have hhz : h z = (1 - (N : ℂ) ^ (1 - z)) / (z - 1) := by simp [h, hz1]
      rw [hhz]; dsimp only [id_eq]; field_simp [hzsub]; ring
    have hconst := hconv.is_const_of_fderivWithin_eq_zero
      (f := fun w : ℂ => (w - 1) * Complex.exp (J w - (J 2 + E₁ w)))
      (fun w hw => (hQd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen hopen hw, (hQd w hw).hasFDerivAt.fderiv]; simp)
      hs (by simp : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})
    rw [hconst, hE₁_zero]
    simp; norm_num
  have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hJexp : Complex.exp (J s) = (s - 1)⁻¹ * Complex.exp (J 2 + E₁ s) := by
    have h1 : Complex.exp (J s) = Complex.exp (J s - (J 2 + E₁ s)) * Complex.exp (J 2 + E₁ s) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (J s - (J 2 + E₁ s)) = (s - 1)⁻¹ :=
      eq_inv_of_mul_eq_one_right hQ_eq
    rw [h1, h2]
  dsimp only [E, J] at hJexp ⊢
  rw [Complex.exp_add, hJexp, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  ring

/- ### Section 4: Completed zeta `xiZeta`, Schwarz reflection, positivity, and Euler-Maclaurin bound -/

noncomputable def xiZeta (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

lemma xiZeta_differentiable : Differentiable ℂ xiZeta :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add
    (differentiable_const 1)

lemma xiZeta_functional_eq (s : ℂ) : xiZeta (1 - s) = xiZeta s := by
  unfold xiZeta
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma xiZeta_eq_mul_zetaReg_mul_gammaℝ {s : ℂ} (hs : 0 < s.re) :
    xiZeta s = s * zetaReg s * Complex.Gammaℝ s := by
  by_cases hs1 : s = 1
  · subst hs1
    simp [xiZeta, zetaReg_one, Complex.Gammaℝ_one]
  · have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hGne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
    rw [zetaReg_of_ne_one hs1, riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
    unfold xiZeta
    field_simp [hs0, h1s, hGne]
    ring

lemma differentiableAt_conj_comp {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ z)) :
    DifferentiableAt ℂ (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) z := by
  have hc : HasDerivAt f (deriv f (starRingEnd ℂ z)) (starRingEnd ℂ z) := hf.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hc
  refine HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv f (starRingEnd ℂ z))) ?_
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hconj0 : Tendsto (starRingEnd ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by
        simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ht)
  have h1 := hc.comp hconj0
  refine ((Complex.continuous_conj.tendsto _).comp h1).congr fun t => ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    Complex.conj_conj]

lemma zetaReg_conj (s : ℂ) : zetaReg (starRingEnd ℂ s) = starRingEnd ℂ (zetaReg s) := by
  by_cases hs1 : s = 1
  · subst hs1; simp [zetaReg_one]
  · have hcs1 : starRingEnd ℂ s ≠ 1 := fun h => hs1 (by simpa using congrArg (starRingEnd ℂ) h)
    rw [zetaReg_of_ne_one hcs1, zetaReg_of_ne_one hs1, riemannZeta_conj]
    simp

lemma Gammaℝ_conj {s : ℂ} (hs : 0 < s.re) :
    Complex.Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Complex.Gammaℝ s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
  congr 1
  · have hpi_arg : (Real.pi : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne
    have h1 := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) hpi_arg
    simpa [Complex.conj_ofReal, map_div₀, map_neg, map_ofNat] using h1
  · have h2 := Complex.Gamma_conj (s / 2)
    simpa [map_div₀, map_ofNat] using h2

lemma xiZeta_conj (s : ℂ) : xiZeta (starRingEnd ℂ s) = starRingEnd ℂ (xiZeta s) := by
  have hdiff : Differentiable ℂ (fun w => starRingEnd ℂ (xiZeta (starRingEnd ℂ w))) := fun w =>
    differentiableAt_conj_comp (xiZeta_differentiable _)
  have han1 : AnalyticOnNhd ℂ (fun w => starRingEnd ℂ (xiZeta (starRingEnd ℂ w))) Set.univ :=
    hdiff.differentiableOn.analyticOnNhd isOpen_univ
  have han2 : AnalyticOnNhd ℂ xiZeta Set.univ :=
    xiZeta_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hev : (fun w => starRingEnd ℂ (xiZeta (starRingEnd ℂ w))) =ᶠ[𝓝 (2 : ℂ)] xiZeta := by
    refine Filter.eventually_of_mem
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (0 : ℝ) < (2 : ℂ).re)) ?_
    intro w hw
    dsimp only
    have hcw : 0 < (starRingEnd ℂ w).re := by simpa using hw
    rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ hcw, xiZeta_eq_mul_zetaReg_mul_gammaℝ hw,
      zetaReg_conj, Gammaℝ_conj hw]
    simp
  have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ (Set.mem_univ 2) hev
    (Set.mem_univ s)
  have h1 := congrArg (starRingEnd ℂ) heq
  simpa using h1

lemma zetaReg_real_pos {σ : ℝ} (hσ : 0 < σ) :
    ∃ r : ℝ, 0 < r ∧ zetaReg (σ : ℂ) = (r : ℂ) ∧ (1 < σ → σ - 1 ≤ r) := by
  have hreal : (zetaReg (σ : ℂ)).im = 0 := by
    have h := zetaReg_conj (σ : ℂ)
    rw [Complex.conj_ofReal] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  have hcast : zetaReg (σ : ℂ) = ((zetaReg (σ : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simp [hreal])
  rcases lt_trichotomy σ 1 with hlt | rfl | hgt
  · -- 0 < σ < 1: continuous nonvanishing real function on [σ, 1] with value 1 at 1 ⇒ positive at σ
    have hcont : ContinuousOn (fun x : ℝ => (zetaReg (x : ℂ)).re) (Set.Icc σ 1) :=
      (Complex.continuous_re.comp (zetaReg_differentiable.continuous.comp Complex.continuous_ofReal)).continuousOn
    have hpos : 0 < (zetaReg (σ : ℂ)).re := by
      by_contra! hle
      have h1val : (zetaReg ((1 : ℝ) : ℂ)).re = 1 := by simp [zetaReg_one]
      have h0mem : (0 : ℝ) ∈ Set.Icc (zetaReg (σ : ℂ)).re (zetaReg ((1 : ℝ) : ℂ)).re :=
        ⟨hle, by linarith⟩
      obtain ⟨c, hc, hczero⟩ := intermediate_value_Icc hlt.le hcont h0mem
      have hcpos : 0 < c := lt_of_lt_of_le hσ hc.1
      have hcim : (zetaReg (c : ℂ)).im = 0 := by
        have h := zetaReg_conj (c : ℂ)
        rw [Complex.conj_ofReal] at h
        have him := congrArg Complex.im h
        simp only [Complex.conj_im] at him
        linarith
      exact zetaReg_real_ne_zero hcpos (Complex.ext (by simpa using hczero) (by simpa using hcim))
    exact ⟨(zetaReg (σ : ℂ)).re, hpos, hcast, fun h => by linarith⟩
  · -- σ = 1
    exact ⟨1, zero_lt_one, by simp [zetaReg_one], fun h => by linarith⟩
  · -- 1 < σ
    have hσ_ne1 : (σ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hζ_eq := zeta_eq_tsum_one_div_nat_cpow (by simpa using hgt : 1 < (σ : ℂ).re)
    have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hgt
    have hζ_real : riemannZeta (σ : ℂ) = ((∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) := by
      rw [hζ_eq, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      rw [one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_inv]
    have hge1 : 1 ≤ ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ := by
      have h1 := hsumm.le_tsum 1 fun n _ => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
      simpa using h1
    refine ⟨(σ - 1) * ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹, by nlinarith, ?_, fun _ => by nlinarith⟩
    rw [zetaReg_of_ne_one hσ_ne1, hζ_real]
    push_cast; ring

/-- Euler-Maclaurin identity: `zetaReg s = s - s * (s - 1) * ∫_1^∞ (t - ⌊t⌋) * t^(-s-1) dt` for `0 < s.re`. -/
lemma zetaReg_euler_maclaurin {s : ℂ} (hs : 0 < s.re) :
    zetaReg s = s - s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ),
      (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  let F : ℂ → ℂ := fun z => z - z * (z - 1) * ∫ t in Set.Ioi (1 : ℝ),
    (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
  have hmeas_fl : Measurable (fun t : ℝ => (⌊t⌋₊ : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp Nat.measurable_floor
  have hmeas_frac : Measurable (fun t : ℝ => t - (⌊t⌋₊ : ℝ)) :=
    measurable_id.sub hmeas_fl
  have hfrac_bdd : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - (⌊t⌋₊ : ℝ) ∧ t - (⌊t⌋₊ : ℝ) ≤ 1 := fun t ht =>
    ⟨sub_nonneg.mpr (Nat.floor_le ht), by linarith [Nat.lt_floor_add_one t]⟩
  have hcpow_meas : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(z + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := fun z =>
    ContinuousOn.aestronglyMeasurable
      (fun t ht => (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (by linarith [Set.mem_Ioi.mp ht]))).continuousWithinAt)
      measurableSet_Ioi
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    intro s0 hs0
    have hs0' : 0 < s0.re := hs0
    set δ := s0.re / 2 with hδ_def
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hint_diff : DifferentiableAt ℂ (fun z : ℂ => ∫ t in Set.Ioi (1 : ℝ),
        (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))) s0 := by
      let G : ℂ → ℝ → ℂ := fun z t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))
      let G' : ℂ → ℝ → ℂ := fun z t =>
        -(((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(z + 1)))
      have hG_meas : ∀ z : ℂ, AEStronglyMeasurable (G z) (volume.restrict (Set.Ioi (1 : ℝ))) := fun z =>
        ((Complex.continuous_ofReal.measurable.comp hmeas_frac).aestronglyMeasurable).mul (hcpow_meas z)
      have hG'_meas : AEStronglyMeasurable (G' s0) (volume.restrict (Set.Ioi (1 : ℝ))) :=
        (((Complex.continuous_ofReal.measurable.comp hmeas_frac).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable).mul
          (hcpow_meas s0)).neg
      have hG_int : IntegrableOn (G s0) (Set.Ioi (1 : ℝ)) := by
        refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(s0.re + 1) < -1) zero_lt_one).mono' (hG_meas s0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := zero_lt_one.trans ht
        have hb := hfrac_bdd t htpos.le
        dsimp [G]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1,
          Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg htpos.le _) hb.2
      have hdom : IntegrableOn (fun t : ℝ => (2 / δ) * t ^ (-(1 + δ / 2))) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (2 / δ)
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
        (bound := fun t => (2 / δ) * t ^ (-(1 + δ / 2)))
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        (Eventually.of_forall hG_meas) hG_int hG'_meas
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
          have ht1 : 1 < t := ht
          have htpos : 0 < t := zero_lt_one.trans ht1
          have hb := hfrac_bdd t htpos.le
          have hzre : δ ≤ z.re := by
            have h1 := Complex.abs_re_le_norm (z - s0)
            rw [Complex.sub_re] at h1
            have h2 : ‖z - s0‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1, hδ_def]
          have hlog_le : Real.log t ≤ (2 / δ) * t ^ (δ / 2) := by
            have h1 := Real.add_one_le_exp ((δ / 2) * Real.log t)
            have h2 : Real.exp ((δ / 2) * Real.log t) = t ^ (δ / 2) := by
              rw [Real.rpow_def_of_pos htpos, mul_comm]
            have h3 : (δ / 2) * Real.log t ≤ t ^ (δ / 2) := by linarith
            have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / δ)
            have hsimp : (2 / δ) * ((δ / 2) * Real.log t) = Real.log t := by field_simp [hδ.ne']
            linarith
          dsimp [G']
          rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1,
            Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1.le),
            Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
          calc (t - ↑⌊t⌋₊) * Real.log t * t ^ (-(z.re + 1))
              ≤ 1 * ((2 / δ) * t ^ (δ / 2)) * t ^ (-(δ + 1)) := by
                refine mul_le_mul (mul_le_mul hb.2 hlog_le (Real.log_nonneg ht1.le) zero_le_one)
                  (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
                  (Real.rpow_nonneg htpos.le _) (by positivity)
            _ = (2 / δ) * (t ^ (δ / 2) * t ^ (-(δ + 1))) := by ring
            _ = (2 / δ) * t ^ (-(1 + δ / 2)) := by rw [← Real.rpow_add htpos]; congr 2; ring)
        hdom
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
          have htpos : 0 < t := zero_lt_one.trans ht
          dsimp [G, G']
          have h1 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-(w + 1)))
              ((t : ℂ) ^ (-(z + 1)) * Complex.log (t : ℂ) * (-1)) z :=
            ((hasDerivAt_id z).add_const 1).neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr htpos.ne'))
          have h2 := h1.const_mul ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)
          refine h2.congr_deriv ?_
          rw [← Complex.ofReal_log htpos.le]; ring)).2.differentiableAt
    exact (differentiableAt_id.sub ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hint_diff)).differentiableWithinAt
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → zetaReg z = F z := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; linarith
    have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hint_t : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi (1 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z)) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_cpow_of_lt (by simpa using (by linarith : -z.re < -1)) zero_lt_one
      refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have htpos : 0 < t := zero_lt_one.trans ht
      calc (t : ℂ) ^ (-z) = (t : ℂ) ^ (1 + -(z + 1)) := by congr 1; ring
        _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(z + 1)) := Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr htpos.ne')
        _ = (t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by rw [Complex.cpow_one]
    have hint_fl : IntegrableOn (fun t : ℝ => ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi (1 : ℝ)) := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) zero_lt_one).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp hmeas_fl).aestronglyMeasurable).mul (hcpow_meas z)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
          Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
        calc (⌊t⌋₊ : ℝ) * t ^ (-(z.re + 1))
            ≤ t * t ^ (-(z.re + 1)) := mul_le_mul_of_nonneg_right (Nat.floor_le htpos.le) (Real.rpow_nonneg htpos.le _)
          _ = t ^ (1 : ℝ) * t ^ (-(z.re + 1)) := by rw [Real.rpow_one]
          _ = t ^ (-z.re) := by rw [← Real.rpow_add htpos]; congr 1; ring
    have hInt_t : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = (z - 1)⁻¹ := by
      have h1 : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(z + 1)) =
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-z) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have htpos : 0 < t := zero_lt_one.trans ht
        calc (t : ℂ) * (t : ℂ) ^ (-(z + 1))
            = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(z + 1)) := by rw [Complex.cpow_one]
          _ = (t : ℂ) ^ (1 + -(z + 1)) := (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr htpos.ne')).symm
          _ = (t : ℂ) ^ (-z) := by congr 1; ring
      rw [h1, integral_Ioi_cpow_of_lt (by simpa using (by linarith : -z.re < -1)) zero_lt_one]
      simp only [Complex.ofReal_one, Complex.one_cpow]
      have : -z + 1 = -(z - 1) := by ring
      rw [this]; field_simp [hzsub]
    have hInt_fl : ∫ t in Set.Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) = riemannZeta z / z := by
      have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
        intro i j hij
        change Disjoint _ _
        rw [Set.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ j + 1)
          linarith [hxi.2, hxj.1]
        · have : ((j + 2 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ i + 1)
          linarith [hxj.2, hxi.1]
      have hunion : (⋃ n : ℕ, Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) = Set.Ioi (1 : ℝ) := by
        ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro ⟨n, h1, _⟩; linarith [show (1 : ℝ) ≤ (n + 1 : ℕ) by exact_mod_cast Nat.succ_pos n]
        · intro ht
          by_cases hfl : (⌊t⌋₊ : ℝ) = t
          · refine ⟨⌊t⌋₊ - 2, ?_, ?_⟩
            · have h2 : 2 ≤ ⌊t⌋₊ := by
                have : (1 : ℝ) < (⌊t⌋₊ : ℝ) := by linarith
                have : 1 < ⌊t⌋₊ := by exact_mod_cast this
                omega
              have : ((⌊t⌋₊ - 2 + 1 : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) - 1 := by
                rw [show ⌊t⌋₊ - 2 + 1 = ⌊t⌋₊ - 1 by omega, Nat.cast_sub (by omega)]; simp
              linarith
            · have h2 : 2 ≤ ⌊t⌋₊ := by
                have : (1 : ℝ) < (⌊t⌋₊ : ℝ) := by linarith
                have : 1 < ⌊t⌋₊ := by exact_mod_cast this
                omega
              rw [show ⌊t⌋₊ - 2 + 2 = ⌊t⌋₊ by omega]; linarith
          · refine ⟨⌊t⌋₊ - 1, ?_, ?_⟩
            · have h1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith)
              rw [show ⌊t⌋₊ - 1 + 1 = ⌊t⌋₊ by omega]
              exact lt_of_le_of_ne (Nat.floor_le (by linarith)) hfl
            · have h1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith)
              rw [show ⌊t⌋₊ - 1 + 2 = ⌊t⌋₊ + 1 by omega]; push_cast
              exact (Nat.lt_floor_add_one t).le
      rw [← hunion, integral_iUnion (fun _ => measurableSet_Ioc) hdisj (hunion.symm ▸ hint_fl)]
      have hterm : ∀ n : ℕ, ∫ t in Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
          ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) =
          ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)) / z) := fun n => by
        have hstep : ∫ t in Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
            ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) =
            ∫ t in Set.Ioo ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
            ((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
          rw [integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hfl : ⌊t⌋₊ = n + 1 := Nat.floor_eq_iff (lt_trans (by positivity) ht.1).le |>.mpr
            ⟨ht.1.le, by exact_mod_cast ht.2⟩
          rw [hfl]; simp
        rw [hstep, ← integral_Ioc_eq_integral_Ioo, integral_const_mul,
          ← intervalIntegral.integral_of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2))]
        congr 1
        have hint_pow : ∀ t ∈ Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
            HasDerivAt (fun u : ℝ => -(u : ℂ) ^ (-z) / z) ((t : ℂ) ^ (-(z + 1))) t := fun t ht => by
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2))] at ht
          have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          have hd : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-z)) ((-z) * (t : ℂ) ^ (-z - 1) * 1) t :=
            ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [htpos]))).comp_ofReal
          refine (hd.neg.div_const z).congr_deriv ?_
          have hexp : -z - 1 = -(z + 1) := by ring
          rw [hexp]; field_simp [hz0]
        have hcont_pow : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-(z + 1))) volume
            ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable fun t ht => ?_
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2))] at ht
          have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr htpos.ne')).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hint_pow hcont_pow]
        simp only [Complex.ofReal_natCast]
        ring
      simp_rw [hterm]
      -- Telescoping sum ∑_{n=0}^∞ (n+1) * ((n+1)^(-z) - (n+2)^(-z)) = ∑_{n=1}^∞ n^(-z) = ζ(z)
      have hsumm_z : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-z)) := by
        refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-z.re))
          ((Real.summable_nat_rpow.mpr (by linarith : -z.re < -1)).comp_injective Nat.succ_injective)
          fun n => by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
      have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
          ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)) / z))
          atTop (𝓝 (riemannZeta z / z)) := by
        have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N,
            ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)) / z) =
            ((∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-z)) -
              (N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-z)) / z := fun N => by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
            push_cast; field_simp [hz0]; ring
        simp_rw [hpart]
        have hsum_lim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-z))
            atTop (𝓝 (riemannZeta z)) := by
          have h1 := hsumm_z.hasSum.tendsto_sum_nat
          have h2 : ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-z) = riemannZeta z := by
            rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
            refine tsum_congr fun n => ?_
            rw [Complex.cpow_neg, one_div]; push_cast; rfl
          rwa [h2] at h1
        have hbd_lim : Tendsto (fun N : ℕ => (N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-z)) atTop (𝓝 0) := by
          refine squeeze_zero_norm (a := fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - z.re)) (fun N => ?_) ?_
          · rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
            calc (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-z.re)
                ≤ ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-z.re) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) (Real.rpow_nonneg (by positivity) _)
              _ = ((N + 1 : ℕ) : ℝ) ^ (1 - z.re) := by
                  rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
          · have h1 : Tendsto (fun x : ℝ => x ^ (-(z.re - 1))) atTop (𝓝 0) :=
              tendsto_rpow_neg_atTop (by linarith)
            have h2 := h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
            refine h2.congr fun N => ?_
            simp only [Function.comp_apply]; congr 1; ring
        simpa using (hsum_lim.sub hbd_lim).div_const z
      have hsumm_term : Summable (fun n : ℕ =>
          ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)) / z)) := by
        have := (hunion.symm ▸ hint_fl)
        have h1 := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj this
        simpa only [hterm] using h1.summable
      exact tendsto_nhds_unique hsumm_term.hasSum.tendsto_sum_nat hlim
    have hsub_int : ∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) =
        (z - 1)⁻¹ - riemannZeta z / z := by
      have hfun : (fun t : ℝ => (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))) =
          (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(z + 1)) - ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
        ext t; push_cast; ring
      rw [hfun, integral_sub hint_t hint_fl, hInt_t, hInt_fl]
    dsimp [F]
    rw [hsub_int, zetaReg_of_ne_one hz1]
    field_simp [hz0, hzsub]
    ring
  have hopen : IsOpen {z : ℂ | 0 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hev : zetaReg =ᶠ[𝓝 (2 : ℂ)] F := by
    filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact heq_gt1 z hz
  exact (zetaReg_differentiable.differentiableOn.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hF_diff.analyticOnNhd hopen) hconn (by simp : (0 : ℝ) < (2 : ℂ).re) hev hs

lemma norm_zetaReg_le_of_half_le_re :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → ‖zetaReg s‖ ≤ C * (1 + ‖s‖) ^ 2 := by
  refine ⟨4, by norm_num, fun s hs => ?_⟩
  rw [zetaReg_euler_maclaurin (by linarith)]
  have hint_norm : ‖∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ ≤ 2 := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    calc ‖∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖
        ≤ ∫ t in Set.Ioi (1 : ℝ), ‖(((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) := by
          refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun t ht => ?_
          · refine hdom.mono' ?_ ?_
            · have hmeas_fl : Measurable (fun t : ℝ => (⌊t⌋₊ : ℝ)) :=
                (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp Nat.measurable_floor
              exact (((Complex.continuous_ofReal.measurable.comp (measurable_id.sub hmeas_fl)).aestronglyMeasurable).mul
                (ContinuousOn.aestronglyMeasurable
                  (fun t ht => (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (by linarith [Set.mem_Ioi.mp ht]))).continuousWithinAt)
                  measurableSet_Ioi)).norm
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              have ht1 : 1 < t := ht
              have htpos : 0 < t := zero_lt_one.trans ht1
              rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le htpos.le)),
                Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
              have hb : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
              calc (t - ↑⌊t⌋₊) * t ^ (-(s.re + 1))
                  ≤ 1 * t ^ (-(3 / 2 : ℝ)) :=
                    mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
                      (Real.rpow_nonneg htpos.le _) zero_le_one
                _ = t ^ (-(3 / 2 : ℝ)) := one_mul _
          · have ht1 : 1 < t := ht
            have htpos : 0 < t := zero_lt_one.trans ht1
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le htpos.le)),
              Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
            have hb : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
            calc (t - ↑⌊t⌋₊) * t ^ (-(s.re + 1))
                ≤ 1 * t ^ (-(3 / 2 : ℝ)) :=
                  mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
                    (Real.rpow_nonneg htpos.le _) zero_le_one
              _ = t ^ (-(3 / 2 : ℝ)) := one_mul _
      _ = 2 := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
          norm_num
  have hs1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le s 1
      _ = 1 + ‖s‖ := by simp [add_comm]
  calc ‖s - s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖
      ≤ ‖s‖ + ‖s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ :=
        norm_sub_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * (1 + ‖s‖) * 2 := by
        gcongr
    _ ≤ 4 * (1 + ‖s‖) ^ 2 := by
        nlinarith [norm_nonneg s]

lemma xiZeta_real_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    Real.pi ^ (-(2 * m + 1 : ℤ)) * (m : ℝ) ^ m ≤ ‖xiZeta ((4 * m + 2 : ℕ) : ℂ)‖ := by
  have hsre : (0 : ℝ) < ((4 * m + 2 : ℕ) : ℂ).re := by simp; positivity
  rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ hsre, Complex.Gammaℝ_def, norm_mul, norm_mul, norm_mul]
  obtain ⟨r, hrpos, hreq, hrge⟩ := zetaReg_real_pos (σ := (4 * m + 2 : ℕ)) (by positivity)
  have h1 : (1 : ℝ) ≤ ‖((4 * m + 2 : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast (by omega : 1 ≤ 4 * m + 2)
  have h2 : (1 : ℝ) ≤ ‖zetaReg ((4 * m + 2 : ℕ) : ℂ)‖ := by
    have hreq' : zetaReg ((4 * m + 2 : ℕ) : ℂ) = (r : ℂ) := by simpa using hreq
    rw [hreq', Complex.norm_real, Real.norm_of_nonneg hrpos.le]
    have hgt1 : (1 : ℝ) < ((4 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 4 * m + 2)
    have hge := hrge hgt1
    have : (2 : ℝ) ≤ ((4 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 4 * m + 2)
    linarith
  have hpi : ‖(Real.pi : ℂ) ^ (-(((4 * m + 2 : ℕ) : ℂ)) / 2)‖ = Real.pi ^ (-(2 * m + 1 : ℤ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hexp : (-(((4 * m + 2 : ℕ) : ℂ)) / 2).re = ((-(2 * m + 1 : ℤ) : ℤ) : ℝ) := by
      simp only [div_ofNat_re, neg_re, natCast_re]
      push_cast; ring
    rw [hexp, Real.rpow_intCast]
  have hgam : ‖Complex.Gamma (((4 * m + 2 : ℕ) : ℂ) / 2)‖ = ((2 * m)! : ℝ) := by
    have hdiv : (((4 * m + 2 : ℕ) : ℂ) / 2) = (((2 * m : ℕ) : ℂ) + 1) := by
      push_cast; ring
    rw [hdiv, Complex.Gamma_nat_eq_factorial, Complex.norm_natCast]
  have hfac : (m : ℝ) ^ m ≤ ((2 * m)! : ℝ) := by
    have hnat : m ^ m ≤ (2 * m)! := by
      have hprod : m ^ m = ∏ _k ∈ Finset.range m, m := by simp
      have hle : ∏ k ∈ Finset.range m, m ≤ ∏ k ∈ Finset.range m, (m + 1 + k) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun k _ => by omega)
      have hfac_eq : (2 * m)! = m ! * ∏ k ∈ Finset.range m, (m + 1 + k) := by
        have hgen : ∀ j : ℕ, (m + j)! = m ! * ∏ k ∈ Finset.range j, (m + 1 + k) := fun j => by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [show m + (j + 1) = (m + j) + 1 by omega, Nat.factorial_succ, ih,
              Finset.prod_range_succ]
            ring
        simpa [two_mul] using hgen m
      rw [hprod, hfac_eq]
      exact le_trans hle (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m))
    exact_mod_cast hnat
  rw [hpi, hgam]
  have h12 : (1 : ℝ) ≤ ‖((4 * m + 2 : ℕ) : ℂ)‖ * ‖zetaReg ((4 * m + 2 : ℕ) : ℂ)‖ := by nlinarith
  have hpi_nn : 0 ≤ Real.pi ^ (-(2 * m + 1 : ℤ)) := zpow_nonneg Real.pi_pos.le _
  calc Real.pi ^ (-(2 * m + 1 : ℤ)) * (m : ℝ) ^ m
      ≤ 1 * (Real.pi ^ (-(2 * m + 1 : ℤ)) * ((2 * m)! : ℝ)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hfac hpi_nn
    _ ≤ (‖((4 * m + 2 : ℕ) : ℂ)‖ * ‖zetaReg ((4 * m + 2 : ℕ) : ℂ)‖) *
          (Real.pi ^ (-(2 * m + 1 : ℤ)) * ((2 * m)! : ℝ)) :=
        mul_le_mul_of_nonneg_right h12 (by positivity)


noncomputable def HfunUpper (B0 : ℝ) (t : ℝ) : ℝ :=
  B0 * Real.sqrt t - (piWeight t - Real.logIntegral t)

lemma aestronglyMeasurable_HfunUpper (B0 : ℝ) {N : ℕ} (hN : 3 ≤ N) :
    AEStronglyMeasurable (HfunUpper B0) (volume.restrict (Set.Ioi (N : ℝ))) := by
  have hsub : Set.Ioi (N : ℝ) ⊆ Set.Ioi (1 : ℝ) :=
    Set.Ioi_subset_Ioi (by exact_mod_cast (by omega : 1 ≤ N))
  have hli : AEStronglyMeasurable Real.logIntegral (volume.restrict (Set.Ioi (N : ℝ))) :=
    (continuousOn_logIntegral_Ioi.mono hsub).aestronglyMeasurable measurableSet_Ioi
  have hsq : AEStronglyMeasurable (fun t : ℝ => B0 * Real.sqrt t) (volume.restrict (Set.Ioi (N : ℝ))) :=
    (continuous_const.mul Real.continuous_sqrt).aestronglyMeasurable
  exact hsq.sub (measurable_piWeight.aestronglyMeasurable.sub hli)

lemma abs_HfunUpper_le {B0 : ℝ} (hB0 : 1 ≤ B0) {t : ℝ} (ht : 2 ≤ t) :
    |HfunUpper B0 t| ≤ (B0 + |Real.logIntegralTwo| + 3) * t := by
  have h1 := abs_piWeight_le (by linarith : 0 ≤ t)
  have h2 := abs_logIntegral_le ht
  have hsq : Real.sqrt t ≤ t := by
    have : Real.sqrt t ≤ Real.sqrt (t * t) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_mul_self (by linarith)] at this
  have hsq_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  dsimp [HfunUpper]
  calc |B0 * Real.sqrt t - (piWeight t - Real.logIntegral t)|
      ≤ |B0 * Real.sqrt t| + |piWeight t - Real.logIntegral t| := abs_sub _ _
    _ ≤ B0 * Real.sqrt t + (|piWeight t| + |Real.logIntegral t|) := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) hsq_nn)]
        gcongr; exact abs_sub _ _
    _ ≤ B0 * t + (t + (|Real.logIntegralTwo| + 2) * t) := by
        have : B0 * Real.sqrt t ≤ B0 * t := mul_le_mul_of_nonneg_left hsq (by linarith)
        linarith
    _ = (B0 + |Real.logIntegralTwo| + 3) * t := by ring

noncomputable def gDerivUpper (B0 : ℝ) (N : ℕ) (k : ℕ) (s : ℂ) : ℂ :=
  (-1 : ℂ) ^ k * ∫ t in Set.Ioi (N : ℝ),
    (HfunUpper B0 t : ℂ) * ((Real.log t : ℂ) ^ k) * (t : ℂ) ^ (-(s + 1))

lemma integrableOn_HfunUpper_log_pow {B0 : ℝ} (hB0 : 1 ≤ B0) {N : ℕ} (hN : 3 ≤ N) (k : ℕ)
    {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => |HfunUpper B0 t| * (Real.log t) ^ k * t ^ (-(σ + 1)))
      (Set.Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  set δ := (σ - 1) / 2
  have hδ : 0 < δ := by positivity
  have hmeas : AEStronglyMeasurable (fun t : ℝ => |HfunUpper B0 t| * (Real.log t) ^ k * t ^ (-(σ + 1)))
      (volume.restrict (Set.Ioi (N : ℝ))) :=
    ((continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_HfunUpper B0 hN)).mul
      (Real.measurable_log.pow_const k).aestronglyMeasurable).mul
      (measurable_id.pow_const _).aestronglyMeasurable
  let C : ℝ := (B0 + |Real.logIntegralTwo| + 3) * ((k : ℝ) / δ) ^ k
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-(1 + δ))) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hNpos).const_mul C
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := le_trans hN2 ht.le
  have ht1 : 1 < t := by linarith
  have htpos : 0 < t := zero_lt_one.trans ht1
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
  have hpow_le : (Real.log t) ^ k ≤ ((k : ℝ) / δ) ^ k * t ^ δ := by
    by_cases hk0 : k = 0
    · subst hk0; simp [Real.one_le_rpow ht1.le hδ.le]
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have h2 : Real.log t ≤ ((k : ℝ) / δ) * t ^ (δ / (k : ℝ)) := by
        have h1 := Real.add_one_le_exp ((δ / (k : ℝ)) * Real.log t)
        have hexp : Real.exp ((δ / (k : ℝ)) * Real.log t) = t ^ (δ / (k : ℝ)) := by
          rw [Real.rpow_def_of_pos htpos, mul_comm]
        have h3 : (δ / (k : ℝ)) * Real.log t ≤ t ^ (δ / (k : ℝ)) := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (k : ℝ) / δ)
        have hsimp : ((k : ℝ) / δ) * ((δ / (k : ℝ)) * Real.log t) = Real.log t := by
          field_simp [hδ.ne', hkpos.ne']
        linarith
      calc (Real.log t) ^ k
          ≤ (((k : ℝ) / δ) * t ^ (δ / (k : ℝ))) ^ k := pow_le_pow_left₀ hlog_nn h2 k
        _ = ((k : ℝ) / δ) ^ k * (t ^ (δ / (k : ℝ))) ^ k := mul_pow _ _ _
        _ = ((k : ℝ) / δ) ^ k * t ^ δ := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
            congr 1; field_simp [hkpos.ne']
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hlog_nn k)) (Real.rpow_nonneg htpos.le _))]
  calc |HfunUpper B0 t| * (Real.log t) ^ k * t ^ (-(σ + 1))
      ≤ ((B0 + |Real.logIntegralTwo| + 3) * t) * (((k : ℝ) / δ) ^ k * t ^ δ) * t ^ (-(σ + 1)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul (abs_HfunUpper_le hB0 ht2) hpow_le (pow_nonneg hlog_nn k) (by positivity))
          (Real.rpow_nonneg htpos.le _)
    _ = C * (t ^ (1 : ℝ) * t ^ δ * t ^ (-(σ + 1))) := by dsimp [C]; rw [Real.rpow_one]; ring
    _ = C * t ^ (-(1 + δ)) := by
        congr 1; rw [← Real.rpow_add htpos, ← Real.rpow_add htpos]
        congr 1; dsimp [δ]; ring

lemma hasDerivAt_gDerivUpper {B0 : ℝ} (hB0 : 1 ≤ B0) {N : ℕ} (hN : 3 ≤ N) (k : ℕ)
    {s₀ : ℂ} (hs₀ : 1 < s₀.re) :
    HasDerivAt (gDerivUpper B0 N k) (gDerivUpper B0 N (k + 1) s₀) s₀ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set δ := (s₀.re - 1) / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t => (HfunUpper B0 t : ℂ) * ((Real.log t : ℂ) ^ k) * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    -((HfunUpper B0 t : ℂ) * ((Real.log t : ℂ) ^ (k + 1)) * (t : ℂ) ^ (-(s + 1)))
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s =>
    (((Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_HfunUpper B0 hN)).mul
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).pow_const k).aestronglyMeasurable).mul
      (ContinuousOn.aestronglyMeasurable
        (fun t ht => (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (lt_trans hNpos ht)))).continuousWithinAt)
        measurableSet_Ioi))
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ :=
    ((((Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_HfunUpper B0 hN)).mul
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).pow_const (k + 1)).aestronglyMeasurable).mul
      (ContinuousOn.aestronglyMeasurable
        (fun t ht => (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (lt_trans hNpos ht)))).continuousWithinAt)
        measurableSet_Ioi))).neg
  have hF_int : Integrable (F s₀) μ := by
    refine (integrableOn_HfunUpper_log_pow hB0 hN k hs₀).mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans hNpos ht
    have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ N by omega)) ht
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
  have hbound_int : Integrable (fun t : ℝ => |HfunUpper B0 t| * (Real.log t) ^ (k + 1) * t ^ (-(1 + δ + 1))) μ :=
    integrableOn_HfunUpper_log_pow hB0 hN (k + 1) (by linarith)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun t => |HfunUpper B0 t| * (Real.log t) ^ (k + 1) * t ^ (-(1 + δ + 1)))
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have htpos : 0 < t := lt_trans hNpos ht
      have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ N by omega)) ht
      have hsre : 1 + δ ≤ s.re := by
        have h1 := Complex.abs_re_le_norm (s - s₀)
        simp only [Complex.sub_re] at h1
        have h2 : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1, hδ_def]
      dsimp [F']
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1.le),
        Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)) (by positivity))
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have htpos : 0 < t := lt_trans hNpos ht
      dsimp [F, F']
      have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-(z + 1)))
          ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) s :=
        ((hasDerivAt_id s).add_const 1).neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr htpos.ne'))
      have h2 := h1.const_mul ((HfunUpper B0 t : ℂ) * ((Real.log t : ℂ) ^ k))
      refine h2.congr_deriv ?_
      rw [← Complex.ofReal_log htpos.le, pow_succ]; ring)).2
  have hmul := hdiff.const_mul ((-1 : ℂ) ^ k)
  refine hmul.congr_deriv ?_
  dsimp [gDerivUpper, F']
  rw [integral_neg, pow_succ]; ring

lemma iteratedDeriv_gDerivUpper_zero {B0 : ℝ} (hB0 : 1 ≤ B0) {N : ℕ} (hN : 3 ≤ N) (k : ℕ) :
    ∀ s : ℂ, 1 < s.re → iteratedDeriv k (gDerivUpper B0 N 0) s = gDerivUpper B0 N k s := by
  induction k with
  | zero => intro s _; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (gDerivUpper B0 N 0) =ᶠ[𝓝 s] gDerivUpper B0 N k :=
      Filter.eventually_of_mem ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs) ih
    rw [hev.deriv_eq]
    exact (hasDerivAt_gDerivUpper hB0 hN k hs).deriv

lemma differentiableOn_g0Upper_of_integrableOn {B0 : ℝ} {N : ℕ} (hN : 3 ≤ N) {σ₁ : ℝ}
    (hH_nn : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ HfunUpper B0 t)
    (hInt : IntegrableOn (fun t : ℝ => HfunUpper B0 t * t ^ (-σ₁ - 1)) (Set.Ioi (N : ℝ))) :
    DifferentiableOn ℂ (gDerivUpper B0 N 0) {s : ℂ | σ₁ < s.re} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  intro s₀ hs₀
  set δ := (s₀.re - σ₁) / 2 with hδ_def
  have hδ : 0 < δ := by have : σ₁ < s₀.re := hs₀; dsimp [δ]; linarith
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t => (HfunUpper B0 t : ℂ) * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t => -((HfunUpper B0 t : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)))
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s =>
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_HfunUpper B0 hN)).mul
      (ContinuousOn.aestronglyMeasurable
        (fun t ht => (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (lt_trans hNpos ht)))).continuousWithinAt)
        measurableSet_Ioi)
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ :=
    (((Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_HfunUpper B0 hN)).mul
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable).mul
      (ContinuousOn.aestronglyMeasurable
        (fun t ht => (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (lt_trans hNpos ht)))).continuousWithinAt)
        measurableSet_Ioi)).neg
  have hF_int : Integrable (F s₀) μ := by
    refine hInt.mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans hNpos ht
    have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ N by omega)) ht
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH_nn t ht),
      Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1.le (by have : σ₁ < s₀.re := hs₀; linarith)) (hH_nn t ht)
  have hbound_int : Integrable (fun t : ℝ => (1 / δ) * (HfunUpper B0 t * t ^ (-σ₁ - 1))) μ :=
    hInt.const_mul (1 / δ)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun t => (1 / δ) * (HfunUpper B0 t * t ^ (-σ₁ - 1)))
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have htpos : 0 < t := lt_trans hNpos ht
      have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ N by omega)) ht
      have hsre : σ₁ + δ ≤ s.re := by
        have h1 := Complex.abs_re_le_norm (s - s₀)
        simp only [Complex.sub_re] at h1
        have h2 : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1, hδ_def]
      have hlog_le : Real.log t ≤ (1 / δ) * t ^ δ := by
        have h1 := Real.add_one_le_exp (δ * Real.log t)
        have hexp : Real.exp (δ * Real.log t) = t ^ δ := by rw [Real.rpow_def_of_pos htpos, mul_comm]
        have h3 : δ * Real.log t ≤ t ^ δ := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / δ)
        have hsimp : (1 / δ) * (δ * Real.log t) = Real.log t := by field_simp [hδ.ne']
        linarith
      dsimp [F']
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH_nn t ht),
        Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1.le),
        Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      have hH_nn' : 0 ≤ HfunUpper B0 t := hH_nn t ht
      calc HfunUpper B0 t * Real.log t * t ^ (-(s.re + 1))
          ≤ HfunUpper B0 t * ((1 / δ) * t ^ δ) * t ^ (-(σ₁ + δ + 1)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hlog_le hH_nn')
              (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
              (Real.rpow_nonneg htpos.le _) (by positivity)
        _ = (1 / δ) * (HfunUpper B0 t * (t ^ δ * t ^ (-(σ₁ + δ + 1)))) := by ring
        _ = (1 / δ) * (HfunUpper B0 t * t ^ (-σ₁ - 1)) := by
            congr 2; rw [← Real.rpow_add htpos]; congr 1; ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have htpos : 0 < t := lt_trans hNpos ht
      dsimp [F, F']
      have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-(z + 1)))
          ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) s :=
        ((hasDerivAt_id s).add_const 1).neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr htpos.ne'))
      have h2 := h1.const_mul (HfunUpper B0 t : ℂ)
      refine h2.congr_deriv ?_
      rw [← Complex.ofReal_log htpos.le]; ring)).2
  have heq : gDerivUpper B0 N 0 = fun s => ∫ t in Set.Ioi (N : ℝ), F s t := by
    ext s; simp [gDerivUpper, F]
  rw [heq]
  exact hdiff.differentiableAt.differentiableWithinAt

/-- Mellin transform of `√t` on `(N, ∞)` for `1 / 2 < s.re`. -/
lemma integral_Ioi_sqrt_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    ∫ t in Set.Ioi (N : ℝ), (Real.sqrt t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (N : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hfun : ∀ t ∈ Set.Ioi (N : ℝ),
      (Real.sqrt t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-(s + 1 / 2)) := by
    intro t ht
    have htpos : 0 < t := lt_trans hNpos ht
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow htpos.le]
    push_cast
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr htpos.ne')]
    congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  have hlt : (-(s + 1 / 2)).re < -1 := by
    simp only [neg_re, add_re, div_ofNat_re, one_re, ofReal_re]
    linarith
  rw [integral_Ioi_cpow_of_lt hlt hNpos]
  have hexp : -(s + 1 / 2) + 1 = (1 / 2 : ℂ) - s := by ring
  have hden : -(s + 1 / 2) + 1 = -(s - 1 / 2) := by ring
  rw [hexp, Complex.ofReal_natCast]
  calc -((N : ℂ) ^ ((1 / 2 : ℂ) - s)) / ((1 / 2 : ℂ) - s)
      = -((N : ℂ) ^ ((1 / 2 : ℂ) - s)) / (-(s - 1 / 2)) := by congr 1; ring
    _ = (N : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2) := by rw [div_neg]; ring

set_option maxHeartbeats 800000 in
/-- Part A: Landau's one-sided singularity argument forces `zetaReg s ≠ 0` on `Re s > 1/2`. -/
theorem landau_zero_free_upper {B0 : ℝ} (hB0 : 1 ≤ B0)
    (hup : ∀ᶠ x : ℝ in atTop, piWeight x - Real.logIntegral x ≤ B0 * (Real.sqrt x / Real.log x)) :
    ∀ s : ℂ, 1 / 2 < s.re → zetaReg s ≠ 0 := by
  classical
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hup
  let N : ℕ := max ⌈X⌉₊ 3
  have hN3 : 3 ≤ N := le_max_right _ _
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  have hH_nonneg : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ HfunUpper B0 t := by
    intro t ht
    have htN : (N : ℝ) ≤ t := ht.le
    have htX : X ≤ t := le_trans (Nat.le_ceil X) (le_trans (by exact_mod_cast le_max_left ⌈X⌉₊ 3) htN)
    have ht3 : (3 : ℝ) ≤ t := le_trans (by exact_mod_cast hN3) htN
    have hlogt : 1 < Real.log t := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) ht3)
    have h1 := hX t htX
    have h2 : Real.sqrt t / Real.log t ≤ Real.sqrt t :=
      div_le_self (Real.sqrt_nonneg t) hlogt.le
    have h3 : B0 * (Real.sqrt t / Real.log t) ≤ B0 * Real.sqrt t :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    dsimp [HfunUpper]; linarith
  -- Finite-interval Mellin piece P(s) (entire) and logIntegral entire piece Eli(s)
  let P : ℂ → ℂ := fun s =>
    ∑ m ∈ Finset.Ico 1 N, (piWeight m : ℂ) * ((m : ℂ) ^ (-s) - ((m + 1 : ℕ) : ℂ) ^ (-s))
  have hP_diff : Differentiable ℂ P := by
    refine Differentiable.fun_sum fun m hm => ?_
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    exact (differentiable_const _).mul
      (((differentiable_const _).cpow differentiable_id.neg (fun _ => Or.inl (by simp [hmpos]))).sub
        ((differentiable_const _).cpow differentiable_id.neg (fun _ => Or.inl (by simp; positivity))))
  obtain ⟨Eli, hEli_diff, hEli_eq⟩ := exists_entire_logIntegral_mellin N hN3
  -- Q(s) = B0 * s / (s - 1/2) * N^(1/2 - s) + P(s) + Eli(s), holomorphic on {s | 1/2 < s.re}
  let Q : ℂ → ℂ := fun s =>
    (B0 : ℂ) * s / (s - 1 / 2) * (N : ℂ) ^ ((1 / 2 : ℂ) - s) + P s + Eli s
  have hQ_diff : DifferentiableOn ℂ Q {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hsre : 1 / 2 < s.re := hs
    have hsne : s - 1 / 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (B0 : ℂ) * z / (z - 1 / 2)) s :=
      ((differentiableAt_const _).mul differentiableAt_id).div (differentiableAt_id.sub_const _) hsne
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ ((1 / 2 : ℂ) - z)) s :=
      (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id)
        (Or.inl (by simp [hNpos]))
    exact (((h1.mul h2).add (hP_diff s)).add (hEli_diff s)).differentiableWithinAt
  let Ψ : ℂ → ℂ := fun s => Q s - s * gDerivUpper B0 N 0 s
  have hzeta_eq_exp_Ψ : ∀ s : ℂ, 1 < s.re → zetaReg s = Complex.exp (Ψ s) := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
    have hsne_half : s - 1 / 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hint_sq : IntegrableOn (fun t : ℝ => ((B0 : ℂ) * (Real.sqrt t : ℂ)) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1 / 2))) (Set.Ioi (N : ℝ)) :=
        integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, div_ofNat_re, one_re]; linarith) (by positivity)
      refine IntegrableOn.congr_fun (h1.const_mul (B0 : ℂ)) (fun t ht => ?_) measurableSet_Ioi
      have htpos : 0 < t := lt_trans (by positivity) ht
      rw [mul_assoc, Real.sqrt_eq_rpow, Complex.ofReal_cpow htpos.le]
      push_cast
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr htpos.ne')]
      congr 2; ring
    have hint_pi : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) :=
      (integrableOn_piWeight_cpow hs).mono_set (Set.Ioi_subset_Ioi (by exact_mod_cast hN1))
    have hint_li : IntegrableOn (fun t : ℝ => (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) :=
      integrableOn_logIntegral_cpow hN3 hs
    have hsplit : gDerivUpper B0 N 0 s =
        (B0 : ℂ) * ((N : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2)) -
        ((∫ t in Set.Ioi (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) -
         (∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) := by
      dsimp [gDerivUpper, HfunUpper]
      simp only [pow_zero, one_mul, mul_one]
      have hfun : (fun t : ℝ => ((B0 * Real.sqrt t - (piWeight t - Real.logIntegral t) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
          (fun t : ℝ => ((B0 : ℂ) * (Real.sqrt t : ℂ)) * (t : ℂ) ^ (-(s + 1)) -
            ((piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) - (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) := by
        ext t; push_cast; ring
      have hint_sub : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) -
          (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := hint_pi.sub hint_li
      rw [hfun, integral_sub hint_sq hint_sub, integral_sub hint_pi hint_li]
      congr 1
      have hmul_eq : (fun t : ℝ => ((B0 : ℂ) * (Real.sqrt t : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
          (fun t : ℝ => (B0 : ℂ) * ((Real.sqrt t : ℂ) * (t : ℂ) ^ (-(s + 1)))) := by ext t; ring
      rw [hmul_eq, integral_const_mul, integral_Ioi_sqrt_cpow hN1 (by linarith)]
    have hpi_split : ∫ t in Set.Ioi (1 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
        (∫ t in Set.Ioi (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      have hunion : Set.Ioc (1 : ℝ) (N : ℝ) ∪ Set.Ioi (N : ℝ) = Set.Ioi (1 : ℝ) :=
        Set.Ioc_union_Ioi_eq_Ioi (by exact_mod_cast hN1)
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((integrableOn_piWeight_cpow hs).mono_set Set.Ioc_subset_Ioi_self) hint_pi]
    have hP_eq : s * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) = P s :=
      integral_Ioc_piWeight_eq_sum N hN1 (by linarith)
    have hΨ_eq : Ψ s =
        (s * ∫ t in Set.Ioi (1 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) -
        (s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) + Eli s := by
      dsimp [Ψ, Q]
      rw [hsplit, hpi_split, mul_add, hP_eq]
      field_simp [hsne_half]; ring
    rw [hΨ_eq, Complex.exp_add, Complex.exp_sub, ← riemannZeta_eq_exp_mul_integral hs, hEli_eq s hs,
      zetaReg_of_ne_one hs1]
    have hs1sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hexp_ne : Complex.exp (Eli s) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hs1sub, hexp_ne]
  -- Now prove by contradiction that zetaReg s ≠ 0 for all s with 1/2 < s.re
  intro s_bad hs_bad_re hbad_zero
  let S : Set ℝ := {σ : ℝ | ∃ t : ℝ, zetaReg ((σ : ℂ) + (t : ℂ) * I) = 0}
  have hS_nonempty : S.Nonempty := ⟨s_bad.re, s_bad.im, by simpa [Complex.re_add_im] using hbad_zero⟩
  have hS_bdd : BddAbove S := ⟨1, fun σ ⟨t, hzero⟩ => by
    by_contra! hgt
    exact zetaReg_ne_zero_of_one_le_re (by simp [hgt.le]) hzero⟩
  set σ₀ : ℝ := sSup S with hσ₀_def
  have hσ₀_gt : 1 / 2 < σ₀ := lt_of_lt_of_le hs_bad_re (le_csSup hS_bdd ⟨s_bad.im, by simpa [Complex.re_add_im] using hbad_zero⟩)
  have hσ₀_le : σ₀ ≤ 1 := csSup_le hS_nonempty fun σ ⟨t, hzero⟩ => by
    by_contra! hgt
    exact zetaReg_ne_zero_of_one_le_re (by simp [hgt.le]) hzero
  have hZσ₀ : zetaReg (σ₀ : ℂ) ≠ 0 := zetaReg_real_ne_zero (by linarith)
  have hopen_nz : IsOpen {z : ℂ | zetaReg z ≠ 0} := isOpen_ne.preimage zetaReg_differentiable.continuous
  obtain ⟨r₀, hr₀pos, hr₀ball⟩ := Metric.isOpen_iff.mp hopen_nz (σ₀ : ℂ) hZσ₀
  let r : ℝ := min r₀ ((σ₀ - 1 / 2) / 2)
  have hrpos : 0 < r := lt_min hr₀pos (by linarith)
  have hr_sub : ∀ z ∈ Metric.ball (σ₀ : ℂ) r, zetaReg z ≠ 0 := fun z hz =>
    hr₀ball (Metric.ball_subset_ball (min_le_left _ _) hz)
  let ε : ℝ := min (r / 2) (r ^ 2 / 8)
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let R : ℝ := 2 - σ₀ + ε
  have hRpos : 0 < R := by linarith
  have hball_re : ∀ z ∈ Metric.ball (2 : ℂ) R, 1 / 2 < z.re := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - 2)
    simp only [Complex.sub_re, Complex.re_ofNat] at h1
    have h2 : ‖z - 2‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
    have hrle : r ≤ (σ₀ - 1 / 2) / 2 := min_le_right _ _
    dsimp [R] at h3; linarith
  have hball_nz : ∀ z ∈ Metric.ball (2 : ℂ) R, zetaReg z ≠ 0 := by
    intro z hz
    by_cases hgt : σ₀ < z.re
    · intro hzero
      exact (not_le_of_gt hgt) (le_csSup hS_bdd ⟨z.im, by simpa [Complex.re_add_im] using hzero⟩)
    · push Not at hgt
      refine hr_sub z ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hre_gt : σ₀ - ε < z.re := by
        have h1 := Complex.abs_re_le_norm (z - 2)
        simp only [Complex.sub_re, Complex.re_ofNat] at h1
        have h3 := (abs_lt.mp (lt_of_le_of_lt h1 hz)).1
        linarith
      have hnorm2 : ‖z - 2‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (z - 2)]
      have hsq2 : ‖z - 2‖ ^ 2 = (z.re - 2) ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hsqσ : ‖z - (σ₀ : ℂ)‖ ^ 2 = (z.re - σ₀) ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hre_sq : (2 - σ₀) ^ 2 ≤ (z.re - 2) ^ 2 := by nlinarith
      have him_sq : z.im ^ 2 < 2 * ε * (2 - σ₀) + ε ^ 2 := by dsimp [R] at hnorm2; nlinarith
      have hdiff_sq : (z.re - σ₀) ^ 2 < ε ^ 2 := by nlinarith
      have hε_le1 : ε ≤ r / 2 := min_le_left _ _
      have hε_le2 : ε ≤ r ^ 2 / 8 := min_le_right _ _
      have h2σ : 2 - σ₀ ≤ 3 / 2 := by linarith
      have htot : ‖z - (σ₀ : ℂ)‖ ^ 2 < r ^ 2 := by
        rw [hsqσ]
        have h3 : 2 * ε * (2 - σ₀) ≤ 3 * ε := by nlinarith
        have h4 : 2 * ε ^ 2 ≤ r ^ 2 / 2 := by nlinarith
        have h5 : 3 * ε ≤ 3 * r ^ 2 / 8 := by linarith
        nlinarith
      nlinarith [norm_nonneg (z - (σ₀ : ℂ))]
  -- Construct holomorphic log F of zetaReg on Metric.ball 2 R with F 2 = Ψ 2
  obtain ⟨F, hF_diff, hF_two, hF_exp⟩ :=
    exists_holomorphic_log_on_ball hRpos zetaReg_differentiable.differentiableOn hball_nz
      (Ψ 2) (hzeta_eq_exp_Ψ 2 (by simp)).symm
  let gTilde : ℂ → ℂ := fun z => (Q z - F z) / z
  have hgTilde_diff : DifferentiableOn ℂ gTilde (Metric.ball (2 : ℂ) R) := by
    intro z hz
    have hzre := hball_re z hz
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hzre; linarith
    have hQz : DifferentiableWithinAt ℂ Q (Metric.ball (2 : ℂ) R) z :=
      (hQ_diff.mono hball_re) z hz
    exact (hQz.sub (hF_diff z hz)).div differentiableWithinAt_id hz0
  have hR_gt_half : (1 / 2 : ℝ) < R := by dsimp [R]; linarith
  have hΨ_diff_half : DifferentiableOn ℂ Ψ (Metric.ball (2 : ℂ) (1 / 2)) := by
    intro z hz
    have hzre : 1 < z.re := by
      have h1 := Complex.abs_re_le_norm (z - 2)
      simp only [Complex.sub_re, Complex.re_ofNat] at h1
      have h2 : ‖z - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
    have hg0 : DifferentiableAt ℂ (gDerivUpper B0 N 0) z := (hasDerivAt_gDerivUpper hB0 hN3 0 hzre).differentiableAt
    have hQz : DifferentiableAt ℂ Q z :=
      hQ_diff.differentiableAt ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by linarith : (1 / 2 : ℝ) < z.re))
    exact (hQz.sub (differentiableAt_id.mul hg0)).differentiableWithinAt
  have hF_eq_Ψ : ∀ z ∈ Metric.ball (2 : ℂ) (1 / 2), F z = Ψ z := by
    have hsub : Metric.ball (2 : ℂ) (1 / 2) ⊆ Metric.ball (2 : ℂ) R :=
      Metric.ball_subset_ball hR_gt_half.le
    have hexp_eq : ∀ z ∈ Metric.ball (2 : ℂ) (1 / 2), Complex.exp (F z - Ψ z) = 1 := by
      intro z hz
      have hzre : 1 < z.re := by
        have h1 := Complex.abs_re_le_norm (z - 2)
        simp only [Complex.sub_re, Complex.re_ofNat] at h1
        have h2 : ‖z - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
      rw [Complex.exp_sub, hF_exp z (hsub hz), ← hzeta_eq_exp_Ψ z hzre, div_self (hball_nz z (hsub hz))]
    have hD : ∀ z ∈ Metric.ball (2 : ℂ) (1 / 2), deriv (fun w => F w - Ψ w) z = 0 := by
      intro z hz
      have hdiff_sub : DifferentiableAt ℂ (fun w => F w - Ψ w) z :=
        ((hF_diff.mono hsub).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).sub
          (hΨ_diff_half.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
      have h1 : HasDerivAt (fun w => Complex.exp (F w - Ψ w))
          (Complex.exp (F z - Ψ z) * deriv (fun w => F w - Ψ w) z) z := hdiff_sub.hasDerivAt.cexp
      have h2 : HasDerivAt (fun w => Complex.exp (F w - Ψ w)) 0 z :=
        (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => hexp_eq w hw)
      have heq := h1.unique h2
      rw [hexp_eq z hz, one_mul] at heq
      exact heq
    intro z hz
    have h2mem : (2 : ℂ) ∈ Metric.ball (2 : ℂ) (1 / 2) := Metric.mem_ball_self (by norm_num)
    have h0 : F z - Ψ z = F 2 - Ψ 2 :=
      (convex_ball (2 : ℂ) (1 / 2)).is_const_of_fderivWithin_eq_zero
        (f := fun w => F w - Ψ w) ((hF_diff.mono hsub).sub hΨ_diff_half)
        (fun w hw => by
          have hdiff_sub : DifferentiableAt ℂ (fun u => F u - Ψ u) w :=
            ((hF_diff.mono hsub).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).sub
              (hΨ_diff_half.differentiableAt (Metric.isOpen_ball.mem_nhds hw))
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hdiff_sub.hasDerivAt.hasFDerivAt.fderiv, hD w hw]
          simp)
        hz h2mem
    rw [hF_two, sub_self] at h0
    exact sub_eq_zero.mp h0
  have hgTilde_eq_g0 : gTilde =ᶠ[𝓝 (2 : ℂ)] gDerivUpper B0 N 0 := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))) ?_
    intro z hz
    have hzre : 1 < z.re := by
      have h1 := Complex.abs_re_le_norm (z - 2)
      simp only [Complex.sub_re, Complex.re_ofNat] at h1
      have h2 : ‖z - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hzre; linarith
    dsimp [gTilde]
    rw [hF_eq_Ψ z hz]
    dsimp [Ψ]; field_simp [hz0]; ring
  -- Taylor series at σ₁ = σ₀ - ε / 2 ∈ Metric.ball 2 R (and 1/2 < σ₁)
  let σ₁ : ℝ := σ₀ - ε / 2
  have hσ₁_gt_half : 1 / 2 < σ₁ := by
    have hrle : r ≤ (σ₀ - 1 / 2) / 2 := min_le_right _ _
    dsimp [σ₁]; linarith
  have hσ₁_mem : (σ₁ : ℂ) ∈ Metric.ball (2 : ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : ((σ₁ : ℂ) - 2) = ((σ₁ - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp [σ₁]; linarith)]
    dsimp [σ₁, R]; linarith
  have hTaylor := Complex.hasSum_taylorSeries_on_ball hgTilde_diff hσ₁_mem
  let c : ℕ → ℝ := fun k =>
    ((2 - σ₁) ^ k / (k ! : ℝ)) * ∫ t in Set.Ioi (N : ℝ), HfunUpper B0 t * (Real.log t) ^ k * t ^ (-3 : ℝ)
  have hc_term : ∀ k : ℕ, (k ! : ℂ)⁻¹ • ((σ₁ : ℂ) - 2) ^ k • iteratedDeriv k gTilde 2 = (c k : ℂ) := by
    intro k
    have hiter : iteratedDeriv k gTilde 2 = gDerivUpper B0 N k 2 := by
      rw [hgTilde_eq_g0.iteratedDeriv_eq k]
      exact iteratedDeriv_gDerivUpper_zero hB0 hN3 k 2 (by simp)
    rw [hiter]
    dsimp [gDerivUpper, c]
    have hint_real : IntegrableOn (fun t : ℝ => HfunUpper B0 t * (Real.log t) ^ k * t ^ (-3 : ℝ)) (Set.Ioi (N : ℝ)) := by
      refine (integrableOn_HfunUpper_log_pow hB0 hN3 k (by norm_num : (1 : ℝ) < 2)).congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only; rw [abs_of_nonneg (hH_nonneg t ht)]; norm_num
    have hint_cast : ∫ t in Set.Ioi (N : ℝ), (HfunUpper B0 t : ℂ) * ((Real.log t : ℂ) ^ k) * (t : ℂ) ^ (-((2 : ℂ) + 1)) =
        ((∫ t in Set.Ioi (N : ℝ), HfunUpper B0 t * (Real.log t) ^ k * t ^ (-3 : ℝ) : ℝ) : ℂ) := by
      change _ = Complex.ofRealCLM _
      rw [← Complex.ofRealCLM.integral_comp_comm hint_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htpos : 0 < t := lt_trans (by positivity) ht
      simp only [Complex.ofRealCLM_apply]
      rw [show -((2 : ℂ) + 1) = ((-3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow htpos.le]
      push_cast; ring
    rw [hint_cast]
    have hsign : ((σ₁ : ℂ) - 2) ^ k * (-1 : ℂ) ^ k = ((2 - σ₁ : ℝ) : ℂ) ^ k := by
      rw [← mul_pow]; congr 1; push_cast; ring
    set Ival : ℝ := ∫ t in Set.Ioi (N : ℝ), HfunUpper B0 t * (Real.log t) ^ k * t ^ (-3 : ℝ)
    push_cast
    calc ((k ! : ℂ)⁻¹ * (((σ₁ : ℂ) - 2) ^ k * ((-1 : ℂ) ^ k * (Ival : ℂ))))
        = (k ! : ℂ)⁻¹ * ((((σ₁ : ℂ) - 2) ^ k * (-1 : ℂ) ^ k) * (Ival : ℂ)) := by ring
      _ = (k ! : ℂ)⁻¹ * (((2 - σ₁ : ℝ) : ℂ) ^ k * (Ival : ℂ)) := by rw [hsign]
      _ = ((2 - σ₁ : ℂ) ^ k / (k ! : ℂ)) * (Ival : ℂ) := by push_cast; ring
  simp_rw [hc_term] at hTaylor
  have hc_summable : Summable c := by
    have hre := Complex.reCLM.hasSum hTaylor
    exact hre.summable.congr fun k => by simp
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k =>
    mul_nonneg (div_nonneg (pow_nonneg (by dsimp [σ₁]; linarith) k) (Nat.cast_nonneg _))
      (setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (mul_nonneg (hH_nonneg t ht) (pow_nonneg (Real.log_nonneg (by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          linarith [ht.out])) k)) (Real.rpow_nonneg (lt_trans (by positivity) ht).le _))
  -- Tonelli: ∫_{N}^∞ HfunUpper B0 t * t^(-σ₁ - 1) dt < ∞
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let psi : ℕ → ℝ → ENNReal := fun k t =>
    ENNReal.ofReal (((2 - σ₁) ^ k / (k ! : ℝ)) * (HfunUpper B0 t * (Real.log t) ^ k * t ^ (-3 : ℝ)))
  have hpsi_meas : ∀ k : ℕ, AEMeasurable (psi k) μ := fun k =>
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (((aestronglyMeasurable_HfunUpper B0 hN3).aemeasurable.mul
        (Real.measurable_log.pow_const k).aemeasurable).mul
        (measurable_id.pow_const _).aemeasurable |>.const_mul _)
  have hpsi_lint : ∀ k : ℕ, ∫⁻ t, psi k t ∂μ = ENNReal.ofReal (c k) := fun k => by
    have hint_k : Integrable (fun t : ℝ => ((2 - σ₁) ^ k / (k ! : ℝ)) * (HfunUpper B0 t * (Real.log t) ^ k * t ^ (-3 : ℝ))) μ := by
      refine ((integrableOn_HfunUpper_log_pow hB0 hN3 k (by norm_num : (1 : ℝ) < 2)).congr_fun (fun t ht => ?_) measurableSet_Ioi).const_mul _
      rw [abs_of_nonneg (hH_nonneg t ht)]; norm_num
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (div_nonneg (pow_nonneg (by dsimp [σ₁]; linarith) k) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (hH_nonneg t ht) (pow_nonneg (Real.log_nonneg (by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          linarith [ht.out])) k)) (Real.rpow_nonneg (lt_trans (by positivity) ht).le _)))]
    rw [integral_const_mul]
  have htonelli : ∫⁻ t, ENNReal.ofReal (HfunUpper B0 t * t ^ (-σ₁ - 1)) ∂μ = ENNReal.ofReal (∑' k : ℕ, c k) := by
    have hpt : ∀ᵐ t ∂μ, ENNReal.ofReal (HfunUpper B0 t * t ^ (-σ₁ - 1)) = ∑' k : ℕ, psi k t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : 0 < t := lt_trans (by positivity) ht
      have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast hN1) ht
      have hexp : HasSum (fun k : ℕ => ((2 - σ₁) * Real.log t) ^ k / (k ! : ℝ)) (Real.exp ((2 - σ₁) * Real.log t)) := by
        simpa [div_eq_mul_inv, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((2 - σ₁) * Real.log t)
      have hpow : Real.exp ((2 - σ₁) * Real.log t) = t ^ (2 - σ₁) := by
        rw [Real.rpow_def_of_pos htpos, mul_comm]
      rw [hpow] at hexp
      have hmul := hexp.mul_left (HfunUpper B0 t * t ^ (-3 : ℝ))
      have hval : HfunUpper B0 t * t ^ (-3 : ℝ) * t ^ (2 - σ₁) = HfunUpper B0 t * t ^ (-σ₁ - 1) := by
        rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring
      rw [hval] at hmul
      have hcongr : (fun k : ℕ => HfunUpper B0 t * t ^ (-3 : ℝ) * (((2 - σ₁) * Real.log t) ^ k / (k ! : ℝ))) =
          (fun k : ℕ => ((2 - σ₁) ^ k / (k ! : ℝ)) * (HfunUpper B0 t * (Real.log t) ^ k * t ^ (-3 : ℝ))) := by
        ext k; rw [mul_pow]; ring
      rw [hcongr] at hmul
      rw [← hmul.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k =>
        mul_nonneg (div_nonneg (pow_nonneg (by dsimp [σ₁]; linarith) k) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg (hH_nonneg t ht) (pow_nonneg (Real.log_nonneg ht1.le) k))
            (Real.rpow_nonneg htpos.le _))) hmul.summable]
    rw [lintegral_congr_ae hpt, lintegral_tsum hpsi_meas]
    simp_rw [hpsi_lint]
    rw [ENNReal.ofReal_tsum_of_nonneg hc_nonneg hc_summable]
  have hInt_σ₁ : IntegrableOn (fun t : ℝ => HfunUpper B0 t * t ^ (-σ₁ - 1)) (Set.Ioi (N : ℝ)) := by
    refine ⟨(aestronglyMeasurable_HfunUpper B0 hN3).mul (measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ t, ‖HfunUpper B0 t * t ^ (-σ₁ - 1)‖ₑ ∂μ = ∫⁻ t, ENNReal.ofReal (HfunUpper B0 t * t ^ (-σ₁ - 1)) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.enorm_eq_ofReal (mul_nonneg (hH_nonneg t ht) (Real.rpow_nonneg (lt_trans (by positivity) ht).le _))]
    rw [hcongr, htonelli]
    exact ENNReal.ofReal_lt_top
  -- Holomorphic extension of exp(Ψ(s)) to {s | σ₁ < s.re}
  have hg0_diff : DifferentiableOn ℂ (gDerivUpper B0 N 0) {s : ℂ | σ₁ < s.re} :=
    differentiableOn_g0Upper_of_integrableOn hN3 hH_nonneg hInt_σ₁
  have hΨ_diff : DifferentiableOn ℂ Ψ {s : ℂ | σ₁ < s.re} := fun s hs =>
    ((hQ_diff.mono fun z hz => lt_trans hσ₁_gt_half hz) s hs).sub
      (differentiableWithinAt_id.mul (hg0_diff s hs))
  have hzeta_ext : ∀ s : ℂ, σ₁ < s.re → zetaReg s = Complex.exp (Ψ s) := by
    have hopen : IsOpen {z : ℂ | σ₁ < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have hconn : IsPreconnected {z : ℂ | σ₁ < z.re} := (convex_halfSpace_re_gt σ₁).isPreconnected
    have han1 : AnalyticOnNhd ℂ zetaReg {z : ℂ | σ₁ < z.re} :=
      zetaReg_differentiable.differentiableOn.analyticOnNhd hopen
    have han2 : AnalyticOnNhd ℂ (fun z => Complex.exp (Ψ z)) {z : ℂ | σ₁ < z.re} :=
      hΨ_diff.cexp.analyticOnNhd hopen
    have hev : zetaReg =ᶠ[𝓝 (2 : ℂ)] (fun z => Complex.exp (Ψ z)) :=
      Filter.eventually_of_mem ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re))
        fun z hz => hzeta_eq_exp_Ψ z hz
    exact fun s hs => han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn
      (show σ₁ < (2 : ℂ).re by dsimp [σ₁]; linarith) hev hs
  -- Contradiction: σ₁ < σ₀ = sSup S, so there is σ ∈ S with σ₁ < σ
  have hlt_sup : σ₁ < σ₀ := by dsimp [σ₁]; linarith
  obtain ⟨σ, ⟨t, hzero⟩, hσ_gt⟩ := exists_lt_of_lt_csSup hS_nonempty hlt_sup
  have hne : zetaReg ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
    rw [hzeta_ext ((σ : ℂ) + (t : ℂ) * I) (by simp [hσ_gt])]
    exact Complex.exp_ne_zero _
  exact hne hzero


/- ### Part B1: Parameterized critical-line zero count -/

lemma real_gamma_le_of_three_quarters_le {x : ℝ} (hx : 3 / 4 ≤ x) :
    Real.Gamma x ≤ 2 + (x + 1) ^ (⌈x⌉₊) := by
  have hxpos : 0 < x := by linarith
  rw [Real.Gamma_eq_integral hxpos]
  let n : ℕ := ⌈x⌉₊
  have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
  have hn1 : 1 ≤ n := by
    have : 0 < n := Nat.ceil_pos.mpr hxpos
    omega
  have hint_x : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x - 1)) (Set.Ioi (0 : ℝ)) := by
    have h : IntegrableOn (fun t : ℝ => ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ ((x : ℂ) - 1)‖) (Set.Ioi (0 : ℝ)) :=
      (Complex.GammaIntegral_convergent (s := (x : ℂ)) (by simpa using hxpos)).norm
    refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, ofReal_re, one_re]
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1) =
      (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)) +
      (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1)) := by
    rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_x.mono_set Set.Ioc_subset_Ioi_self)
      (hint_x.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  rw [hsplit]
  have hpart1 : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1) ≤ 2 := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (Set.Ioc (0 : ℝ) 1) := by
      have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 4 : ℝ)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1
    have hle1 : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 / 4 : ℝ) := by
      refine setIntegral_mono_on (hint_x.mono_set Set.Ioc_subset_Ioi_self) hdom measurableSet_Ioc ?_
      intro t ht
      have htpos : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hrp : t ^ (x - 1) ≤ t ^ (-1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge htpos ht1 (by linarith)
      calc
        Real.exp (-t) * t ^ (x - 1) ≤ 1 * t ^ (-1 / 4 : ℝ) :=
          mul_le_mul hexp hrp (Real.rpow_nonneg htpos.le _) zero_le_one
        _ = t ^ (-1 / 4 : ℝ) := one_mul _
    have hval : ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 / 4 : ℝ) = 4 / 3 := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
      norm_num
    linarith
  have hpart2 : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) ≤ (x + 1) ^ n := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hint_n : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((n : ℝ) - 1)) (Set.Ioi (0 : ℝ)) := by
      have h : IntegrableOn (fun t : ℝ => ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (((n : ℝ) : ℂ) - 1)‖) (Set.Ioi (0 : ℝ)) :=
        (Complex.GammaIntegral_convergent (s := ((n : ℝ) : ℂ)) (by simpa using hnpos)).norm
      refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, ofReal_re, one_re]
    have hle_n : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) ≤
        ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ ((n : ℝ) - 1) := by
      refine setIntegral_mono_on (hint_x.mono_set (Set.Ioi_subset_Ioi zero_le_one))
        (hint_n.mono_set (Set.Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi ?_
      intro t ht
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (Real.exp_pos _).le
    have hle_full : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ ((n : ℝ) - 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((n : ℝ) - 1) := by
      refine setIntegral_mono_set hint_n ?_ (Set.Ioi_subset_Ioi zero_le_one).eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
    have hgam : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((n : ℝ) - 1) = ((n - 1)! : ℝ) := by
      rw [← Real.Gamma_eq_integral hnpos]
      have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
        exact_mod_cast this
      rw [this, Real.Gamma_nat_eq_factorial]
    have hfac : ((n - 1)! : ℝ) ≤ (x + 1) ^ n := by
      have h1 : (n - 1)! ≤ n ^ n :=
        le_trans (Nat.factorial_le (Nat.sub_le n 1)) (Nat.factorial_le_pow n)
      have h2 : (n : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hxpos.le).le
      calc
        ((n - 1)! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast h1
        _ ≤ (x + 1) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg n) h2 n
    linarith
  linarith


lemma norm_xiZeta_le_exp_R_log_R :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s - 1 / 2‖ →
      ‖xiZeta s‖ ≤ Real.exp (C * ‖s - 1 / 2‖ * Real.log ‖s - 1 / 2‖) := by
  obtain ⟨CL, hCLpos, hCL⟩ := norm_zetaReg_le_of_half_le_re
  have hright : ∃ C1 : ℝ, 0 < C1 ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ ‖s - 1 / 2‖ →
      ‖xiZeta s‖ ≤ Real.exp (C1 * ‖s - 1 / 2‖ * Real.log ‖s - 1 / 2‖) := by
    let C1 : ℝ := 216 * CL + 20
    refine ⟨C1, by positivity, fun s hsre hR => ?_⟩
    set R := ‖s - 1 / 2‖ with hR_def
    have hRpos : 0 < R := by linarith
    have hlogR : 1 / 2 ≤ Real.log R := by
      have h1 : Real.exp (1 / 2) ≤ 2 := by
        have := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_trans h1 hR)
    have hnorm_s : ‖s‖ ≤ 2 * R := by
      calc ‖s‖ = ‖(s - 1 / 2) + 1 / 2‖ := by ring_nf
        _ ≤ R + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 * R := by norm_num; linarith
    have hsre_le : s.re ≤ 2 * R := le_trans (Complex.re_le_norm s) hnorm_s
    rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by linarith), Complex.Gammaℝ_def, norm_mul, norm_mul, norm_mul]
    have hpi_le : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hexp : (-s / 2).re ≤ 0 := by simp only [div_ofNat_re, neg_re]; linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) hexp
    have hgam_le : ‖Complex.Gamma (s / 2)‖ ≤ Real.Gamma (s / 2).re := by
      have hre_pos : 0 < (s / 2).re := by simp only [div_ofNat_re]; linarith
      rw [Complex.Gamma_eq_integral hre_pos, Real.Gamma_eq_integral hre_pos]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
    have hs2re : 3 / 4 ≤ (s / 2).re + 1 := by simp only [div_ofNat_re]; linarith
    have hgam_shift : Real.Gamma (s / 2).re ≤ 4 * Real.Gamma ((s / 2).re + 1) := by
      have hpos : (0 : ℝ) < (s / 2).re := by simp only [div_ofNat_re]; linarith
      have hge : (1 / 4 : ℝ) ≤ (s / 2).re := by simp only [div_ofNat_re]; linarith
      rw [Real.Gamma_add_one hpos.ne']
      nlinarith [Real.Gamma_pos_of_pos hpos]
    have hgam_bound : Real.Gamma ((s / 2).re + 1) ≤ 2 + ((s / 2).re + 2) ^ (⌈(s / 2).re + 1⌉₊) := by
      have h := real_gamma_le_of_three_quarters_le hs2re
      simpa [add_assoc, one_add_one_eq_two] using h
    have hgam_exp : 2 + ((s / 2).re + 2) ^ (⌈(s / 2).re + 1⌉₊) ≤ 3 * Real.exp (4 * R * Real.log R) := by
      have hx_le : (s / 2).re + 2 ≤ R + 2 := by simp only [div_ofNat_re]; linarith
      have hceil_le : (⌈(s / 2).re + 1⌉₊ : ℝ) ≤ R + 2 := by
        have h1 : (⌈(s / 2).re + 1⌉₊ : ℝ) < ((s / 2).re + 1) + 1 := Nat.ceil_lt_add_one (by linarith)
        have h2 : (s / 2).re = s.re / 2 := by simp
        linarith
      have hpow_le : ((s / 2).re + 2) ^ (⌈(s / 2).re + 1⌉₊) ≤ Real.exp (4 * R * Real.log R) := by
        have hbase_pos : 0 < (s / 2).re + 2 := by simp only [div_ofNat_re]; linarith
        have h1 : ((s / 2).re + 2) ^ (⌈(s / 2).re + 1⌉₊) ≤ (R + 2) ^ (⌈(s / 2).re + 1⌉₊) :=
          pow_le_pow_left₀ hbase_pos.le hx_le _
        have h2 : (R + 2) ^ (⌈(s / 2).re + 1⌉₊) = Real.exp ((⌈(s / 2).re + 1⌉₊ : ℝ) * Real.log (R + 2)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
        have hlog2 : Real.log (R + 2) ≤ 2 * Real.log R := by
          have hle : R + 2 ≤ R ^ 2 := by nlinarith
          have := Real.log_le_log (by linarith) hle
          rwa [Real.log_pow, Nat.cast_ofNat] at this
        have h3 : (⌈(s / 2).re + 1⌉₊ : ℝ) * Real.log (R + 2) ≤ 4 * R * Real.log R := by
          have hlog_nn : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
          calc (⌈(s / 2).re + 1⌉₊ : ℝ) * Real.log (R + 2)
              ≤ (R + 2) * (2 * Real.log R) := mul_le_mul hceil_le hlog2 hlog_nn (by linarith)
            _ ≤ (2 * R) * (2 * Real.log R) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            _ = 4 * R * Real.log R := by ring
        exact h1.trans (h2 ▸ Real.exp_le_exp.mpr h3)
      have hexp1 : 1 ≤ Real.exp (4 * R * Real.log R) := Real.one_le_exp (by nlinarith)
      linarith
    have hL_le : ‖s‖ * ‖zetaReg s‖ ≤ 18 * CL * R ^ 3 := by
      have h1 := hCL s hsre
      have h2 : (1 + ‖s‖) ^ 2 ≤ (3 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 : ‖zetaReg s‖ ≤ CL * (9 * R ^ 2) := by
        have : (3 * R) ^ 2 = 9 * R ^ 2 := by ring
        nlinarith
      nlinarith [norm_nonneg s, norm_nonneg (zetaReg s)]
    have hR3_exp : 216 * CL * R ^ 3 ≤ Real.exp ((216 * CL + 16) * R * Real.log R) := by
      have hR_exp : R ≤ Real.exp (2 * R * Real.log R) := by
        have := Real.add_one_le_exp (2 * R * Real.log R)
        nlinarith [mul_le_mul_of_nonneg_left hlogR hRpos.le]
      have hR3 : R ^ 3 ≤ Real.exp (6 * R * Real.log R) := by
        calc R ^ 3 ≤ (Real.exp (2 * R * Real.log R)) ^ 3 := pow_le_pow_left₀ hRpos.le hR_exp 3
          _ = Real.exp (6 * R * Real.log R) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hc : 216 * CL ≤ Real.exp ((216 * CL + 10) * R * Real.log R) := by
        have := Real.add_one_le_exp ((216 * CL + 10) * R * Real.log R)
        have hmul : 1 ≤ R * Real.log R := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 216 * CL + 10)]
      calc 216 * CL * R ^ 3
          ≤ Real.exp ((216 * CL + 10) * R * Real.log R) * Real.exp (6 * R * Real.log R) :=
            mul_le_mul hc hR3 (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((216 * CL + 16) * R * Real.log R) := by rw [← Real.exp_add]; congr 1; ring
    have hGtot : ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ ≤ 12 * Real.exp (4 * R * Real.log R) := by
      have hG : ‖Complex.Gamma (s / 2)‖ ≤ 12 * Real.exp (4 * R * Real.log R) := by linarith
      calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖
          ≤ 1 * (12 * Real.exp (4 * R * Real.log R)) := mul_le_mul hpi_le hG (norm_nonneg _) zero_le_one
        _ = 12 * Real.exp (4 * R * Real.log R) := one_mul _
    calc ‖s‖ * ‖zetaReg s‖ * (‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖)
        ≤ (18 * CL * R ^ 3) * (12 * Real.exp (4 * R * Real.log R)) :=
          mul_le_mul hL_le hGtot (by positivity) (by positivity)
      _ = (216 * CL * R ^ 3) * Real.exp (4 * R * Real.log R) := by ring
      _ ≤ Real.exp ((216 * CL + 16) * R * Real.log R) * Real.exp (4 * R * Real.log R) :=
          mul_le_mul_of_nonneg_right hR3_exp (Real.exp_pos _).le
      _ = Real.exp (C1 * R * Real.log R) := by dsimp [C1]; rw [← Real.exp_add]; congr 1; ring
  obtain ⟨C1, hC1pos, hC1⟩ := hright
  refine ⟨C1, hC1pos, fun s hR => ?_⟩
  by_cases hsre : 1 / 2 ≤ s.re
  · exact hC1 s hsre hR
  · push Not at hsre
    let s' : ℂ := 1 - s
    have hs're : 1 / 2 ≤ s'.re := by simp [s']; linarith
    have hs'norm : ‖s' - 1 / 2‖ = ‖s - 1 / 2‖ := by
      have : s' - 1 / 2 = -(s - 1 / 2) := by dsimp [s']; ring
      rw [this, norm_neg]
    have hfe := xiZeta_functional_eq s'
    have h1s' : 1 - s' = s := by dsimp [s']; ring
    rw [h1s'] at hfe
    rw [hfe]
    have h2 := hC1 s' hs're (by rwa [hs'norm])
    rwa [hs'norm] at h2
/- ### Step 3: Entire holomorphic logarithm and Fourier-coefficient growth bound -/

/-- Term-by-term antiderivative power series centered at 0 with value v0 at 0. -/
noncomputable def antiderivEntire (f : ℂ → ℂ) (v0 z : ℂ) : ℂ :=
  v0 + ∑' n : ℕ, (((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0 * z ^ (n + 1)

lemma antiderivEntire_hasDerivAt {f : ℂ → ℂ} (hf : Differentiable ℂ f) (v0 z : ℂ) :
    HasDerivAt (antiderivEntire f v0) (f z) z := by
  let r1 : ℝ := ‖z‖ + 1
  let r2 : ℝ := ‖z‖ + 2
  have hr1pos : 0 < r1 := by positivity
  have hr2pos : 0 < r2 := by positivity
  have hr1r2 : r1 < r2 := by dsimp [r1, r2]; linarith
  have hsum2 : Summable (fun n : ℕ => (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * (r2 : ℂ) ^ n) := by
    have h := (Complex.hasSum_taylorSeries_of_entire hf 0 (r2 : ℂ)).summable
    refine h.congr fun n => ?_
    simp [smul_eq_mul]; ring
  have htend0 : Tendsto (fun n : ℕ => ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * (r2 : ℂ) ^ n‖)
      atTop (𝓝 0) := by
    have h := (Nat.cofinite_eq_atTop ▸ hsum2.tendsto_cofinite_zero).norm
    simpa only [norm_zero] using h
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) 1 zero_lt_one
  let b : ℕ → ℝ := fun n => ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n
  have hne_rng : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let M : ℝ := max 1 ((Finset.range (N + 1)).sup' hne_rng b)
  have hM : ∀ n : ℕ, ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n ≤ M := fun n => by
    by_cases hn : n < N + 1
    · exact le_trans (Finset.le_sup' b (Finset.mem_range.mpr hn)) (le_max_right _ _)
    · have h1 := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      have h2 : ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n =
          ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * (r2 : ℂ) ^ n‖ := by
        symm; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr2pos.le]
      rw [h2]
      exact le_trans h1.le (le_max_left _ _)
  let F : ℕ → ℂ → ℂ := fun n w => (((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0 * w ^ (n + 1)
  have hu_sum : Summable (fun n : ℕ => M * r1 * (r1 / r2) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr1pos.le hr2pos.le)
      ((div_lt_one hr2pos).mpr hr1r2)).mul_left _
  have hF_le : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r1, ‖F n w‖ ≤ M * r1 * (r1 / r2) ^ n := by
    intro n w hw
    have hw1 : ‖w‖ ≤ r1 := by
      have : ‖w‖ < r1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      exact this.le
    dsimp [F]
    rw [norm_mul, norm_mul, norm_pow]
    have hfac : ‖(((n + 1)! : ℕ) : ℂ)⁻¹‖ ≤ ‖(n ! : ℂ)⁻¹‖ := by
      rw [norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
      exact inv_anti₀ (by exact_mod_cast Nat.factorial_pos n)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
    have hpow : ‖w‖ ^ (n + 1) ≤ r1 * r1 ^ n := by
      rw [pow_succ']
      exact mul_le_mul hw1 (pow_le_pow_left₀ (norm_nonneg _) hw1 n) (by positivity) hr1pos.le
    calc
      ‖(((n + 1)! : ℕ) : ℂ)⁻¹‖ * ‖iteratedDeriv n f 0‖ * ‖w‖ ^ (n + 1)
          ≤ ‖(n ! : ℂ)⁻¹‖ * ‖iteratedDeriv n f 0‖ * (r1 * r1 ^ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)) hpow
              (by positivity) (by positivity)
      _ = (‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n) * r1 * (r1 / r2) ^ n := by
            rw [norm_mul, div_pow]; field_simp [hr2pos.ne']
      _ ≤ M * r1 * (r1 / r2) ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM n) hr1pos.le) (by positivity)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) r1) := fun n =>
    ((differentiable_const _).mul (differentiable_id.pow (n + 1))).differentiableOn
  have hz_ball1 : z ∈ Metric.ball (0 : ℂ) r1 := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r1]; linarith
  have hdiff_sum : DifferentiableOn ℂ (fun w => ∑' n : ℕ, F n w) (Metric.ball (0 : ℂ) r1) :=
    differentiableOn_tsum_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le
  have hderiv_sum := hasSum_deriv_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le hz_ball1
  have hterm_deriv : ∀ n : ℕ, deriv (F n) z = (n ! : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0 := by
    intro n
    have hd : HasDerivAt (F n)
        ((((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0 * (((n + 1 : ℕ) : ℂ) * z ^ n)) z := by
      have h1 := (hasDerivAt_id z).pow (n + 1)
      simpa [F, mul_one] using h1.const_mul ((((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0)
    rw [hd.deriv]
    have hfac : (((n + 1)! : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) * (n ! : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hfac, sub_zero, smul_eq_mul, smul_eq_mul]
    field_simp [hn1, hnf]
  simp_rw [hterm_deriv] at hderiv_sum
  have hval : deriv (fun w => ∑' n : ℕ, F n w) z = f z :=
    hderiv_sum.unique (Complex.hasSum_taylorSeries_of_entire hf 0 z)
  have hda : HasDerivAt (fun w => ∑' n : ℕ, F n w) (f z) z := by
    rw [← hval]
    exact (hdiff_sum.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball1)).hasDerivAt
  exact hda.const_add v0

lemma exists_entire_log {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (hne : ∀ z, Q z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, Complex.exp (h z) = Q z := by
  have hld : Differentiable ℂ (fun z => deriv Q z / Q z) :=
    (hQ.deriv).div hQ hne
  let h := antiderivEntire (fun z => deriv Q z / Q z) (Complex.log (Q 0))
  have hh_deriv : ∀ z, HasDerivAt h (deriv Q z / Q z) z :=
    fun z => antiderivEntire_hasDerivAt hld _ z
  have hh_diff : Differentiable ℂ h := fun z => (hh_deriv z).differentiableAt
  have hconst : ∀ z, Q z * Complex.exp (-h z) = 1 := by
    have hQderiv : ∀ z, HasDerivAt (fun w => Q w * Complex.exp (-h w)) 0 z := fun z => by
      have hE : HasDerivAt (fun w => Complex.exp (-h w))
          (Complex.exp (-h z) * -(deriv Q z / Q z)) z :=
        ((hh_deriv z).neg).cexp
      have hm : HasDerivAt (fun w => Q w * Complex.exp (-h w))
          (deriv Q z * Complex.exp (-h z) + Q z * (Complex.exp (-h z) * -(deriv Q z / Q z))) z :=
        (hQ z).hasDerivAt.mul hE
      have hz0 : deriv Q z * Complex.exp (-h z) +
          Q z * (Complex.exp (-h z) * -(deriv Q z / Q z)) = 0 := by
        have hqz := hne z
        field_simp [hqz]; ring
      exact hm.congr_deriv hz0
    intro z
    have h0 := is_const_of_deriv_eq_zero (fun w => (hQderiv w).differentiableAt)
      (fun w => (hQderiv w).deriv) z 0
    rw [h0]
    have hh0 : h 0 = Complex.log (Q 0) := by simp [h, antiderivEntire]
    rw [hh0, Complex.exp_neg, Complex.exp_log (hne 0), mul_inv_cancel₀ (hne 0)]
  refine ⟨h, hh_diff, fun z => ?_⟩
  have h1 := hconst z
  calc
    Complex.exp (h z) = 1 * Complex.exp (h z) := (one_mul _).symm
    _ = (Q z * Complex.exp (-h z)) * Complex.exp (h z) := by rw [h1]
    _ = Q z * (Complex.exp (-h z) * Complex.exp (h z)) := by ring
    _ = Q z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm]
    have hne : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
          (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ => by
      have h1 : HasDerivAt (fun x : ℝ => (m : ℂ) * (x : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        have h2 := (h0.const_mul (m : ℂ)).mul_const Complex.I
        simpa [mul_one] using h2
      have h3 := h1.cexp.div_const ((m : ℂ) * Complex.I)
      have h4 : Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) * ((m : ℂ) * Complex.I) /
          ((m : ℂ) * Complex.I) = Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) :=
        mul_div_cancel_right₀ _ hne
      exact h3.congr_deriv h4
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))
        volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp ((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have : (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h2pi]; simp

/-- Elementary Borel-Caratheodory coefficient bound via Fourier orthogonality on a circle. -/
lemma norm_taylor_coeff_le_of_re_le {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (c : ℂ) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ θ : ℝ, (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re ≤ M)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖(n ! : ℂ)⁻¹ * iteratedDeriv n h c‖ * R ^ n ≤ 2 * (M - (h c).re) := by
  let a : ℕ → ℂ := fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k h c
  have hsumR : Summable (fun k : ℕ => ‖a k‖ * R ^ k) := by
    have h2R : Summable (fun k : ℕ => ‖a k * ((2 * R : ℝ) : ℂ) ^ k‖) := by
      have hts := (Complex.hasSum_taylorSeries_of_entire hh c (c + ((2 * R : ℝ) : ℂ))).summable
      have hts' : Summable (fun k : ℕ => a k * ((2 * R : ℝ) : ℂ) ^ k) := by
        refine hts.congr fun k => ?_
        simp [a, smul_eq_mul]; ring
      have hts2 := (Complex.hasSum_taylorSeries_of_entire hh c (c + ((4 * R : ℝ) : ℂ))).summable
      have hts2' : Summable (fun k : ℕ => a k * ((4 * R : ℝ) : ℂ) ^ k) := by
        refine hts2.congr fun k => ?_
        simp [a, smul_eq_mul]; ring
      have htend : Tendsto (fun k : ℕ => ‖a k * ((4 * R : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) := by
        have h := (Nat.cofinite_eq_atTop ▸ hts2'.tendsto_cofinite_zero).norm
        simpa only [norm_zero] using h
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
      let b : ℕ → ℝ := fun k => ‖a k‖ * (4 * R) ^ k
      have hne_rng : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      let B : ℝ := max 1 ((Finset.range (N + 1)).sup' hne_rng b)
      have hB : ∀ k : ℕ, ‖a k‖ * (4 * R) ^ k ≤ B := fun k => by
        by_cases hk : k < N + 1
        · exact le_trans (Finset.le_sup' b (Finset.mem_range.mpr hk)) (le_max_right _ _)
        · have h1 := hN k (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
          have h2 : ‖a k‖ * (4 * R) ^ k = ‖a k * ((4 * R : ℝ) : ℂ) ^ k‖ := by
            symm; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          rw [h2]; exact le_trans h1.le (le_max_left _ _)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left B)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hpow : (2 * R) ^ k = (4 * R) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB k) (by positivity)
    refine h2R.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    have hrhs : ‖a k * ((2 * R : ℝ) : ℂ) ^ k‖ = ‖a k‖ * (2 * R) ^ k := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (by linarith) k) (norm_nonneg _)
  have hseries : ∀ θ : ℝ,
      h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∑' k : ℕ, a k * (R : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := fun θ => by
    have h1 := (Complex.hasSum_taylorSeries_of_entire hh c
      (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).tsum_eq.symm
    rw [h1]
    refine tsum_congr fun k => ?_
    rw [add_sub_cancel_left, smul_eq_mul, smul_eq_mul, mul_pow, ← Complex.exp_nat_mul]
    dsimp [a]; ring_nf
  have hnorm_exp : ∀ (m : ℤ) (θ : ℝ), ‖Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
    intro m θ
    have : (m : ℂ) * (θ : ℂ) * Complex.I = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hint_pos : ∀ m : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * a m * (R : ℂ) ^ m := by
    intro m
    let F : ℕ → ℝ → ℂ := fun k θ =>
      a k * (R : ℂ) ^ k * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    have hcongr : ∀ θ : ℝ,
        h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) = ∑' k : ℕ, F k θ := fun θ => by
      rw [hseries θ, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      dsimp [F]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hcongr]
    have hint_tsum : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, F k θ =
        ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine (hasSum_integral_of_summable_integral_norm (F := F)
        (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) (fun k => ?_) ?_).tsum_eq.symm
      · exact (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) 0 (2 * Real.pi)).1
      · refine (hsumR.mul_left (2 * Real.pi)).of_nonneg_of_le
          (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
        have hconst : ∀ θ : ℝ, ‖F k θ‖ = ‖a k‖ * R ^ k := fun θ => by
          dsimp [F]
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
            hnorm_exp _ θ, mul_one]
        simp_rw [hconst]
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal (by positivity)]
    rw [hint_tsum]
    have hterm : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ =
        if k = m then (2 * Real.pi : ℂ) * a m * (R : ℂ) ^ m else 0 := fun k => by
      dsimp [F]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      by_cases hkm : k = m
      · subst hkm; simp; ring
      · have hne : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
        simp [hne, hkm]
    simp_rw [hterm, tsum_ite_eq]
  have hint_neg :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
    let G : ℕ → ℝ → ℂ := fun k θ =>
      starRingEnd ℂ (a k) * (R : ℂ) ^ k *
        Complex.exp (((-((k : ℤ) + (n : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    have hcongr : ∀ θ : ℝ,
        starRingEnd ℂ (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) = ∑' k : ℕ, G k θ := fun θ => by
      rw [hseries θ]
      have hsθ : Summable (fun k : ℕ => a k * (R : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) := by
        refine Summable.of_norm_bounded hsumR fun k => ?_
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
          show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hconj_tsum : starRingEnd ℂ (∑' k : ℕ, a k * (R : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
          ∑' k : ℕ, starRingEnd ℂ (a k * (R : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) :=
        (hsθ.hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq.symm
      rw [hconj_tsum, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      dsimp [G]
      simp only [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj,
        map_natCast, Complex.conj_I]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hcongr]
    have hint_tsum : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, G k θ =
        ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), G k θ := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine (hasSum_integral_of_summable_integral_norm (F := G)
        (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) (fun k => ?_) ?_).tsum_eq.symm
      · exact (Continuous.intervalIntegrable (by dsimp [G]; fun_prop) 0 (2 * Real.pi)).1
      · refine (hsumR.mul_left (2 * Real.pi)).of_nonneg_of_le
          (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
        have hconst : ∀ θ : ℝ, ‖G k θ‖ = ‖a k‖ * R ^ k := fun θ => by
          dsimp [G]
          rw [norm_mul, norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hR.le, hnorm_exp _ θ, mul_one]
        simp_rw [hconst]
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal (by positivity)]
    rw [hint_tsum]
    have hall0 : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), G k θ = 0 := fun k => by
      dsimp [G]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      have hne : -((k : ℤ) + (n : ℤ)) ≠ 0 := by omega
      rw [if_neg hne, mul_zero]
    simp [hall0]
  -- Combine hint_pos n and hint_neg to extract Re(h)
  have hcont_h : Continuous (fun θ : ℝ => h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hh.continuous.comp (by fun_prop)
  have hint_M : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (M : ℂ) * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_exp_int_mul_I (-(n : ℤ))
    have hne : -(n : ℤ) ≠ 0 := by omega
    rw [if_neg hne] at h1
    have h2 : (fun θ : ℝ => Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) =
        (fun θ : ℝ => Complex.exp (((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
      ext θ; congr 1; push_cast; ring
    rw [h2, h1, mul_zero]
  have hint_re_n : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((M - (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
        Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) =
      -(Real.pi : ℂ) * a n * (R : ℂ) ^ n := by
    have hsub : ∀ θ : ℝ,
        ((M - (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) =
        (M : ℂ) * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) -
          (1 / 2 : ℂ) * (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) +
          starRingEnd ℂ (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := fun θ => by
      have hre := Complex.add_conj (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      push_cast at hre ⊢
      linear_combination (1 / 2 : ℂ) * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) * hre
    simp_rw [hsub]
    have hi1 : IntervalIntegrable (fun θ : ℝ => (M : ℂ) * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)))
        volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ => h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (hcont_h.mul (by fun_prop)) _ _
    have hi3 : IntervalIntegrable (fun θ : ℝ => starRingEnd ℂ (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable ((Complex.continuous_conj.comp hcont_h).mul (by fun_prop)) _ _
    rw [intervalIntegral.integral_sub hi1 ((hi2.add hi3).const_mul _),
      hint_M, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi2 hi3,
      hint_pos n, hint_neg]
    ring
  -- Mean value of Re(h) on the circle equals Re(h(c))
  have hint_re_0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (M - (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) =
      2 * Real.pi * (M - (h c).re) := by
    have h0 := hint_pos 0
    simp only [Nat.cast_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, pow_zero, a,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero] at h0
    have h0re : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re = 2 * Real.pi * (h c).re := by
      have hch : IntervalIntegrable
          (fun θ : ℝ => h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
        hcont_h.intervalIntegrable 0 (2 * Real.pi)
      have hcomp := Complex.reCLM.intervalIntegral_comp_comm hch
      rw [h0] at hcomp
      simpa using hcomp
    have hci : IntervalIntegrable (fun _ : ℝ => M) volume 0 (2 * Real.pi) := intervalIntegrable_const
    have hcont_re : Continuous (fun θ : ℝ => (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) :=
      Complex.continuous_re.comp hcont_h
    have hcre : IntervalIntegrable
        (fun θ : ℝ => (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) volume 0 (2 * Real.pi) :=
      hcont_re.intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_sub hci hcre,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, h0re]
    ring
  have hnorm_bound : Real.pi * (‖a n‖ * R ^ n) ≤ 2 * Real.pi * (M - (h c).re) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ : ℝ =>
        ((M - (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) (by positivity)
    rw [hint_re_n] at h1
    have hlhs : ‖-(Real.pi : ℂ) * a n * (R : ℂ) ^ n‖ = Real.pi * (‖a n‖ * R ^ n) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_assoc]
    have hrhs : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖((M - (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ =
        2 * Real.pi * (M - (h c).re) := by
      rw [← hint_re_0]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hnn : 0 ≤ M - (h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
        linarith [hM θ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
        show -((n : ℂ) * (θ : ℂ) * Complex.I) = (((-(n : ℝ)) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith
  nlinarith [Real.pi_pos]

/- ### Step 4: 1D Pigeonhole on [X, 2 * X] and discrete zeros -/

lemma pigeonhole_radius {X : ℝ} (hX : 0 < X) (S : Finset ℝ) :
    ∃ R ∈ Set.Icc X (2 * X), ∀ g ∈ S, X / (2 * (S.card + 1 : ℝ)) ≤ |R - g| := by
  let M : ℕ := S.card
  let Rpt : ℕ → ℝ := fun j => X + ((2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ))) * X
  let δ : ℝ := X / (2 * (M + 1 : ℝ))
  have hM1 : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hδpos : 0 < δ := by positivity
  have hmem : ∀ j ∈ Finset.range (M + 1), Rpt j ∈ Set.Icc X (2 * X) := by
    intro j hj
    have hjlt : j < M + 1 := Finset.mem_range.mp hj
    have hjle : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j ≤ M by omega)
    constructor
    · dsimp [Rpt]
      have : 0 ≤ (2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ)) * X := by positivity
      linarith
    · dsimp [Rpt]
      have hfrac : (2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
  have hsep : ∀ j1 j2 : ℕ, j1 ≠ j2 → 2 * δ ≤ |Rpt j1 - Rpt j2| := by
    intro j1 j2 hne
    have hdiff : Rpt j1 - Rpt j2 = (((j1 : ℝ) - (j2 : ℝ)) / (M + 1 : ℝ)) * X := by
      dsimp [Rpt]; field_simp [hM1.ne']; ring
    rw [hdiff, abs_mul, abs_div, abs_of_pos hM1, abs_of_pos hX]
    have habs : (1 : ℝ) ≤ |(j1 : ℝ) - (j2 : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : (j1 : ℝ) + 1 ≤ (j2 : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (j2 : ℝ) + 1 ≤ (j1 : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]
        linarith
    dsimp [δ]
    have h2δ : 2 * (X / (2 * (M + 1 : ℝ))) = (1 / (M + 1 : ℝ)) * X := by field_simp [hM1.ne']
    rw [h2δ]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs hM1.le) hX.le
  -- Every g ∈ S is within < δ of at most one j ∈ range (M + 1)
  let bad := (Finset.range (M + 1)).filter (fun j => ∃ g ∈ S, |Rpt j - g| < δ)
  have hbad_card : bad.card ≤ S.card := by
    have hchoose : ∀ j ∈ bad, ∃ g ∈ S, |Rpt j - g| < δ := fun j hj => (Finset.mem_filter.mp hj).2
    classical
    let f : ℕ → ℝ := fun j => if hj : j ∈ bad then (hchoose j hj).choose else 0
    refine Finset.card_le_card_of_injOn f (fun j hj => ?_) (fun j1 hj1 j2 hj2 heq => ?_)
    · simp only [Finset.mem_coe] at hj ⊢
      dsimp [f]; rw [dif_pos hj]; exact (hchoose j hj).choose_spec.1
    · simp only [Finset.mem_coe] at hj1 hj2
      dsimp [f] at heq
      rw [dif_pos hj1, dif_pos hj2] at heq
      by_contra hne
      have h1 := (hchoose j1 hj1).choose_spec.2
      have h2 := (hchoose j2 hj2).choose_spec.2
      rw [← heq] at h2
      have htri : |Rpt j1 - Rpt j2| ≤ |Rpt j1 - (hchoose j1 hj1).choose| +
          |Rpt j2 - (hchoose j1 hj1).choose| := by
        have := abs_sub_le (Rpt j1) (hchoose j1 hj1).choose (Rpt j2)
        rwa [abs_sub_comm (hchoose j1 hj1).choose (Rpt j2)] at this
      have hs := hsep j1 j2 hne
      linarith
  have hlt : bad.card < (Finset.range (M + 1)).card := by
    rw [Finset.card_range]; dsimp [M]; omega
  obtain ⟨j, hj_mem, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨Rpt j, hmem j hj_mem, fun g hg => ?_⟩
  by_contra hlt'
  push Not at hlt'
  exact hj_not (Finset.mem_filter.mpr ⟨hj_mem, g, hg, hlt'⟩)

lemma finite_zeros_on_Ioc (T : ℝ) :
    Set.Finite {g : ℝ | 0 < g ∧ g ≤ T ∧ zetaReg (1 / 2 + (g : ℂ) * Complex.I) = 0} := by
  let K : Set ℂ := (fun g : ℝ => (1 / 2 : ℂ) + (g : ℂ) * Complex.I) '' Set.Icc 0 T
  have hK_compact : IsCompact K := isCompact_Icc.image (by fun_prop)
  let Z : Set ℂ := {z ∈ K | zetaReg z = 0}
  have hZ_closed : IsClosed Z :=
    hK_compact.isClosed.inter (isClosed_eq zetaReg_differentiable.continuous continuous_const)
  have hZ_compact : IsCompact Z := hK_compact.of_isClosed_subset hZ_closed (Set.sep_subset K _)
  have hZ_discrete : ∀ z ∈ Z, ∃ U ∈ 𝓝 z, U ∩ Z = {z} := by
    intro z hz
    have hne_all : ¬ Set.EqOn zetaReg 0 Set.univ := fun heq =>
      zetaReg_real_ne_zero (by norm_num : (0 : ℝ) < 1) (heq (Set.mem_univ (1 : ℂ)))
    have han : AnalyticOnNhd ℂ zetaReg Set.univ :=
      zetaReg_differentiable.differentiableOn.analyticOnNhd isOpen_univ
    have hnotfreq : ¬ ∃ᶠ w in 𝓝[≠] z, zetaReg w = 0 := fun hfreq =>
      hne_all (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ z) hfreq)
    rw [Filter.not_frequently, eventually_nhdsWithin_iff] at hnotfreq
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := eventually_nhds_iff.mp hnotfreq
    refine ⟨U, hU_open.mem_nhds hzU, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hwU, hwZ⟩
      by_contra hwne
      exact hU_sub w hwU hwne hwZ.2
    · rintro rfl; exact ⟨hzU, hz⟩
  have hZ_fin : Z.Finite := by
    have hopen_cov : Z ⊆ ⋃ z : Z, interior (hZ_discrete z.1 z.2).choose := fun z hz =>
      Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.mpr (hZ_discrete z hz).choose_spec.1⟩
    obtain ⟨F, hF⟩ := hZ_compact.elim_finite_subcover
      (fun z : Z => interior (hZ_discrete z.1 z.2).choose)
      (fun z => isOpen_interior) hopen_cov
    have hsub : Z ⊆ F.image Subtype.val := by
      intro w hw
      have hwU := hF hw
      simp only [Set.mem_iUnion] at hwU
      obtain ⟨z, hzF, hwint⟩ := hwU
      have hwmem : w ∈ (hZ_discrete z.1 z.2).choose ∩ Z := ⟨interior_subset hwint, hw⟩
      rw [(hZ_discrete z.1 z.2).choose_spec.2, Set.mem_singleton_iff] at hwmem
      subst hwmem
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hzF)
    exact (F.image Subtype.val).finite_toSet.subset hsub
  have hinj : Set.InjOn (fun g : ℝ => (1 / 2 : ℂ) + (g : ℂ) * Complex.I)
      {g : ℝ | 0 < g ∧ g ≤ T ∧ zetaReg (1 / 2 + (g : ℂ) * Complex.I) = 0} := by
    intro g1 _ g2 _ heq
    have := congrArg Complex.im heq
    simpa using this
  refine Set.Finite.of_finite_image (hZ_fin.subset ?_) hinj
  rintro _ ⟨g, ⟨hg0, hgT, hgz⟩, rfl⟩
  exact ⟨⟨g, ⟨hg0.le, hgT⟩, rfl⟩, hgz⟩

lemma analyticOrderAt_finset_prod_aux {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (z : ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) z) :
    analyticOrderAt (fun w => ∏ i ∈ s, F i w) z = ∑ i ∈ s, analyticOrderAt (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
  | @insert a s ha ih =>
    have hFa : AnalyticAt ℂ (F a) z := hF a (Finset.mem_insert_self a s)
    have hFs : AnalyticAt ℂ (fun w => ∏ i ∈ s, F i w) z :=
      Finset.analyticAt_fun_prod s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hprod_eq : (fun w => ∏ i ∈ insert a s, F i w) = F a * (fun w => ∏ i ∈ s, F i w) := by
      ext w; simp [Finset.prod_insert ha]
    rw [hprod_eq, analyticOrderAt_mul hFa hFs, Finset.sum_insert ha,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

set_option maxHeartbeats 1600000 in
theorem critical_line_zero_count_param (M_param : ℝ) (hM_param : 0 < M_param)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → zetaReg s ≠ 0) :
    ∃ (T : ℝ) (Z : Finset ℝ), 2 ≤ T ∧
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ zetaReg (1 / 2 + (g : ℂ) * Complex.I) = 0) ∧
      M_param * T < ∑ g ∈ Z.filter (fun g => 1 ≤ g ∧ g ≤ T / 2),
        ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) := by
  classical
  -- Step 5a: All zeros of xiZeta lie on Re(s) = 1/2 with Im(s) ≠ 0
  have hxi_nz_off : ∀ s : ℂ, s.re ≠ 1 / 2 → xiZeta s ≠ 0 := by
    intro s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have h1s : 1 / 2 < (1 - s).re := by simp; linarith
      have hne1 : xiZeta (1 - s) ≠ 0 := by
        rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by linarith)]
        have h1sne : (1 - s) ≠ 0 := fun h => by rw [h, zero_re] at h1s; linarith
        exact mul_ne_zero (mul_ne_zero h1sne (hRH (1 - s) h1s))
          (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
      rwa [xiZeta_functional_eq] at hne1
    · rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by linarith)]
      have hsne : s ≠ 0 := fun h => by rw [h, zero_re] at hgt; linarith
      exact mul_ne_zero (mul_ne_zero hsne (hRH s hgt))
        (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
  have hxi_half_ne : xiZeta (1 / 2 : ℂ) ≠ 0 := by
    rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by norm_num)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by simpa using zetaReg_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)))
      (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
  -- Analytic orders of xiZeta and zetaReg agree on Re(s) = 1/2, and are symmetric under conjugation
  have hord_xi_eq_L : ∀ g : ℝ,
      analyticOrderAt xiZeta (1 / 2 + (g : ℂ) * Complex.I) =
      analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I) := by
    intro g
    set z : ℂ := 1 / 2 + (g : ℂ) * Complex.I
    have hre : 0 < z.re := by simp [z]
    have hev : xiZeta =ᶠ[𝓝 z] fun w => zetaReg w * (w * Complex.Gammaℝ w) := by
      refine Filter.eventually_of_mem
        ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hre) ?_
      intro w hw; rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ hw]; ring
    have hG_an : AnalyticAt ℂ (fun w => w * Complex.Gammaℝ w) z := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
      have hdiff : DifferentiableOn ℂ (fun w => w * Complex.Gammaℝ w) {w : ℂ | 0 < w.re} := by
        intro w hw
        have hw' : 0 < w.re := hw
        have hwre : 0 < (w / 2).re := by simp only [div_ofNat_re]; linarith
        have hGdiff : DifferentiableAt ℂ Complex.Gamma (w / 2) :=
          Complex.differentiableAt_Gamma _ (fun m => by
            intro hm
            have := congrArg Complex.re hm
            simp only [neg_re, natCast_re] at this
            linarith [Nat.cast_nonneg (α := ℝ) m])
        have hpi : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) w :=
          (differentiableAt_const _).cpow
            (differentiableAt_id.neg.div_const 2)
            (Or.inl (by simp; exact Real.pi_pos))
        have hcomp : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u / 2)) w :=
          hGdiff.comp w (differentiableAt_id.div_const 2)
        have hmul : DifferentiableAt ℂ
            (fun u : ℂ => u * ((Real.pi : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2))) w :=
          differentiableAt_id.fun_mul (hpi.fun_mul hcomp)
        have heq : (fun u : ℂ => u * ((Real.pi : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2))) =
            (fun u : ℂ => u * Complex.Gammaℝ u) := by
          ext u; simp [Complex.Gammaℝ_def]
        rw [heq] at hmul
        exact hmul.differentiableWithinAt
      exact (hdiff.analyticOnNhd hopen) z hre
    have hG_nz : z * Complex.Gammaℝ z ≠ 0 := by
      have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hre; linarith
      exact mul_ne_zero hz0 (Complex.Gammaℝ_ne_zero_of_re_pos hre)
    rw [analyticOrderAt_congr hev]
    change analyticOrderAt (zetaReg * fun w => w * Complex.Gammaℝ w) z = analyticOrderAt zetaReg z
    rw [analyticOrderAt_mul (zetaReg_differentiable.analyticAt z) hG_an,
      hG_an.analyticOrderAt_eq_zero.mpr hG_nz, add_zero]
  have hord_xi_ne_top : ∀ z : ℂ, analyticOrderAt xiZeta z ≠ ⊤ := by
    intro z
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hev
    have h0 := (xiZeta_differentiable.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) hev (Set.mem_univ (1 / 2 : ℂ))
    exact hxi_half_ne h0
  have hord_xi_conj : ∀ g : ℝ,
      analyticOrderAt xiZeta (1 / 2 - (g : ℂ) * Complex.I) =
      analyticOrderAt xiZeta (1 / 2 + (g : ℂ) * Complex.I) := by
    intro g
    set z : ℂ := 1 / 2 + (g : ℂ) * Complex.I
    set zc : ℂ := 1 / 2 - (g : ℂ) * Complex.I
    have hzc : starRingEnd ℂ z = zc := by
      dsimp [z, zc]
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hzc' : starRingEnd ℂ zc = z := by
      rw [← hzc, Complex.conj_conj]
    have hfin := hord_xi_ne_top z
    obtain ⟨f, hf_an, hfz, hfeq⟩ := (xiZeta_differentiable.analyticAt z).analyticOrderAt_ne_top.mp hfin
    let n := analyticOrderNatAt xiZeta z
    have hn_eq : analyticOrderAt xiZeta z = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
    let fc : ℂ → ℂ := fun w => starRingEnd ℂ (f (starRingEnd ℂ w))
    have hfc_an : AnalyticAt ℂ fc zc := by
      have hdiff_on : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w :=
        (hf_an.eventually_analyticAt).mono fun w hw => hw.differentiableAt
      obtain ⟨U, hUsub, hUopen, hzU⟩ := eventually_nhds_iff.mp hdiff_on
      have hUc_open : IsOpen (starRingEnd ℂ ⁻¹' U) := hUopen.preimage Complex.continuous_conj
      have hzcU : zc ∈ starRingEnd ℂ ⁻¹' U := by
        change starRingEnd ℂ zc ∈ U
        rwa [hzc']
      have hdiff_c : DifferentiableOn ℂ fc (starRingEnd ℂ ⁻¹' U) := fun w hw =>
        (differentiableAt_conj_comp (hUsub _ hw)).differentiableWithinAt
      exact (DifferentiableOn.analyticOnNhd hdiff_c hUc_open) zc hzcU
    have hfcz : fc zc ≠ 0 := by
      dsimp [fc]; rw [hzc']; exact (map_ne_zero (starRingEnd ℂ)).mpr hfz
    have hfeqc : ∀ᶠ w in 𝓝 zc, xiZeta w = (w - zc) ^ n • fc w := by
      have hnh : Filter.Tendsto (starRingEnd ℂ) (𝓝 zc) (𝓝 z) := by
        simpa [hzc'] using Complex.continuous_conj.tendsto zc
      filter_upwards [hnh hfeq] with w hw
      have h1 := congrArg (starRingEnd ℂ) hw
      rw [← xiZeta_conj, Complex.conj_conj, smul_eq_mul, map_mul, map_pow, map_sub,
        Complex.conj_conj, hzc] at h1
      simpa [fc, smul_eq_mul] using h1
    rw [hn_eq, (xiZeta_differentiable.analyticAt zc).analyticOrderAt_eq_natCast]
    exact ⟨fc, hfc_an, hfcz, hfeqc⟩
  -- Step 5b: Assume for contradiction that no cutoff T ≥ 2 has > 32 * T zeros on [1, T/2]
  by_contra hcontra
  have hbound_all : ∀ T : ℝ, 2 ≤ T →
      ∑ g ∈ ((finite_zeros_on_Ioc T).toFinset).filter (fun g => 1 ≤ g ∧ g ≤ T / 2),
        ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) ≤ M_param * T := by
    intro T hT
    by_contra hgt
    push Not at hgt
    exact hcontra ⟨T, (finite_zeros_on_Ioc T).toFinset, hT,
      fun g => (finite_zeros_on_Ioc T).mem_toFinset, hgt⟩
  -- Define unit annulus blocks B k = zeros in (k, k + 1]
  let B : ℕ → Finset ℝ := fun k =>
    ((finite_zeros_on_Ioc (k + 1 : ℝ)).toFinset).filter (fun g => (k : ℝ) < g)
  let mult : ℝ → ℕ := fun g => (analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I)).toNat
  have hB_mem : ∀ k g, g ∈ B k ↔ (k : ℝ) < g ∧ g ≤ (k + 1 : ℝ) ∧
      zetaReg (1 / 2 + (g : ℂ) * Complex.I) = 0 := by
    intro k g
    simp only [B, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, hle, hz⟩, hgt⟩; exact ⟨hgt, hle, hz⟩
    · rintro ⟨hgt, hle, hz⟩
      exact ⟨⟨lt_of_le_of_lt (Nat.cast_nonneg k) hgt, hle, hz⟩, hgt⟩
  have hB_disj : Pairwise (fun k1 k2 => Disjoint (B k1) (B k2)) := by
    intro k1 k2 hne
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := (hB_mem k1 g).mp hg1
    have h2 := (hB_mem k2 g).mp hg2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k1 + 1 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (k2 + 1 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hgt
      linarith
  -- Weight of block k and cumulative count Ncount K = ∑_{k < K} w k
  let w : ℕ → ℝ := fun k => ∑ g ∈ B k, (mult g : ℝ)
  let Ncount : ℕ → ℝ := fun K => ∑ k ∈ Finset.range K, w k
  have hw_nn : ∀ k, 0 ≤ w k := fun k => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hNcount_le : ∀ K : ℕ, Ncount K ≤ w 0 + (2 * M_param) * (K : ℝ) := by
    intro K
    rcases K with _ | K
    · simp [Ncount, hw_nn 0]
    · by_cases hK0 : K = 0
      · subst hK0; simp [Ncount]; linarith
      · have hK1 : 1 ≤ K := by omega
        let T : ℝ := 2 * (K + 1 : ℝ)
        have hT2 : 2 ≤ T := by
          dsimp [T]
          have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
          linarith
        have hsum_split : Ncount (K + 1) = w 0 + ∑ k ∈ Finset.Ico 1 (K + 1), w k := by
          dsimp [Ncount]
          simpa using Finset.sum_range_eq_add_Ico w (Nat.succ_pos K)
        rw [hsum_split]
        have hbi : ∑ k ∈ Finset.Ico 1 (K + 1), w k =
            ∑ g ∈ (Finset.Ico 1 (K + 1)).biUnion B, (mult g : ℝ) := by
          rw [Finset.sum_biUnion (fun a _ b _ hab => hB_disj hab)]
        have hsub : (Finset.Ico 1 (K + 1)).biUnion B ⊆
            ((finite_zeros_on_Ioc T).toFinset).filter (fun g => 1 ≤ g ∧ g ≤ T / 2) := by
          intro g hg
          obtain ⟨k, hk, hgk⟩ := Finset.mem_biUnion.mp hg
          obtain ⟨hk1, hkK⟩ := Finset.mem_Ico.mp hk
          obtain ⟨hgt, hle, hz⟩ := (hB_mem k g).mp hgk
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hk1le : (k + 1 : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast hkK
          refine ⟨⟨by linarith, by dsimp [T]; linarith, hz⟩, by linarith, by dsimp [T]; linarith⟩
        have hle_T := hbound_all T hT2
        have hle_sub : ∑ g ∈ (Finset.Ico 1 (K + 1)).biUnion B, (mult g : ℝ) ≤
            ∑ g ∈ ((finite_zeros_on_Ioc T).toFinset).filter (fun g => 1 ≤ g ∧ g ≤ T / 2),
              (mult g : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
        have hT64 : M_param * T = (2 * M_param) * ((K + 1 : ℕ) : ℝ) := by dsimp [T]; push_cast; ring
        linarith
  -- Step 5c: Tail convergence of ∑_{k ≥ K0} w k / k^2 ≤ 5 * C0 / K0
  let C0 : ℝ := w 0 + 2 * M_param + 1
  have hC0pos : 0 < C0 := by dsimp [C0]; linarith [hw_nn 0]
  have hsum_tail_bound : ∀ K0 : ℕ, 1 ≤ K0 →
      Summable (fun k : ℕ => w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2) ∧
      ∑' k : ℕ, w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2 ≤ 5 * C0 / (K0 : ℝ) := by
    intro K0 hK0
    have htel_all : ∀ m : ℕ,
        ∑ k ∈ Finset.range m, (1 / ((K0 + k : ℕ) : ℝ) - 1 / ((K0 + k + 1 : ℕ) : ℝ)) =
          1 / (K0 : ℝ) - 1 / ((K0 + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ d ihd =>
        rw [Finset.sum_range_succ, ihd]
        have hadd : K0 + (d + 1) = K0 + d + 1 := by omega
        rw [hadd]; ring
    have hpart_le : ∀ M : ℕ,
        ∑ k ∈ Finset.range M, w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2 ≤ 5 * C0 / (K0 : ℝ) := by
      intro M
      rcases M with _ | M
      · simp; positivity
      · have hstep : ∀ k : ℕ, w (K0 + k) = Ncount (K0 + k + 1) - Ncount (K0 + k) := fun k => by
          dsimp [Ncount]; rw [Finset.sum_range_succ]; ring
        have hsbp : ∑ k ∈ Finset.range (M + 1), w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2 =
            Ncount (K0 + M + 1) / ((K0 + M : ℕ) : ℝ) ^ 2 -
            Ncount K0 / (K0 : ℝ) ^ 2 +
            ∑ k ∈ Finset.range M, Ncount (K0 + k + 1) *
              (1 / ((K0 + k : ℕ) : ℝ) ^ 2 - 1 / ((K0 + k + 1 : ℕ) : ℝ) ^ 2) := by
          induction M with
          | zero => simp [hstep]; ring
          | succ m ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hstep (m + 1)]
            have hadd : K0 + (m + 1) = K0 + m + 1 := by omega
            rw [hadd]
            ring
        rw [hsbp]
        have hN_nonneg : 0 ≤ Ncount K0 / (K0 : ℝ) ^ 2 := by
          refine div_nonneg (Finset.sum_nonneg fun _ _ => hw_nn _) (sq_nonneg _)
        have hterm_top : Ncount (K0 + M + 1) / ((K0 + M : ℕ) : ℝ) ^ 2 ≤ 2 * C0 / (K0 : ℝ) := by
          have h1 := hNcount_le (K0 + M + 1)
          have hKM : (K0 : ℝ) ≤ ((K0 + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K0 M
          have hKMpos : (0 : ℝ) < ((K0 + M : ℕ) : ℝ) := by positivity
          have hnum : Ncount (K0 + M + 1) ≤ 2 * C0 * ((K0 + M : ℕ) : ℝ) := by
            have h1' : (1 : ℝ) ≤ (K0 : ℝ) + (M : ℝ) := by
              have : (1 : ℝ) ≤ ((K0 + M : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K0 + M by omega)
              simpa using this
            dsimp [C0] at *; push_cast at h1 ⊢; nlinarith [hw_nn 0]
          calc
            Ncount (K0 + M + 1) / ((K0 + M : ℕ) : ℝ) ^ 2
                ≤ (2 * C0 * ((K0 + M : ℕ) : ℝ)) / ((K0 + M : ℕ) : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = 2 * C0 / ((K0 + M : ℕ) : ℝ) := by field_simp [hKMpos.ne']
            _ ≤ 2 * C0 / (K0 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hKM
        have hsum_diff : ∑ k ∈ Finset.range M, Ncount (K0 + k + 1) *
              (1 / ((K0 + k : ℕ) : ℝ) ^ 2 - 1 / ((K0 + k + 1 : ℕ) : ℝ) ^ 2) ≤
            3 * C0 / (K0 : ℝ) := by
          have htele : ∑ k ∈ Finset.range M,
              (3 * C0) * (1 / ((K0 + k : ℕ) : ℝ) - 1 / ((K0 + k + 1 : ℕ) : ℝ)) ≤
              3 * C0 / (K0 : ℝ) := by
            rw [← Finset.mul_sum, htel_all M]
            have : 0 ≤ 1 / ((K0 + M : ℕ) : ℝ) := by positivity
            nlinarith [show (3 * C0) * (1 / (K0 : ℝ)) = 3 * C0 / (K0 : ℝ) by ring]
          refine le_trans ?_ htele
          refine Finset.sum_le_sum fun k _ => ?_
          set x : ℝ := ((K0 + k : ℕ) : ℝ)
          have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ K0 + k by omega)
          have hxpos : 0 < x := by linarith
          have hx1pos : 0 < x + 1 := by linarith
          have hN_le : Ncount (K0 + k + 1) ≤ C0 * (x + 1) := by
            have h1 := hNcount_le (K0 + k + 1)
            dsimp [C0, x] at *; push_cast at h1 ⊢; nlinarith [hw_nn 0]
          have hdiff_nn : 0 ≤ 1 / x ^ 2 - 1 / (x + 1) ^ 2 := by
            rw [sub_nonneg]; exact one_div_le_one_div_of_le (sq_pos_of_pos hxpos) (by nlinarith)
          have hcast : ((K0 + k + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
          rw [hcast]
          calc
            Ncount (K0 + k + 1) * (1 / x ^ 2 - 1 / (x + 1) ^ 2)
                ≤ (C0 * (x + 1)) * (1 / x ^ 2 - 1 / (x + 1) ^ 2) :=
                  mul_le_mul_of_nonneg_right hN_le hdiff_nn
            _ = C0 * ((2 * x + 1) / (x ^ 2 * (x + 1))) := by
                  field_simp [hxpos.ne', hx1pos.ne']; ring
            _ ≤ (3 * C0) * (1 / x - 1 / (x + 1)) := by
                  have : (3 * C0) * (1 / x - 1 / (x + 1)) = C0 * (3 / (x * (x + 1))) := by
                    field_simp [hxpos.ne', hx1pos.ne']; ring
                  rw [this]
                  refine mul_le_mul_of_nonneg_left ?_ hC0pos.le
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith
        have hadd5 : 2 * C0 / (K0 : ℝ) + 3 * C0 / (K0 : ℝ) = 5 * C0 / (K0 : ℝ) := by ring
        linarith
    have hsum : Summable (fun k : ℕ => w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2) :=
      summable_of_sum_range_le (fun k => div_nonneg (hw_nn _) (sq_nonneg _)) hpart_le
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart_le⟩
  -- Step 5d: Annulus-blocked canonical product P(s)
  let Fblk : ℕ → ℂ → ℂ := fun k s =>
    ∏ g ∈ B k, (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)
  let tailLog : ℕ → ℂ → ℂ := fun K0 s =>
    ∑' k : ℕ, ∑ g ∈ B (K0 + k), (mult g : ℂ) * Complex.log (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)
  let P : ℂ → ℂ := fun s => limUnder atTop (fun N : ℕ => ∏ k ∈ Finset.range N, Fblk k s)
  -- Local representation of P on Metric.ball (1/2) R for K0 ≥ 2 * R + 1
  have hP_local : ∀ (R : ℝ), 0 < R → ∀ (K0 : ℕ), 1 ≤ K0 → 2 * R ≤ (K0 : ℝ) →
      DifferentiableOn ℂ (tailLog K0) (Metric.ball (1 / 2 : ℂ) R) ∧
      (∀ s ∈ Metric.ball (1 / 2 : ℂ) R,
        ‖tailLog K0 s‖ ≤ 8 * C0 * R ^ 2 / (K0 : ℝ) ∧
        P s = (∏ k ∈ Finset.range K0, Fblk k s) * Complex.exp (tailLog K0 s)) := by
    intro R hR K0 hK0 h2R
    let termK : ℕ → ℂ → ℂ := fun k s =>
      ∑ g ∈ B (K0 + k), (mult g : ℂ) * Complex.log (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)
    let u : ℕ → ℝ := fun k => (3 / 2 : ℝ) * R ^ 2 * (w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2)
    have hu_sum : Summable u := (hsum_tail_bound K0 hK0).1.mul_left _
    have hratio_le : ∀ k : ℕ, ∀ g ∈ B (K0 + k), ∀ s ∈ Metric.ball (1 / 2 : ℂ) R,
        ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ 1 / 4 ∧
        ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2 := by
      intro k g hg s hs
      have hgt : ((K0 + k : ℕ) : ℝ) < g := (hB_mem (K0 + k) g).mp hg |>.1
      have hKpos : (0 : ℝ) < ((K0 + k : ℕ) : ℝ) := by positivity
      have hgpos : 0 < g := hKpos.trans hgt
      have hsR : ‖s - 1 / 2‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hnorm_eq : ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ = ‖s - 1 / 2‖ ^ 2 / g ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hgpos.le]
      rw [hnorm_eq]
      have hle_R : ‖s - 1 / 2‖ ^ 2 / g ^ 2 ≤ R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2 := by
        refine div_le_div₀ (sq_nonneg R) (pow_le_pow_left₀ (norm_nonneg _) hsR.le 2)
          (sq_pos_of_pos hKpos) (pow_le_pow_left₀ hKpos.le hgt.le 2)
      have hle_quarter : R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2 ≤ 1 / 4 := by
        have h2Rk : 2 * R ≤ ((K0 + k : ℕ) : ℝ) :=
          le_trans h2R (by exact_mod_cast Nat.le_add_right K0 k)
        rw [div_le_iff₀ (sq_pos_of_pos hKpos)]
        nlinarith
      exact ⟨hle_R.trans hle_quarter, hle_R⟩
    have hterm_le : ∀ k : ℕ, ∀ s ∈ Metric.ball (1 / 2 : ℂ) R, ‖termK k s‖ ≤ u k := by
      intro k s hs
      dsimp [termK, u]
      calc
        ‖∑ g ∈ B (K0 + k), (mult g : ℂ) * Complex.log (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)‖
            ≤ ∑ g ∈ B (K0 + k), ‖(mult g : ℂ) * Complex.log (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ g ∈ B (K0 + k), (mult g : ℝ) * ((3 / 2 : ℝ) * (R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2)) := by
              refine Finset.sum_le_sum fun g hg => ?_
              rw [norm_mul, Complex.norm_natCast]
              have ⟨hr1, hr2⟩ := hratio_le k g hg s hs
              have hlog := Complex.norm_log_one_add_half_le_self (by linarith : ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ 1 / 2)
              exact mul_le_mul_of_nonneg_left (hlog.trans (by linarith)) (Nat.cast_nonneg _)
        _ = (3 / 2 : ℝ) * R ^ 2 * (w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2) := by
              rw [← Finset.sum_mul]; dsimp [w]; ring
    have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (termK k) (Metric.ball (1 / 2 : ℂ) R) := by
      intro k s hs
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.fun_sum fun g hg => ?_
      have hgt : ((K0 + k : ℕ) : ℝ) < g := (hB_mem (K0 + k) g).mp hg |>.1
      have hgpos : 0 < g := lt_trans (by positivity) hgt
      have hre : 0 < (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2).re := by
        have hr1 := (hratio_le k g hg s hs).1
        have hre_le : |((s - 1 / 2) ^ 2 / (g : ℂ) ^ 2).re| ≤ 1 / 4 :=
          (Complex.abs_re_le_norm _).trans hr1
        have := (abs_le.mp hre_le).1
        simp only [add_re, one_re]; linarith
      have hinner : DifferentiableAt ℂ (fun z : ℂ => 1 + (z - 1 / 2) ^ 2 / (g : ℂ) ^ 2) s := by
        fun_prop
      exact (differentiableAt_const _).mul (hinner.clog (Or.inl hre))
    have hdiff_tail : DifferentiableOn ℂ (tailLog K0) (Metric.ball (1 / 2 : ℂ) R) :=
      differentiableOn_tsum_of_summable_norm hu_sum hterm_diff Metric.isOpen_ball hterm_le
    refine ⟨hdiff_tail, fun s hs => ⟨?_, ?_⟩⟩
    · have hnorm_tsum : ‖tailLog K0 s‖ ≤ ∑' k : ℕ, u k := by
        have hsum_k : Summable (fun k => termK k s) :=
          Summable.of_norm_bounded hu_sum (fun k => hterm_le k s hs)
        exact (norm_tsum_le_tsum_norm hsum_k.norm).trans
          (Summable.tsum_le_tsum (fun k => hterm_le k s hs) hsum_k.norm hu_sum)
      have hu_tsum : ∑' k : ℕ, u k ≤ 8 * C0 * R ^ 2 / (K0 : ℝ) := by
        dsimp [u]
        rw [tsum_mul_left]
        have htb := (hsum_tail_bound K0 hK0).2
        calc
          (3 / 2 : ℝ) * R ^ 2 * ∑' k : ℕ, w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2
              ≤ (3 / 2 : ℝ) * R ^ 2 * (5 * C0 / (K0 : ℝ)) :=
                mul_le_mul_of_nonneg_left htb (by positivity)
          _ ≤ 8 * C0 * R ^ 2 / (K0 : ℝ) := by
                have hpos : (0 : ℝ) ≤ C0 * R ^ 2 / (K0 : ℝ) := by positivity
                linarith [show (3 / 2 : ℝ) * R ^ 2 * (5 * C0 / (K0 : ℝ)) =
                  (15 / 2 : ℝ) * (C0 * R ^ 2 / (K0 : ℝ)) by ring,
                  show 8 * C0 * R ^ 2 / (K0 : ℝ) = 8 * (C0 * R ^ 2 / (K0 : ℝ)) by ring]
      exact hnorm_tsum.trans hu_tsum
    · -- Show partial products converge to (∏_{k < K0} Fblk k s) * exp(tailLog K0 s)
      have hsum_k : Summable (fun k => termK k s) :=
        Summable.of_norm_bounded hu_sum (fun k => hterm_le k s hs)
      have hF_eq_exp : ∀ k : ℕ, Fblk (K0 + k) s = Complex.exp (termK k s) := fun k => by
        dsimp [Fblk, termK]
        rw [Complex.exp_sum]
        refine Finset.prod_congr rfl fun g hg => ?_
        have hre : 0 < (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2).re := by
          have hr1 := (hratio_le k g hg s hs).1
          have := (abs_le.mp ((Complex.abs_re_le_norm _).trans hr1)).1
          simp only [add_re, one_re]; linarith
        have hne : 1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2 ≠ 0 := fun h => by
          rw [h, zero_re] at hre; linarith
        rw [Complex.exp_nat_mul, Complex.exp_log hne]
      have htend : Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, Fblk k s) atTop
          (𝓝 ((∏ k ∈ Finset.range K0, Fblk k s) * Complex.exp (tailLog K0 s))) := by
        have h1 : Tendsto (fun m : ℕ => (∏ k ∈ Finset.range K0, Fblk k s) *
            Complex.exp (∑ k ∈ Finset.range m, termK k s)) atTop
            (𝓝 ((∏ k ∈ Finset.range K0, Fblk k s) * Complex.exp (tailLog K0 s))) :=
          ((Complex.continuous_exp.tendsto _).comp hsum_k.hasSum.tendsto_sum_nat).const_mul _
        rw [← tendsto_add_atTop_iff_nat K0]
        refine h1.congr fun m => ?_
        rw [add_comm m K0, Finset.prod_range_add]
        congr 1
        rw [Complex.exp_sum]
        exact (Finset.prod_congr rfl fun k _ => hF_eq_exp k).symm
      exact htend.limUnder_eq
  have hP_diff : Differentiable ℂ P := by
    intro s
    let R : ℝ := ‖s - 1 / 2‖ + 1
    let K0 : ℕ := ⌈2 * R⌉₊ + 1
    have hR : 0 < R := by positivity
    have hK0 : 1 ≤ K0 := by omega
    have h2R : 2 * R ≤ (K0 : ℝ) := by
      dsimp [K0]; push_cast; linarith [Nat.le_ceil (2 * R)]
    obtain ⟨htd, hrep⟩ := hP_local R hR K0 hK0 h2R
    have hs_mem : s ∈ Metric.ball (1 / 2 : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp [R]; linarith
    have hprod_diff : Differentiable ℂ (fun z => ∏ k ∈ Finset.range K0, Fblk k z) := by
      intro z
      refine DifferentiableAt.fun_finsetProd fun k _ => ?_
      refine DifferentiableAt.fun_finsetProd fun g _ => ?_
      fun_prop
    have hev : P =ᶠ[𝓝 s] fun z => (∏ k ∈ Finset.range K0, Fblk k z) * Complex.exp (tailLog K0 z) := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs_mem) ?_
      intro z hz; exact (hrep z hz).2
    exact ((hprod_diff s).mul ((htd.differentiableAt (Metric.isOpen_ball.mem_nhds hs_mem)).cexp)).congr_of_eventuallyEq hev
  -- Step 5e: Exact order matching analyticOrderAt P z = analyticOrderAt xiZeta z for all z ∈ ℂ
  have hord_P_eq_xi : ∀ z : ℂ, analyticOrderAt P z = analyticOrderAt xiZeta z := by
    intro z
    let R : ℝ := ‖z - 1 / 2‖ + 2
    let K0 : ℕ := ⌈2 * R⌉₊ + 1
    have hR : 0 < R := by positivity
    have hK0 : 1 ≤ K0 := by omega
    have h2R : 2 * R ≤ (K0 : ℝ) := by
      dsimp [K0]; push_cast; linarith [Nat.le_ceil (2 * R)]
    obtain ⟨htd, hrep⟩ := hP_local R hR K0 hK0 h2R
    have hz_mem : z ∈ Metric.ball (1 / 2 : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp [R]; linarith
    have hevP : P =ᶠ[𝓝 z] fun w => (∏ k ∈ Finset.range K0, Fblk k w) * Complex.exp (tailLog K0 w) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_mem) fun w hw => (hrep w hw).2
    have hexp_an : AnalyticAt ℂ (fun w => Complex.exp (tailLog K0 w)) z :=
      ((htd.analyticOnNhd Metric.isOpen_ball) z hz_mem).cexp
    have hprod_an : AnalyticAt ℂ (fun w => ∏ k ∈ Finset.range K0, Fblk k w) z := by
      refine Finset.analyticAt_fun_prod _ fun k _ => ?_
      refine Finset.analyticAt_fun_prod _ fun g _ => ?_
      exact ((analyticAt_const.add (((analyticAt_id.sub analyticAt_const).pow 2).div analyticAt_const
        (by
          have hgt := (hB_mem k g).mp ‹_› |>.1
          have hgpos : 0 < g := lt_of_le_of_lt (Nat.cast_nonneg k) hgt
          exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hgpos.ne')))).pow _)
    rw [analyticOrderAt_congr hevP]
    change analyticOrderAt
      ((fun w => ∏ k ∈ Finset.range K0, Fblk k w) * (fun w => Complex.exp (tailLog K0 w))) z = _
    rw [analyticOrderAt_mul hprod_an hexp_an,
      hexp_an.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _), add_zero]
    -- Compute order of finite product of (1 + (w - 1/2)^2 / g^2)^(mult g) at z
    have hfactor_ord : ∀ k ∈ Finset.range K0, ∀ g ∈ B k,
        analyticOrderAt (fun w : ℂ => (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z =
          if z = 1 / 2 + (g : ℂ) * Complex.I ∨ z = 1 / 2 - (g : ℂ) * Complex.I then (mult g : ℕ∞) else 0 := by
      intro k _ g hg
      have hgt := (hB_mem k g).mp hg |>.1
      have hgpos : 0 < g := lt_of_le_of_lt (Nat.cast_nonneg k) hgt
      have hgne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgpos.ne'
      have hfac_eq : (fun w : ℂ => 1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) =
          (fun _ : ℂ => ((g : ℂ) ^ 2)⁻¹) *
            ((fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I)) *
             (fun w : ℂ => w - (1 / 2 - (g : ℂ) * Complex.I))) := by
        ext w; simp only [Pi.mul_apply]; field_simp [hgne]; ring_nf; simp [Complex.I_sq]
      have han_base : AnalyticAt ℂ (fun w : ℂ => 1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) z := by
        rw [hfac_eq]
        exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).mul
          (analyticAt_id.sub analyticAt_const))
      change analyticOrderAt ((fun w : ℂ => 1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z = _
      rw [analyticOrderAt_pow han_base]
      rw [hfac_eq]
      have h1 : AnalyticAt ℂ (fun _ : ℂ => ((g : ℂ) ^ 2)⁻¹) z := analyticAt_const
      have h2 : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I)) z := by fun_prop
      have h3 : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 - (g : ℂ) * Complex.I)) z := by fun_prop
      rw [analyticOrderAt_mul h1 (h2.mul h3), h1.analyticOrderAt_eq_zero.mpr (inv_ne_zero (pow_ne_zero 2 hgne)),
        zero_add, analyticOrderAt_mul h2 h3]
      have hne_pm : (1 / 2 : ℂ) + (g : ℂ) * Complex.I ≠ 1 / 2 - (g : ℂ) * Complex.I := by
        intro heq
        have := congrArg Complex.im heq
        simp at this; linarith
      have hord_lin : ∀ a : ℂ, analyticOrderAt (fun w : ℂ => w - a) a = 1 := fun a => by
        have hlin : AnalyticAt ℂ (fun w : ℂ => w - a) a := by fun_prop
        change analyticOrderAt (fun w : ℂ => w - a) a = ((1 : ℕ) : ℕ∞)
        rw [hlin.analyticOrderAt_eq_natCast]
        exact ⟨fun _ => 1, analyticAt_const, one_ne_zero,
          Filter.Eventually.of_forall fun w => by simp [smul_eq_mul]⟩
      by_cases hp : z = 1 / 2 + (g : ℂ) * Complex.I
      · subst hp
        rw [if_pos (Or.inl rfl)]
        have ho1 : analyticOrderAt (fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I))
            (1 / 2 + (g : ℂ) * Complex.I) = 1 := hord_lin _
        have ho2 : analyticOrderAt (fun w : ℂ => w - (1 / 2 - (g : ℂ) * Complex.I))
            (1 / 2 + (g : ℂ) * Complex.I) = 0 :=
          h3.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne_pm)
        rw [ho1, ho2, add_zero, nsmul_eq_mul, mul_one]
      · by_cases hm : z = 1 / 2 - (g : ℂ) * Complex.I
        · subst hm
          rw [if_pos (Or.inr rfl)]
          have ho1 : analyticOrderAt (fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I))
              (1 / 2 - (g : ℂ) * Complex.I) = 0 :=
            h2.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne_pm.symm)
          have ho2 : analyticOrderAt (fun w : ℂ => w - (1 / 2 - (g : ℂ) * Complex.I))
              (1 / 2 - (g : ℂ) * Complex.I) = 1 := hord_lin _
          rw [ho1, ho2, zero_add, nsmul_eq_mul, mul_one]
        · rw [if_neg (by tauto)]
          rw [h2.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hp),
            h3.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hm), add_zero, smul_zero]
    -- Expand analyticOrderAt of the double finite product
    have hprod_ord : analyticOrderAt (fun w => ∏ k ∈ Finset.range K0, Fblk k w) z =
        ∑ k ∈ Finset.range K0, ∑ g ∈ B k,
          if z = 1 / 2 + (g : ℂ) * Complex.I ∨ z = 1 / 2 - (g : ℂ) * Complex.I then (mult g : ℕ∞) else 0 := by
      have han_fac : ∀ k : ℕ, ∀ g ∈ B k,
          AnalyticAt ℂ (fun w : ℂ => (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z := by
        intro k g hg
        have hgpos : 0 < g := lt_of_le_of_lt (Nat.cast_nonneg k) ((hB_mem k g).mp hg).1
        exact ((analyticAt_const.add (((analyticAt_id.sub analyticAt_const).pow 2).div analyticAt_const
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hgpos.ne')))).pow _)
      have hFblk_an : ∀ k ∈ Finset.range K0, AnalyticAt ℂ (Fblk k) z := fun k _ =>
        Finset.analyticAt_fun_prod (B k) (han_fac k)
      rw [analyticOrderAt_finset_prod_aux (Finset.range K0) Fblk z hFblk_an]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hinner := analyticOrderAt_finset_prod_aux (B k)
        (fun g w => (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z (han_fac k)
      change analyticOrderAt (fun w => ∏ g ∈ B k, (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z = _
      rw [hinner]
      exact Finset.sum_congr rfl fun g hg => hfactor_ord k hk g hg
    rw [hprod_ord]
    -- Now compare with analyticOrderAt xiZeta z by cases on whether xiZeta z = 0
    by_cases hxz : xiZeta z = 0
    · have hzre : z.re = 1 / 2 := by
        by_contra hne; exact hxi_nz_off z hne hxz
      have hzim_ne : z.im ≠ 0 := by
        intro h0
        have hz_half : z = 1 / 2 := Complex.ext (by simpa using hzre) (by simpa using h0)
        exact hxi_half_ne (hz_half ▸ hxz)
      let g0 : ℝ := |z.im|
      have hg0_pos : 0 < g0 := abs_pos.mpr hzim_ne
      have hg0_lt_K0 : g0 < (K0 : ℝ) := by
        have h1 : g0 = ‖z - 1 / 2‖ := by
          have : z - 1 / 2 = ((z.im : ℂ) * Complex.I) := Complex.ext (by simp [hzre]) (by simp)
          rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        dsimp [R, K0] at h2R ⊢; linarith
      have hz_eq_pm : z = 1 / 2 + (g0 : ℂ) * Complex.I ∨ z = 1 / 2 - (g0 : ℂ) * Complex.I := by
        rcases lt_or_gt_of_ne hzim_ne with him | him
        · right
          apply Complex.ext <;> simp [hzre, g0, abs_of_neg him]
        · left
          apply Complex.ext <;> simp [hzre, g0, abs_of_pos him]
      have hxi_g0 : xiZeta (1 / 2 + (g0 : ℂ) * Complex.I) = 0 := by
        rcases hz_eq_pm with h | h
        · rwa [← h]
        · have hzc : starRingEnd ℂ z = 1 / 2 + (g0 : ℂ) * Complex.I := by
            rw [h]
            simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
            ring
          rw [← hzc, xiZeta_conj, hxz, _root_.map_zero]
      have hL_g0 : zetaReg (1 / 2 + (g0 : ℂ) * Complex.I) = 0 := by
        have hre0 : 0 < (1 / 2 + (g0 : ℂ) * Complex.I).re := by simp
        rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ hre0] at hxi_g0
        have hne1 : (1 / 2 + (g0 : ℂ) * Complex.I) ≠ 0 := fun h => by rw [h, zero_re] at hre0; linarith
        have hne2 : Complex.Gammaℝ (1 / 2 + (g0 : ℂ) * Complex.I) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre0
        rcases mul_eq_zero.mp hxi_g0 with h1 | h2
        · exact (mul_eq_zero.mp h1).resolve_left hne1
        · exact absurd h2 hne2
      -- Find the unique k0 < K0 with g0 ∈ B k0
      let k0 : ℕ := ⌈g0⌉₊ - 1
      have hk0_lt : k0 < K0 := by
        have hceil : ⌈g0⌉₊ ≤ K0 := Nat.ceil_le.mpr hg0_lt_K0.le
        have hpos : 1 ≤ ⌈g0⌉₊ := Nat.ceil_pos.mpr hg0_pos
        omega
      have hg0_in_B : g0 ∈ B k0 := by
        rw [hB_mem]
        have hpos : 1 ≤ ⌈g0⌉₊ := Nat.ceil_pos.mpr hg0_pos
        have h1 : ((⌈g0⌉₊ - 1 : ℕ) : ℝ) < g0 := by
          have := Nat.lt_ceil.mp (show ⌈g0⌉₊ - 1 < ⌈g0⌉₊ by omega)
          exact this
        have h2 : g0 ≤ (((⌈g0⌉₊ - 1 : ℕ) : ℝ) + 1) := by
          have : ((⌈g0⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈g0⌉₊ : ℝ) := by
            have : (⌈g0⌉₊ - 1) + 1 = ⌈g0⌉₊ := Nat.sub_add_cancel hpos
            exact_mod_cast this
          rw [this]; exact Nat.le_ceil g0
        exact ⟨h1, h2, hL_g0⟩
      -- Every other (k, g) contributes 0
      have huniq : ∀ k ∈ Finset.range K0, ∀ g ∈ B k,
          (z = 1 / 2 + (g : ℂ) * Complex.I ∨ z = 1 / 2 - (g : ℂ) * Complex.I) ↔
            k = k0 ∧ g = g0 := by
        intro k _ g hg
        constructor
        · intro hor
          have hgpos : 0 < g := lt_of_le_of_lt (Nat.cast_nonneg k) ((hB_mem k g).mp hg).1
          have hgeq : g = g0 := by
            rcases hor with h | h
            · have := congrArg Complex.im h; simp at this; dsimp [g0]; rw [this, abs_of_pos hgpos]
            · have := congrArg Complex.im h; simp at this; dsimp [g0]; rw [this, abs_neg, abs_of_pos hgpos]
          subst hgeq
          have hkeq : k = k0 := by
            by_contra hkne
            exact Finset.disjoint_left.mp (hB_disj hkne) hg hg0_in_B
          exact ⟨hkeq, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact hz_eq_pm
      have hsum_val : (∑ k ∈ Finset.range K0, ∑ g ∈ B k,
          if z = 1 / 2 + (g : ℂ) * Complex.I ∨ z = 1 / 2 - (g : ℂ) * Complex.I then (mult g : ℕ∞) else 0) =
          (mult g0 : ℕ∞) := by
        rw [Finset.sum_eq_single k0]
        · rw [Finset.sum_eq_single g0]
          · rw [if_pos hz_eq_pm]
          · intro g hg hgne
            rw [if_neg (fun h => hgne ((huniq k0 (Finset.mem_range.mpr hk0_lt) g hg).mp h).2)]
          · intro hnot; exact absurd hg0_in_B hnot
        · intro k hk hkne
          refine Finset.sum_eq_zero fun g hg => ?_
          rw [if_neg (fun h => hkne ((huniq k hk g hg).mp h).1)]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk0_lt) hnot
      rw [hsum_val]
      have hord_g0 : (mult g0 : ℕ∞) = analyticOrderAt xiZeta (1 / 2 + (g0 : ℂ) * Complex.I) := by
        dsimp [mult]
        rw [← hord_xi_eq_L g0, ENat.natCast_toNat (hord_xi_ne_top _)]
      rw [hord_g0]
      rcases hz_eq_pm with h | h
      · rw [h]
      · rw [h, hord_xi_conj]
    · -- xiZeta z ≠ 0: every term in the sum is 0
      rw [(xiZeta_differentiable.analyticAt z).analyticOrderAt_eq_zero.mpr hxz]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun g hg => ?_
      rw [if_neg]
      rintro (rfl | rfl)
      · have hLz := ((hB_mem k g).mp hg).2.2
        rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by simp), hLz, mul_zero, zero_mul] at hxz
        exact hxz rfl
      · have hLz := ((hB_mem k g).mp hg).2.2
        have hxi_p : xiZeta (1 / 2 + (g : ℂ) * Complex.I) = 0 := by
          rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by simp), hLz, mul_zero, zero_mul]
        have hzc : starRingEnd ℂ (1 / 2 + (g : ℂ) * Complex.I) = 1 / 2 - (g : ℂ) * Complex.I := by
          simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          ring
        rw [← hzc, xiZeta_conj, hxi_p, _root_.map_zero] at hxz
        exact hxz rfl
  -- Step 5f: Construct nowhere-zero entire quotient Q with xiZeta = P * Q and entire log h with exp h = Q
  have hP_nz_some : P (1 / 2 : ℂ) ≠ 0 := by
    intro h0
    have h1 := (hP_diff.analyticAt (1 / 2 : ℂ)).analyticOrderAt_ne_zero.mpr h0
    rw [hord_P_eq_xi, (xiZeta_differentiable.analyticAt (1 / 2 : ℂ)).analyticOrderAt_eq_zero.mpr hxi_half_ne] at h1
    exact h1 rfl
  have hord_P_ne_top : ∀ z, analyticOrderAt P z ≠ ⊤ := fun z => by
    rw [hord_P_eq_xi]; exact hord_xi_ne_top z
  have hQ_loc : ∀ z0 : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z0 ∈ U ∧
      ∃ q : ℂ → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, q z ≠ 0 ∧ xiZeta z = P z * q z := by
    intro z0
    have hfinP := hord_P_ne_top z0
    have hfinXi := hord_xi_ne_top z0
    obtain ⟨f, hf_an, hfz, hfeq⟩ := (xiZeta_differentiable.analyticAt z0).analyticOrderAt_ne_top.mp hfinXi
    obtain ⟨g, hg_an, hgz, hgeq⟩ := (hP_diff.analyticAt z0).analyticOrderAt_ne_top.mp hfinP
    have hneq_ord : analyticOrderNatAt P z0 = analyticOrderNatAt xiZeta z0 := by
      have h1 := Nat.cast_analyticOrderNatAt hfinP
      have h2 := Nat.cast_analyticOrderNatAt hfinXi
      rw [hord_P_eq_xi z0] at h1
      exact Nat.cast_injective (h1.trans h2.symm)
    let q : ℂ → ℂ := fun z => f z / g z
    have hq_an : AnalyticAt ℂ q z0 := hf_an.div hg_an hgz
    have hq_ev : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ q z ∧ q z ≠ 0 ∧ xiZeta z = P z * q z := by
      filter_upwards [hq_an.eventually_analyticAt, hq_an.continuousAt.eventually_ne (div_ne_zero hfz hgz),
        hg_an.continuousAt.eventually_ne hgz, hfeq, hgeq] with z hqa hqnz hgnz hfz' hgz'
      refine ⟨hqa.differentiableAt, hqnz, ?_⟩
      rw [hfz', hgz', hneq_ord, smul_eq_mul, smul_eq_mul]
      dsimp [q]
      field_simp [hgnz]
    obtain ⟨U, hUsub, hUopen, hz0U⟩ := eventually_nhds_iff.mp hq_ev
    exact ⟨U, hUopen, hz0U, q, fun z hz => (hUsub z hz).1.differentiableWithinAt,
      fun z hz => ⟨(hUsub z hz).2.1, (hUsub z hz).2.2⟩⟩
  let Q : ℂ → ℂ := fun z0 => (hQ_loc z0).choose_spec.2.2.choose z0
  have hQ_eq_loc : ∀ z0 : ℂ, ∀ z ∈ (hQ_loc z0).choose,
      Q z = (hQ_loc z0).choose_spec.2.2.choose z := by
    intro z0 z hz
    let q0 := (hQ_loc z0).choose_spec.2.2.choose
    let qz := (hQ_loc z).choose_spec.2.2.choose
    have hU0 := (hQ_loc z0).choose_spec.1
    have hUz := (hQ_loc z).choose_spec.1
    have hzUz := (hQ_loc z).choose_spec.2.1
    have hq0_spec := (hQ_loc z0).choose_spec.2.2.choose_spec
    have hqz_spec := (hQ_loc z).choose_spec.2.2.choose_spec
    have hP_ev_ne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
      have hanP : AnalyticOnNhd ℂ P Set.univ := hP_diff.differentiableOn.analyticOnNhd isOpen_univ
      by_contra hnot
      have hfreq : ∃ᶠ w in 𝓝[≠] z, P w = 0 := by simpa [Filter.not_eventually] using hnot
      have h0 := hanP.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ z) hfreq (Set.mem_univ (1 / 2 : ℂ))
      exact hP_nz_some h0
    have heq_punc : ∀ᶠ w in 𝓝[≠] z, qz w = q0 w := by
      filter_upwards [nhdsWithin_le_nhds ((hU0.inter hUz).mem_nhds ⟨hz, hzUz⟩), hP_ev_ne] with w hw hPw
      have h1 := (hqz_spec.2 w hw.2).2
      have h2 := (hq0_spec.2 w hw.1).2
      exact mul_left_cancel₀ hPw (h1.symm.trans h2)
    have hc1 : ContinuousAt qz z :=
      (hqz_spec.1.differentiableAt (hUz.mem_nhds hzUz)).continuousAt
    have hc2 : ContinuousAt q0 z :=
      (hq0_spec.1.differentiableAt (hU0.mem_nhds hz)).continuousAt
    exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq_punc.mono fun _ h => h.symm))
  have hQ_diff : Differentiable ℂ Q := by
    intro z0
    have hU0 := (hQ_loc z0).choose_spec.1
    have hz0 := (hQ_loc z0).choose_spec.2.1
    have hq0_diff := (hQ_loc z0).choose_spec.2.2.choose_spec.1
    refine (hq0_diff.differentiableAt (hU0.mem_nhds hz0)).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (hU0.mem_nhds hz0) (hQ_eq_loc z0)
  have hQ_nz : ∀ z, Q z ≠ 0 := fun z =>
    ((hQ_loc z).choose_spec.2.2.choose_spec.2 z (hQ_loc z).choose_spec.2.1).1
  have hxi_eq_PQ : ∀ z, xiZeta z = P z * Q z := fun z =>
    ((hQ_loc z).choose_spec.2.2.choose_spec.2 z (hQ_loc z).choose_spec.2.1).2
  obtain ⟨h, hh_diff, hh_exp⟩ := exists_entire_log hQ_diff hQ_nz
  -- Step 5g: On pigeonhole radii R ∈ [X, 2X], Re(h(1/2 + R e^{iθ})) ≤ C_tot * R * log R
  obtain ⟨Cxi, hCxipos, hCxi⟩ := norm_xiZeta_le_exp_R_log_R
  have hRe_h_pigeonhole : ∃ Ctot : ℝ, 0 < Ctot ∧ ∀ X : ℝ, 4 ≤ X →
      ∃ R ∈ Set.Icc X (2 * X), ∀ θ : ℝ,
        (h (1 / 2 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re ≤
          Ctot * R * Real.log R := by
    let Bconst : ℝ := 10 * C0 * (Real.log (200 * C0) + 1)
    have hlog200_nn : 0 ≤ Real.log (200 * C0) := Real.log_nonneg (by dsimp [C0]; linarith [hw_nn 0])
    have hBconst_nn : 0 ≤ Bconst := by dsimp [Bconst]; positivity
    let Ctot : ℝ := Cxi + 16 * C0 + Bconst + 10
    refine ⟨Ctot, by positivity, fun X hX => ?_⟩
    let K_hi : ℕ := ⌈4 * X⌉₊ + 2
    let S : Finset ℝ := (Finset.range K_hi).biUnion B
    have hS_card : (S.card : ℝ) ≤ C0 * (4 * X + 4) := by
      have h1 : (S.card : ℝ) ≤ ∑ g ∈ S, (mult g : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_le_sum fun g hg => ?_
        obtain ⟨k, _, hgk⟩ := Finset.mem_biUnion.mp hg
        have hLz := ((hB_mem k g).mp hgk).2.2
        have hord_pos : 0 < mult g := by
          dsimp [mult]
          have hne0 : analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I) ≠ 0 :=
            (zetaReg_differentiable.analyticAt _).analyticOrderAt_ne_zero.mpr hLz
          have hnetop : analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I) ≠ ⊤ := by
            rw [← hord_xi_eq_L]; exact hord_xi_ne_top _
          have hcast := ENat.natCast_toNat hnetop
          by_contra h0
          have : (analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I)).toNat = 0 := by omega
          rw [this, Nat.cast_zero] at hcast
          exact hne0 hcast.symm
        exact_mod_cast hord_pos
      have h2 : ∑ g ∈ S, (mult g : ℝ) = Ncount K_hi := by
        dsimp [S, Ncount, w]
        rw [Finset.sum_biUnion (fun a _ b _ hab => hB_disj hab)]
      have h3 := hNcount_le K_hi
      have hK_le : (K_hi : ℝ) ≤ 4 * X + 3 := by
        dsimp [K_hi]; push_cast; linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * X)).le]
      dsimp [C0] at *; nlinarith [hw_nn 0]
    obtain ⟨R, hR_Icc, hR_sep⟩ := pigeonhole_radius (by linarith : 0 < X) S
    have hRX : X ≤ R := hR_Icc.1
    have hR2X : R ≤ 2 * X := hR_Icc.2
    have hR2 : 2 ≤ R := by linarith
    have hRpos : 0 < R := by linarith
    have hlogR_ge : 1 ≤ Real.log R := by
      have hexp1 : Real.exp 1 ≤ R := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
    -- Separation bound: |R - g| ≥ 1 / (20 * C0) for all g ∈ S
    have hsep_const : ∀ g ∈ S, 1 / (20 * C0) ≤ |R - g| := fun g hg => by
      refine le_trans ?_ (hR_sep g hg)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hC01 : 1 ≤ C0 := by dsimp [C0]; linarith [hw_nn 0]
      nlinarith
    -- Apply hP_local on Metric.ball (1/2) (R + 1) with K0 = K_hi
    have hK0_ge : 2 * (R + 1) ≤ (K_hi : ℝ) := by
      dsimp [K_hi]; push_cast; linarith [Nat.le_ceil (4 * X)]
    have hK0_1 : 1 ≤ K_hi := by dsimp [K_hi]; omega
    obtain ⟨_, hrep⟩ := hP_local (R + 1) (by positivity) K_hi hK0_1 hK0_ge
    refine ⟨R, hR_Icc, fun θ => ?_⟩
    set z : ℂ := 1 / 2 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_norm : ‖z - 1 / 2‖ = R := by
      dsimp [z]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_mem : z ∈ Metric.ball (1 / 2 : ℂ) (R + 1) := by
      rw [Metric.mem_ball, dist_eq_norm, hz_norm]; linarith
    obtain ⟨htail_le, hPeq⟩ := hrep z hz_mem
    have hP_lower : Real.exp (-(16 * C0 * R + Bconst * R * Real.log R)) ≤ ‖P z‖ := by
      rw [hPeq, norm_mul, Complex.norm_exp]
      -- Lower bound the finite product ∏_{k < K_hi} |Fblk k z|
      have hfin_lower : Real.exp (-(Bconst * R * Real.log R)) ≤
          ‖∏ k ∈ Finset.range K_hi, Fblk k z‖ := by
        rw [norm_prod]
        have hprod_ge : ∀ k ∈ Finset.range K_hi,
            Real.exp (-(w k * (2 * Real.log (200 * C0 * R)))) ≤ ‖Fblk k z‖ := by
          intro k hk
          dsimp [Fblk, w]
          rw [norm_prod, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
          refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun g hg => ?_
          rw [norm_pow]
          have hgS : g ∈ S := Finset.mem_biUnion.mpr ⟨k, hk, hg⟩
          have hgt := (hB_mem k g).mp hg |>.1
          have hgpos : 0 < g := lt_of_le_of_lt (Nat.cast_nonneg k) hgt
          have hgle : g ≤ (K_hi : ℝ) := by
            have h1 := ((hB_mem k g).mp hg).2.1
            have h2 : k + 1 ≤ K_hi := Finset.mem_range.mp hk
            exact le_trans h1 (by exact_mod_cast h2)
          have hgle_R : g ≤ 5 * R := by
            have hK_le : (K_hi : ℝ) ≤ 4 * X + 3 := by
              dsimp [K_hi]; push_cast; linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * X)).le]
            linarith
          have hfac_ge : (1 / (200 * C0 * R)) ^ 2 ≤ ‖1 + (z - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ := by
            have hgne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgpos.ne'
            have hsplit : 1 + (z - 1 / 2) ^ 2 / (g : ℂ) ^ 2 =
                (((g : ℂ) + Complex.I * (z - 1 / 2)) * ((g : ℂ) - Complex.I * (z - 1 / 2))) /
                  (g : ℂ) ^ 2 := by
              field_simp [hgne]; ring_nf; simp [Complex.I_sq]; ring
            rw [hsplit, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hgpos.le]
            have htri1 : 1 / (20 * C0) ≤ ‖(g : ℂ) + Complex.I * (z - 1 / 2)‖ := by
              have h1 := abs_norm_sub_norm_le (g : ℂ) (-(Complex.I * (z - 1 / 2)))
              rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_I, one_mul, hz_norm,
                Complex.norm_real, Real.norm_of_nonneg hgpos.le, abs_sub_comm] at h1
              exact (hsep_const g hgS).trans h1
            have htri2 : 1 / (20 * C0) ≤ ‖(g : ℂ) - Complex.I * (z - 1 / 2)‖ := by
              have h1 := abs_norm_sub_norm_le (g : ℂ) (Complex.I * (z - 1 / 2))
              rw [norm_mul, Complex.norm_I, one_mul, hz_norm,
                Complex.norm_real, Real.norm_of_nonneg hgpos.le, abs_sub_comm] at h1
              exact (hsep_const g hgS).trans h1
            have hnum : (1 / (20 * C0)) ^ 2 ≤
                ‖(g : ℂ) + Complex.I * (z - 1 / 2)‖ * ‖(g : ℂ) - Complex.I * (z - 1 / 2)‖ := by
              rw [sq]; exact mul_le_mul htri1 htri2 (by positivity) (norm_nonneg _)
            have hden : g ^ 2 ≤ (5 * R) ^ 2 := pow_le_pow_left₀ hgpos.le hgle_R 2
            calc
              (1 / (200 * C0 * R)) ^ 2 ≤ (1 / (20 * C0)) ^ 2 / (5 * R) ^ 2 := by
                rw [div_pow, div_pow, one_pow, div_div]
                refine one_div_le_one_div_of_le (by positivity) ?_
                nlinarith [sq_nonneg (C0 * R)]
              _ ≤ (‖(g : ℂ) + Complex.I * (z - 1 / 2)‖ * ‖(g : ℂ) - Complex.I * (z - 1 / 2)‖) / g ^ 2 :=
                div_le_div₀ (by positivity) hnum (sq_pos_of_pos hgpos) hden
          have hexp_eq : Real.exp (-((mult g : ℝ) * (2 * Real.log (200 * C0 * R)))) =
              ((1 / (200 * C0 * R)) ^ 2) ^ (mult g) := by
            have hpos : 0 < 200 * C0 * R := by positivity
            rw [show -((mult g : ℝ) * (2 * Real.log (200 * C0 * R))) =
                (mult g : ℝ) * ((-Real.log (200 * C0 * R)) * 2) by ring,
              Real.exp_nat_mul, Real.exp_mul, Real.exp_neg, Real.exp_log hpos,
              one_div, Real.rpow_two]
          rw [hexp_eq]
          exact pow_le_pow_left₀ (by positivity) hfac_ge (mult g)
        have hprod_all := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hprod_ge
        rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul] at hprod_all
        refine le_trans (Real.exp_le_exp.mpr ?_) hprod_all
        have hN_hi : ∑ k ∈ Finset.range K_hi, w k ≤ C0 * (5 * R) := by
          have h1 := hNcount_le K_hi
          have hK_le : (K_hi : ℝ) ≤ 4 * X + 3 := by
            dsimp [K_hi]; push_cast; linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * X)).le]
          dsimp [Ncount, C0] at *; nlinarith [hw_nn 0]
        have hlog_le : Real.log (200 * C0 * R) ≤ (Real.log (200 * C0) + 1) * Real.log R := by
          rw [Real.log_mul (by positivity) hRpos.ne']
          nlinarith
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K_hi, w k := Finset.sum_nonneg fun k _ => hw_nn k
        have hlog_pos : 0 ≤ 2 * Real.log (200 * C0 * R) := by
          have : 1 ≤ 200 * C0 * R := by dsimp [C0]; nlinarith [hw_nn 0]
          linarith [Real.log_nonneg this]
        have hmul_le : (∑ k ∈ Finset.range K_hi, w k) * (2 * Real.log (200 * C0 * R)) ≤
            Bconst * R * Real.log R := by
          calc
            (∑ k ∈ Finset.range K_hi, w k) * (2 * Real.log (200 * C0 * R))
                ≤ (C0 * (5 * R)) * (2 * ((Real.log (200 * C0) + 1) * Real.log R)) :=
                  mul_le_mul hN_hi (by linarith) hlog_pos (by positivity)
            _ = Bconst * R * Real.log R := by dsimp [Bconst]; ring
        linarith
      have htail_ge : Real.exp (-(16 * C0 * R)) ≤ Real.exp (tailLog K_hi z).re := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -(tailLog K_hi z).re ≤ ‖tailLog K_hi z‖ := by
          have := (abs_le.mp (Complex.abs_re_le_norm (tailLog K_hi z))).1; linarith
        have h2 : 8 * C0 * (R + 1) ^ 2 / (K_hi : ℝ) ≤ 16 * C0 * R := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K_hi : ℝ))]
          have hstep1 : 8 * (R + 1) ^ 2 ≤ 16 * R * (K_hi : ℝ) := by nlinarith [hK0_ge, hR2]
          calc
            8 * C0 * (R + 1) ^ 2 = C0 * (8 * (R + 1) ^ 2) := by ring
            _ ≤ C0 * (16 * R * (K_hi : ℝ)) := mul_le_mul_of_nonneg_left hstep1 hC0pos.le
            _ = 16 * C0 * R * (K_hi : ℝ) := by ring
        linarith
      calc
        Real.exp (-(16 * C0 * R + Bconst * R * Real.log R))
            = Real.exp (-(Bconst * R * Real.log R)) * Real.exp (-(16 * C0 * R)) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ ‖∏ k ∈ Finset.range K_hi, Fblk k z‖ * Real.exp (tailLog K_hi z).re :=
              mul_le_mul hfin_lower htail_ge (Real.exp_pos _).le (norm_nonneg _)
    -- Now combine ‖xiZeta z‖ = ‖P z‖ * exp(Re(h z))
    have hnorm_eq : ‖xiZeta z‖ = ‖P z‖ * Real.exp (h z).re := by
      rw [hxi_eq_PQ z, ← hh_exp z, norm_mul, Complex.norm_exp]
    have hxi_up := hCxi z (by rw [hz_norm]; exact hR2)
    rw [hz_norm] at hxi_up
    have hexp_le : Real.exp (h z).re ≤ Real.exp (Ctot * R * Real.log R) := by
      have h1 : Real.exp (-(16 * C0 * R + Bconst * R * Real.log R)) *
          Real.exp (h z).re ≤ Real.exp (Cxi * R * Real.log R) := by
        calc
          _ ≤ ‖P z‖ * Real.exp (h z).re := mul_le_mul_of_nonneg_right hP_lower (Real.exp_pos _).le
          _ = ‖xiZeta z‖ := hnorm_eq.symm
          _ ≤ Real.exp (Cxi * R * Real.log R) := hxi_up
      rw [← Real.exp_add, Real.exp_le_exp] at h1
      refine Real.exp_le_exp.mpr ?_
      dsimp [Ctot]
      nlinarith [mul_le_mul_of_nonneg_left hlogR_ge (by positivity : 0 ≤ 16 * C0 * R)]
    exact Real.exp_le_exp.mp hexp_le
  -- Step 5h: Therefore iteratedDeriv n h (1/2) = 0 for all n ≥ 2, so h is linear!
  obtain ⟨Ctot, hCtot_pos, hCtot⟩ := hRe_h_pigeonhole
  have hderiv_zero : ∀ n : ℕ, 2 ≤ n → iteratedDeriv n h (1 / 2 : ℂ) = 0 := by
    intro n hn
    by_contra hne
    have hpos : 0 < ‖(n ! : ℂ)⁻¹ * iteratedDeriv n h (1 / 2 : ℂ)‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_pos (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos n)) (norm_pos_iff.mpr hne)
    let c := ‖(n ! : ℂ)⁻¹ * iteratedDeriv n h (1 / 2 : ℂ)‖
    let X : ℝ := max 4 ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c) ^ 2 + 4
    have hX4 : 4 ≤ X := by
      dsimp [X]
      linarith [sq_nonneg (max 4 ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c))]
    obtain ⟨R, hR_Icc, hRM⟩ := hCtot X hX4
    have hRX : X ≤ R := hR_Icc.1
    have hRpos : 0 < R := by linarith
    have hR1 : 1 ≤ R := by linarith
    have hcb := norm_taylor_coeff_le_of_re_le hh_diff (1 / 2 : ℂ) hRpos hRM n (by omega)
    have hRn : R ^ 2 ≤ R ^ n := by
      have : R ^ 2 * 1 ≤ R ^ 2 * R ^ (n - 2) :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hR1) (sq_nonneg R)
      rw [mul_one, ← pow_add, Nat.add_sub_cancel' hn] at this
      exact this
    have hlog_le_sqrt : Real.log R ≤ 2 * Real.sqrt R := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hRpos)
      rw [Real.log_sqrt hRpos.le] at h1
      linarith
    have hsqrt_ge : (8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c ≤ Real.sqrt R := by
      have hsq : ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c) ^ 2 ≤ R := by
        have h1 : ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c) ^ 2 ≤
            (max 4 ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
        dsimp [X] at hRX; linarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    have hlt_contra : 2 * (Ctot * R * Real.log R - (h (1 / 2 : ℂ)).re) < c * R ^ 2 := by
      have hre_le : -(h (1 / 2 : ℂ)).re ≤ |(h (1 / 2 : ℂ)).re| := neg_le_abs _
      have hR_sqrt : R = Real.sqrt R * Real.sqrt R := (Real.mul_self_sqrt hRpos.le).symm
      have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRpos
      have hsqrt_ge1 : 1 ≤ Real.sqrt R := by
        simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hR1
      have hcR : 8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4 ≤ c * Real.sqrt R := by
        have h1 := (div_le_iff₀ hpos).mp hsqrt_ge
        dsimp [c] at *; linarith
      have h1 : 2 * Ctot * R * Real.log R ≤ 4 * Ctot * R * Real.sqrt R := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_le_sqrt (by positivity : 0 ≤ 2 * Ctot * R)]
      have h2 : 2 * |(h (1 / 2 : ℂ)).re| ≤ 2 * |(h (1 / 2 : ℂ)).re| * R * Real.sqrt R := by
        have : 1 ≤ R * Real.sqrt R := by nlinarith
        nlinarith [abs_nonneg (h (1 / 2 : ℂ)).re]
      have h3 : (8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) * R * Real.sqrt R ≤ c * R ^ 2 := by
        calc
          (8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) * R * Real.sqrt R
              ≤ (c * Real.sqrt R) * R * Real.sqrt R := by
                nlinarith [mul_le_mul_of_nonneg_right hcR (by positivity : 0 ≤ R * Real.sqrt R)]
          _ = c * R * (Real.sqrt R * Real.sqrt R) := by ring
          _ = c * R ^ 2 := by rw [← hR_sqrt]; ring
      nlinarith [mul_pos hRpos hsqrt_pos]
    have hge : c * R ^ 2 ≤ c * R ^ n := mul_le_mul_of_nonneg_left hRn hpos.le
    dsimp [c] at hlt_contra hge
    linarith
  have hh_linear : ∀ z : ℂ, h z = h (1 / 2 : ℂ) + deriv h (1 / 2 : ℂ) * (z - 1 / 2) := by
    intro z
    rw [← Complex.taylorSeries_eq_of_entire hh_diff (1 / 2 : ℂ) z]
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul]; ring
    · intro k hk
      have hk2 : 2 ≤ k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
      rw [hderiv_zero k hk2, smul_zero, smul_zero]
  -- Step 5i: Exponential upper bound on ‖P(4m + 2)‖ and ‖xiZeta(4m + 2)‖ contradicts (2m)!
  have hP_exp_bound : ∃ Cp : ℝ, 0 < Cp ∧ ∀ m : ℕ, 2 ≤ m →
      ‖P ((4 * m + 2 : ℕ) : ℂ)‖ ≤ Real.exp (Cp * (m : ℝ)) := by
    have hB0_min : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 ∧ ∀ g ∈ B 0, δ0 ≤ g := by
      by_cases hne : (B 0).Nonempty
      · refine ⟨min 1 ((B 0).inf' hne id), lt_min zero_lt_one ?_, min_le_left _ _,
          fun g hg => le_trans (min_le_right _ _) (Finset.inf'_le id hg)⟩
        rw [Finset.lt_inf'_iff]
        intro g hg
        simpa using ((hB_mem 0 g).mp hg).1
      · refine ⟨1, zero_lt_one, le_rfl, fun g hg => absurd ⟨g, hg⟩ hne⟩
    obtain ⟨δ0, hδ0pos, _, hδ0⟩ := hB0_min
    let Cp : ℝ := 240 * C0 + 10 * w 0 / δ0 + 10
    refine ⟨Cp, by have := hw_nn 0; positivity, fun m hm => ?_⟩
    set s : ℂ := ((4 * m + 2 : ℕ) : ℂ)
    set r : ℝ := 4 * (m : ℝ) + 3 / 2
    have hm1 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hrpos : 0 < r := by dsimp [r]; linarith
    have hr_le : r ≤ 5 * (m : ℝ) := by dsimp [r]; linarith
    have hs_norm : ‖s - 1 / 2‖ = r := by
      have : s - 1 / 2 = (r : ℂ) := by dsimp [s, r]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
    let K0 : ℕ := ⌈2 * (r + 1)⌉₊ + 2
    have hK0_2 : 2 ≤ K0 := by dsimp [K0]; omega
    have hK0_1 : 1 ≤ K0 := by omega
    have hK0_ge : 2 * (r + 1) ≤ (K0 : ℝ) := by
      dsimp [K0]; push_cast; linarith [Nat.le_ceil (2 * (r + 1))]
    have hK0_le : (K0 : ℝ) ≤ 16 * (m : ℝ) := by
      dsimp [K0]; push_cast
      linarith [(Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * (r + 1))).le]
    obtain ⟨_, hrep⟩ := hP_local (r + 1) (by linarith) K0 hK0_1 hK0_ge
    have hs_mem : s ∈ Metric.ball (1 / 2 : ℂ) (r + 1) := by
      rw [Metric.mem_ball, dist_eq_norm, hs_norm]; linarith
    obtain ⟨htail_le, hPeq⟩ := hrep s hs_mem
    rw [hPeq, norm_mul, Complex.norm_exp, norm_prod]
    -- Bound tail
    have htail_up : (tailLog K0 s).re ≤ 24 * C0 * (m : ℝ) := by
      have h1 : (tailLog K0 s).re ≤ ‖tailLog K0 s‖ := Complex.re_le_norm _
      have h2 : 8 * C0 * (r + 1) ^ 2 / (K0 : ℝ) ≤ 4 * C0 * (r + 1) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K0 : ℝ))]
        have hstep1 : 8 * (r + 1) ^ 2 ≤ 4 * (r + 1) * (K0 : ℝ) := by nlinarith [hK0_ge, hrpos]
        calc
          8 * C0 * (r + 1) ^ 2 = C0 * (8 * (r + 1) ^ 2) := by ring
          _ ≤ C0 * (4 * (r + 1) * (K0 : ℝ)) := mul_le_mul_of_nonneg_left hstep1 hC0pos.le
          _ = 4 * C0 * (r + 1) * (K0 : ℝ) := by ring
      nlinarith [hC0pos]
    -- Split finite product into k = 0 and 1 ≤ k < K0
    rw [Finset.prod_range_eq_mul_Ico _ hK0_1]
    -- Bound k = 0 block
    have hblk0 : ‖Fblk 0 s‖ ≤ Real.exp (10 * w 0 / δ0 * (m : ℝ)) := by
      dsimp [Fblk, w]
      rw [norm_prod]
      have hsum_eq : 10 * (∑ g ∈ B 0, (mult g : ℝ)) / δ0 * (m : ℝ) =
          ∑ g ∈ B 0, (mult g : ℝ) * (10 * (m : ℝ) / δ0) := by
        rw [← Finset.sum_mul]; ring
      rw [hsum_eq, Real.exp_sum]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun g hg => ?_
      rw [norm_pow]
      have hgpos : 0 < g := lt_of_lt_of_le hδ0pos (hδ0 g hg)
      have h1 : ‖1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ 1 + (r / δ0) ^ 2 := by
        calc
          ‖1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖
              ≤ ‖(1 : ℂ)‖ + ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ := norm_add_le _ _
          _ = 1 + r ^ 2 / g ^ 2 := by
                rw [norm_one, norm_div, norm_pow, norm_pow, hs_norm, Complex.norm_real,
                  Real.norm_of_nonneg hgpos.le]
          _ ≤ 1 + r ^ 2 / δ0 ^ 2 := by
                gcongr; exact hδ0 g hg
          _ = 1 + (r / δ0) ^ 2 := by rw [div_pow]
      have h2 : 1 + (r / δ0) ^ 2 ≤ Real.exp (10 * (m : ℝ) / δ0) := by
        have hsq : 1 + (r / δ0) ^ 2 ≤ (1 + r / δ0) ^ 2 := by nlinarith [div_nonneg hrpos.le hδ0pos.le]
        have hexp1 : 1 + r / δ0 ≤ Real.exp (r / δ0) := by linarith [Real.add_one_le_exp (r / δ0)]
        have hexp2 : (1 + r / δ0) ^ 2 ≤ Real.exp (2 * (r / δ0)) := by
          rw [show 2 * (r / δ0) = r / δ0 + r / δ0 by ring, Real.exp_add, ← sq]
          exact pow_le_pow_left₀ (by positivity) hexp1 2
        have h3 : 2 * (r / δ0) ≤ 10 * (m : ℝ) / δ0 := by
          rw [show 2 * (r / δ0) = (2 * r) / δ0 by ring]
          exact div_le_div_of_nonneg_right (by linarith) hδ0pos.le
        exact hsq.trans (hexp2.trans (Real.exp_le_exp.mpr h3))
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) (mult g)
    -- Bound 1 ≤ k < K0 blocks by summation by parts
    let fl : ℕ → ℝ := fun k => Real.log (1 + r ^ 2 / (k : ℝ) ^ 2)
    have hfl_nn : ∀ k : ℕ, 0 ≤ fl k := fun k =>
      Real.log_nonneg (by linarith [div_nonneg (sq_nonneg r) (sq_nonneg (k : ℝ))])
    have hblk_pos : ∏ k ∈ Finset.Ico 1 K0, ‖Fblk k s‖ ≤
        Real.exp (∑ k ∈ Finset.Ico 1 K0, w k * fl k) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      dsimp [Fblk, w]
      rw [norm_prod, Finset.sum_mul, Real.exp_sum]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun g hg => ?_
      rw [norm_pow, Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 1 + r ^ 2 / (k : ℝ) ^ 2)]
      have hgt : (k : ℝ) < g := ((hB_mem k g).mp hg).1
      have hgpos : 0 < g := hkpos.trans hgt
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ (mult g)
      calc
        ‖1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ := norm_add_le _ _
        _ = 1 + r ^ 2 / g ^ 2 := by
              rw [norm_one, norm_div, norm_pow, norm_pow, hs_norm, Complex.norm_real,
                Real.norm_of_nonneg hgpos.le]
        _ ≤ 1 + r ^ 2 / (k : ℝ) ^ 2 := by
              gcongr
    have hsum_fl : ∑ k ∈ Finset.Ico 1 K0, w k * fl k ≤ 180 * C0 * (m : ℝ) := by
      let M : ℕ := K0 - 2
      have hK0_eq : K0 = M + 2 := by dsimp [M]; omega
      have hstep : ∀ k : ℕ, w k = Ncount (k + 1) - Ncount k := fun k => by
        dsimp [Ncount]; rw [Finset.sum_range_succ]; ring
      have hsbp : ∀ M' : ℕ, ∑ k ∈ Finset.Ico 1 (M' + 2), w k * fl k =
          Ncount (M' + 2) * fl (M' + 1) - Ncount 1 * fl 1 +
          ∑ k ∈ Finset.Ico 1 (M' + 1), Ncount (k + 1) * (fl k - fl (k + 1)) := by
        intro M'
        induction M' with
        | zero =>
          simp only [zero_add, Finset.Ico_self, Finset.sum_empty, add_zero,
            Finset.sum_Ico_succ_top (le_refl 1), hstep 1]
          ring
        | succ d ih =>
          have h1 : ∑ k ∈ Finset.Ico 1 (d + 1 + 2), w k * fl k =
              (∑ k ∈ Finset.Ico 1 (d + 2), w k * fl k) + w (d + 2) * fl (d + 2) := by
            rw [show d + 1 + 2 = (d + 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
          have h2 : ∑ k ∈ Finset.Ico 1 (d + 1 + 1), Ncount (k + 1) * (fl k - fl (k + 1)) =
              (∑ k ∈ Finset.Ico 1 (d + 1), Ncount (k + 1) * (fl k - fl (k + 1))) +
                Ncount (d + 2) * (fl (d + 1) - fl (d + 2)) := by
            rw [show d + 1 + 1 = (d + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
          rw [h1, h2, ih, hstep (d + 2)]
          ring
      rw [hK0_eq, hsbp M]
      have hN1_nn : 0 ≤ Ncount 1 * fl 1 :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => hw_nn _) (hfl_nn 1)
      have htop : Ncount (M + 2) * fl (M + 1) ≤ 17 * C0 * (m : ℝ) := by
        have hfl_top : fl (M + 1) ≤ 1 := by
          dsimp [fl]
          have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r ^ 2 / ((M + 1 : ℕ) : ℝ) ^ 2)
          have hM1 : r ≤ ((M + 1 : ℕ) : ℝ) := by
            have : (K0 : ℝ) - 1 = ((M + 1 : ℕ) : ℝ) := by
              have : M + 1 + 1 = K0 := by dsimp [M]; omega
              have hcast : ((M + 1 : ℕ) : ℝ) + 1 = (K0 : ℝ) := by exact_mod_cast this
              linarith
            linarith
          have hdiv : r ^ 2 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact pow_le_pow_left₀ hrpos.le hM1 2
          linarith
        have hN_top : Ncount (M + 2) ≤ 17 * C0 * (m : ℝ) := by
          rw [← hK0_eq]
          have h1 := hNcount_le K0
          dsimp [C0] at *; nlinarith [hw_nn 0]
        calc
          Ncount (M + 2) * fl (M + 1) ≤ (17 * C0 * (m : ℝ)) * 1 :=
            mul_le_mul hN_top hfl_top (hfl_nn _) (by positivity)
          _ = 17 * C0 * (m : ℝ) := mul_one _
      have hdiff_sum : ∑ k ∈ Finset.Ico 1 (M + 1), Ncount (k + 1) * (fl k - fl (k + 1)) ≤
          128 * C0 * (m : ℝ) := by
        have hterm_le : ∀ k ∈ Finset.Ico 1 (M + 1),
            Ncount (k + 1) * (fl k - fl (k + 1)) ≤ 8 * C0 := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          set x : ℝ := (k : ℝ)
          have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hk1
          have hxpos : 0 < x := by linarith
          have hN_k : Ncount (k + 1) ≤ C0 * (x + 1) := by
            have h1 := hNcount_le (k + 1)
            dsimp [C0, x] at *; push_cast at h1 ⊢; nlinarith [hw_nn 0]
          have hcast : ((k + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
          have hfl_diff : fl k - fl (k + 1) ≤
              r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2)) := by
            dsimp [fl]
            rw [hcast, ← Real.log_div (by positivity) (by positivity)]
            have hratio : (1 + r ^ 2 / x ^ 2) / (1 + r ^ 2 / (x + 1) ^ 2) =
                1 + r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2)) := by
              have h1 : (x : ℝ) ≠ 0 := hxpos.ne'
              have h2 : x + 1 ≠ 0 := by linarith
              have h3 : (x + 1) ^ 2 + r ^ 2 ≠ 0 := by positivity
              field_simp [h1, h2, h3]; ring
            rw [hratio]
            linarith [Real.log_le_sub_one_of_pos
              (by positivity : 0 < 1 + r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2)))]
          have hfl_nn_diff : 0 ≤ fl k - fl (k + 1) := by
            dsimp [fl]; rw [sub_nonneg]
            refine Real.log_le_log (by positivity) ?_
            gcongr; exact_mod_cast Nat.le_succ k
          calc
            Ncount (k + 1) * (fl k - fl (k + 1))
                ≤ (C0 * (x + 1)) * (r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2))) :=
                  mul_le_mul hN_k hfl_diff hfl_nn_diff (by positivity)
            _ ≤ 8 * C0 := by
                  rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < x ^ 2 * ((x + 1) ^ 2 + r ^ 2))]
                  have h1 : 2 * x + 1 ≤ 2 * (x + 1) := by linarith
                  have h2 : (x + 1) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
                  have h3 : (x + 1) * (2 * x + 1) ≤ 8 * x ^ 2 := by nlinarith
                  have h4 : r ^ 2 ≤ (x + 1) ^ 2 + r ^ 2 := by linarith [sq_nonneg (x + 1)]
                  nlinarith [mul_le_mul h3 h4 (sq_nonneg r) (by positivity)]
        calc
          ∑ k ∈ Finset.Ico 1 (M + 1), Ncount (k + 1) * (fl k - fl (k + 1))
              ≤ ∑ _k ∈ Finset.Ico 1 (M + 1), (8 * C0) := Finset.sum_le_sum hterm_le
          _ = ((Finset.Ico 1 (M + 1)).card : ℝ) * (8 * C0) := by simp
          _ ≤ (K0 : ℝ) * (8 * C0) := by
                have hc : (Finset.Ico 1 (M + 1)).card ≤ K0 := by simp; omega
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          _ ≤ (16 * (m : ℝ)) * (8 * C0) := mul_le_mul_of_nonneg_right hK0_le (by positivity)
          _ = 128 * C0 * (m : ℝ) := by ring
      have hCm_nn : 0 ≤ C0 * (m : ℝ) := by positivity
      linarith
    have hprod_tot : ‖Fblk 0 s‖ * (∏ k ∈ Finset.Ico 1 K0, ‖Fblk k s‖) * Real.exp (tailLog K0 s).re ≤
        Real.exp (Cp * (m : ℝ)) := by
      calc
        ‖Fblk 0 s‖ * (∏ k ∈ Finset.Ico 1 K0, ‖Fblk k s‖) * Real.exp (tailLog K0 s).re
            ≤ Real.exp (10 * w 0 / δ0 * (m : ℝ)) * Real.exp (180 * C0 * (m : ℝ)) *
                Real.exp (24 * C0 * (m : ℝ)) := by
              refine mul_le_mul
                (mul_le_mul hblk0 (hblk_pos.trans (Real.exp_le_exp.mpr hsum_fl))
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le)
                (Real.exp_le_exp.mpr htail_up) (Real.exp_pos _).le (by positivity)
        _ = Real.exp ((10 * w 0 / δ0 + 204 * C0) * (m : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (Cp * (m : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              dsimp [Cp]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    exact hprod_tot
  obtain ⟨Cp, hCppos, hCp⟩ := hP_exp_bound
  -- Combine with linear h(z) to get ‖xiZeta(4m+1)‖ ≤ exp(C_all * m)
  let Call : ℝ := Cp + |(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖ + 1
  have hCallpos : 0 < Call := by positivity
  have hxi_exp : ∀ m : ℕ, 2 ≤ m → ‖xiZeta ((4 * m + 2 : ℕ) : ℂ)‖ ≤ Real.exp (Call * (m : ℝ)) := by
    intro m hm
    rw [hxi_eq_PQ, ← hh_exp, norm_mul, Complex.norm_exp, hh_linear]
    have hhm : (h (1 / 2 : ℂ) + deriv h (1 / 2 : ℂ) * (((4 * m + 2 : ℕ) : ℂ) - 1 / 2)).re ≤
        (|(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖) * (m : ℝ) := by
      have hm1 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : (h (1 / 2 : ℂ)).re ≤ |(h (1 / 2 : ℂ)).re| * (m : ℝ) :=
        le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
      have h2 : (deriv h (1 / 2 : ℂ) * (((4 * m + 2 : ℕ) : ℂ) - 1 / 2)).re ≤
          5 * ‖deriv h (1 / 2 : ℂ)‖ * (m : ℝ) := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul]
        have h3 : ‖((4 * m + 2 : ℕ) : ℂ) - 1 / 2‖ ≤ 5 * (m : ℝ) := by
          have : ((4 * m + 2 : ℕ) : ℂ) - 1 / 2 = ((4 * (m : ℝ) + 3 / 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith
        calc
          ‖deriv h (1 / 2 : ℂ)‖ * ‖((4 * m + 2 : ℕ) : ℂ) - 1 / 2‖
              ≤ ‖deriv h (1 / 2 : ℂ)‖ * (5 * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
          _ = 5 * ‖deriv h (1 / 2 : ℂ)‖ * (m : ℝ) := by ring
      rw [Complex.add_re]
      linarith
    calc
      ‖P ((4 * m + 2 : ℕ) : ℂ)‖ *
          Real.exp (h (1 / 2 : ℂ) + deriv h (1 / 2 : ℂ) * (((4 * m + 2 : ℕ) : ℂ) - 1 / 2)).re
          ≤ Real.exp (Cp * (m : ℝ)) *
              Real.exp ((|(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖) * (m : ℝ)) :=
            mul_le_mul (hCp m hm) (Real.exp_le_exp.mpr hhm) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((Cp + |(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖) * (m : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Call * (m : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            dsimp [Call]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  -- Pick m large enough that π^{-(2m+1)} * m^m > exp(Call * m)
  let m0 : ℕ := ⌈2 * Real.pi ^ 3 * Real.exp Call⌉₊ + 2
  have hm0 : 2 ≤ m0 := by dsimp [m0]; omega
  have hlo : (1 / 2 : ℝ) * Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (m0 : ℝ) ^ m0 ≤
      ‖xiZeta ((4 * m0 + 2 : ℕ) : ℂ)‖ := by
    have h1 := xiZeta_real_lower_bound m0 (by omega)
    have hnn : 0 ≤ Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (m0 : ℝ) ^ m0 := by positivity
    linarith
  have hhi := hxi_exp m0 hm0
  have hm0_ge : 2 * Real.pi ^ 3 * Real.exp Call ≤ (m0 : ℝ) := by
    dsimp [m0]; push_cast
    linarith [Nat.le_ceil (2 * Real.pi ^ 3 * Real.exp Call)]
  have hcontra_num : Real.exp (Call * (m0 : ℝ)) <
      (1 / 2 : ℝ) * Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (m0 : ℝ) ^ m0 := by
    have hpi_gt1 : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have hpow_gt : (2 * Real.pi ^ 3 * Real.exp Call) ^ m0 ≤ (m0 : ℝ) ^ m0 :=
      pow_le_pow_left₀ (by positivity) hm0_ge m0
    have hlhs_eq : Real.exp (Call * (m0 : ℝ)) = (Real.exp Call) ^ m0 := by
      rw [mul_comm, Real.exp_nat_mul]
    have hpi_pow : Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (Real.pi ^ 3) ^ m0 = Real.pi ^ (m0 - 1 : ℕ) := by
      rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ Real.pi_pos.ne']
      congr 1; omega
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m0 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m0 := pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ m0)
      simpa using this
    have hpi_m1 : 1 ≤ Real.pi ^ (m0 - 1 : ℕ) := one_le_pow₀ hpi_gt1.le
    have hstrict : (Real.exp Call) ^ m0 <
        (1 / 2 : ℝ) * Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (2 * Real.pi ^ 3 * Real.exp Call) ^ m0 := by
      rw [mul_pow, mul_pow]
      have hrew : (1 / 2 : ℝ) * Real.pi ^ (-(2 * m0 + 1 : ℤ)) *
            ((2 : ℝ) ^ m0 * (Real.pi ^ 3) ^ m0 * (Real.exp Call) ^ m0) =
          ((1 / 2 : ℝ) * (2 : ℝ) ^ m0 * Real.pi ^ (m0 - 1 : ℕ)) * (Real.exp Call) ^ m0 := by
        rw [← hpi_pow]; ring
      rw [hrew]
      have hcoef : 1 < (1 / 2 : ℝ) * (2 : ℝ) ^ m0 * Real.pi ^ (m0 - 1 : ℕ) := by
        have h2m2 : (4 : ℝ) ≤ (2 : ℝ) ^ m0 := by
          have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ m0 := pow_le_pow_right₀ (by norm_num) (by dsimp [m0]; omega)
          norm_num at this; exact this
        nlinarith
      nlinarith [pow_pos (Real.exp_pos Call) m0]
    rw [hlhs_eq]
    exact lt_of_lt_of_le hstrict (mul_le_mul_of_nonneg_left hpow_gt (by positivity))
  linarith


/- ### Part B2: Uniform upper bound on ∑ m(g) / (1/4 + g^2) -/

lemma integral_circle_entire {h : ℂ → ℂ} (hh : Differentiable ℂ h) (c : ℂ)
    {R : ℝ} (hR : 0 < R) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * h c := by
  let a : ℕ → ℂ := fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k h c
  have hsumR : Summable (fun k : ℕ => ‖a k‖ * R ^ k) := by
    have h2R : Summable (fun k : ℕ => ‖a k * ((2 * R : ℝ) : ℂ) ^ k‖) := by
      have hts2 := (Complex.hasSum_taylorSeries_of_entire hh c (c + ((4 * R : ℝ) : ℂ))).summable
      have hts2' : Summable (fun k : ℕ => a k * ((4 * R : ℝ) : ℂ) ^ k) := by
        refine hts2.congr fun k => ?_
        simp [a, smul_eq_mul]; ring
      have htend : Tendsto (fun k : ℕ => ‖a k * ((4 * R : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) := by
        have h := (Nat.cofinite_eq_atTop ▸ hts2'.tendsto_cofinite_zero).norm
        simpa only [norm_zero] using h
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
      let b : ℕ → ℝ := fun k => ‖a k‖ * (4 * R) ^ k
      have hne_rng : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      let B : ℝ := max 1 ((Finset.range (N + 1)).sup' hne_rng b)
      have hB : ∀ k : ℕ, ‖a k‖ * (4 * R) ^ k ≤ B := fun k => by
        by_cases hk : k < N + 1
        · exact le_trans (Finset.le_sup' b (Finset.mem_range.mpr hk)) (le_max_right _ _)
        · have h1 := hN k (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
          have h2 : ‖a k‖ * (4 * R) ^ k = ‖a k * ((4 * R : ℝ) : ℂ) ^ k‖ := by
            symm; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          rw [h2]; exact le_trans h1.le (le_max_left _ _)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left B)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hpow : (2 * R) ^ k = (4 * R) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB k) (by positivity)
    refine h2R.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    have hrhs : ‖a k * ((2 * R : ℝ) : ℂ) ^ k‖ = ‖a k‖ * (2 * R) ^ k := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (by linarith) k) (norm_nonneg _)
  let F : ℕ → ℝ → ℂ := fun k θ =>
    a k * (R : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
  have hseries : ∀ θ : ℝ,
      h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = ∑' k : ℕ, F k θ := fun θ => by
    have h1 := (Complex.hasSum_taylorSeries_of_entire hh c
      (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).tsum_eq.symm
    rw [h1]
    refine tsum_congr fun k => ?_
    rw [add_sub_cancel_left, smul_eq_mul, smul_eq_mul, mul_pow, ← Complex.exp_nat_mul]
    dsimp [F, a]; ring_nf
  simp_rw [hseries]
  have hint_tsum : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, F k θ =
      ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine (hasSum_integral_of_summable_integral_norm (F := F)
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) (fun k => ?_) ?_).tsum_eq.symm
    · exact (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) 0 (2 * Real.pi)).1
    · refine (hsumR.mul_left (2 * Real.pi)).of_nonneg_of_le
        (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      have hconst : ∀ θ : ℝ, ‖F k θ‖ = ‖a k‖ * R ^ k := fun θ => by
        dsimp [F]
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
          show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      simp_rw [hconst]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal (by positivity)]
  rw [hint_tsum]
  have hterm : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ =
      if k = 0 then (2 * Real.pi : ℂ) * h c else 0 := fun k => by
    dsimp [F]
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_exp_int_mul_I (k : ℤ)
    simp only [Int.cast_natCast] at h1
    rw [h1]
    by_cases hk : k = 0
    · subst hk
      simp [a, iteratedDeriv_zero]
      ring
    · have hne : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk
      rw [if_neg hne, if_neg hk, mul_zero]
  simp_rw [hterm, tsum_ite_eq]

lemma norm_le_of_circle_bound {h : ℂ → ℂ} (hh : Differentiable ℂ h) (c : ℂ)
    {R B : ℝ} (hR : 0 < R)
    (hbound : ∀ θ : ℝ, ‖h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ B) :
    ‖h c‖ ≤ B := by
  have hint := integral_circle_entire hh c hR
  have h1 : ‖(2 * Real.pi : ℂ) * h c‖ ≤ 2 * Real.pi * B := by
    rw [← hint]
    calc
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi), h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), B := by
            refine intervalIntegral.integral_mono_on (by positivity) ?_ intervalIntegrable_const
              (fun θ _ => hbound θ)
            exact (hh.continuous.comp (by fun_prop)).norm.intervalIntegrable _ _
      _ = 2 * Real.pi * B := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [norm_mul, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  nlinarith [Real.pi_pos]

lemma analyticOrderAt_xiZeta_eq_zetaReg (g : ℝ) :
    analyticOrderAt xiZeta (1 / 2 + (g : ℂ) * Complex.I) =
      analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I) := by
  set z : ℂ := 1 / 2 + (g : ℂ) * Complex.I
  have hre : 0 < z.re := by simp [z]
  have hev : xiZeta =ᶠ[𝓝 z] fun w => zetaReg w * (w * Complex.Gammaℝ w) := by
    refine Filter.eventually_of_mem
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hre) ?_
    intro w hw; rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ hw]; ring
  have hG_an : AnalyticAt ℂ (fun w => w * Complex.Gammaℝ w) z := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have hdiff : DifferentiableOn ℂ (fun w => w * Complex.Gammaℝ w) {w : ℂ | 0 < w.re} := by
      intro w hw
      have hw' : 0 < w.re := hw
      have hwre : 0 < (w / 2).re := by simp only [div_ofNat_re]; linarith
      have hGdiff : DifferentiableAt ℂ Complex.Gamma (w / 2) :=
        Complex.differentiableAt_Gamma _ (fun m => by
          intro hm
          have := congrArg Complex.re hm
          simp only [neg_re, natCast_re] at this
          linarith [Nat.cast_nonneg (α := ℝ) m])
      have hpi : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) w :=
        (differentiableAt_const _).cpow
          (differentiableAt_id.neg.div_const 2)
          (Or.inl (by simp; exact Real.pi_pos))
      have hcomp : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u / 2)) w :=
        hGdiff.comp w (differentiableAt_id.div_const 2)
      have hmul : DifferentiableAt ℂ
          (fun u : ℂ => u * ((Real.pi : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2))) w :=
        differentiableAt_id.fun_mul (hpi.fun_mul hcomp)
      have heq : (fun u : ℂ => u * ((Real.pi : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2))) =
          (fun u : ℂ => u * Complex.Gammaℝ u) := by
        ext u; simp [Complex.Gammaℝ_def]
      rw [heq] at hmul
      exact hmul.differentiableWithinAt
    exact (hdiff.analyticOnNhd hopen) z hre
  have hG_nz : z * Complex.Gammaℝ z ≠ 0 := by
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hre; linarith
    exact mul_ne_zero hz0 (Complex.Gammaℝ_ne_zero_of_re_pos hre)
  rw [analyticOrderAt_congr hev]
  change analyticOrderAt (zetaReg * fun w => w * Complex.Gammaℝ w) z = analyticOrderAt zetaReg z
  rw [analyticOrderAt_mul (zetaReg_differentiable.analyticAt z) hG_an,
    hG_an.analyticOrderAt_eq_zero.mpr hG_nz, add_zero]

lemma xiZeta_zero_count_upper :
    ∃ A : ℝ, 0 < A ∧ ∀ (R : ℝ) (S : Finset ℝ), 1 ≤ R →
      (∀ g ∈ S, 0 < g ∧ g ≤ R ∧ zetaReg (1 / 2 + (g : ℂ) * Complex.I) = 0) →
      ∑ g ∈ S, ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) ≤
        A * R * Real.log (3 * R) := by
  classical
  obtain ⟨Cxi, hCxipos, hCxi⟩ := norm_xiZeta_le_exp_R_log_R
  have hxi_half_ne : xiZeta (1 / 2 : ℂ) ≠ 0 := by
    rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by norm_num)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by simpa using zetaReg_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)))
      (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
  have hxi_half_pos : 0 < ‖xiZeta (1 / 2 : ℂ)‖ := norm_pos_iff.mpr hxi_half_ne
  have hord_xi_ne_top : ∀ z : ℂ, analyticOrderAt xiZeta z ≠ ⊤ := by
    intro z
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hev
    have h0 := (xiZeta_differentiable.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) hev (Set.mem_univ (1 / 2 : ℂ))
    exact hxi_half_ne h0
  let A : ℝ := 6 * Cxi + 2 * |Real.log ‖xiZeta (1 / 2 : ℂ)‖| + 1
  refine ⟨A, by positivity, fun R S hR hS => ?_⟩
  let mult : ℝ → ℕ := fun g => (analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I)).toNat
  let P : ℂ → ℂ := fun z => ∏ g ∈ S, (z - (1 / 2 + (g : ℂ) * Complex.I)) ^ mult g
  have hP_diff : Differentiable ℂ P := fun z =>
    DifferentiableAt.fun_finsetProd fun g _ => (differentiableAt_id.sub (differentiableAt_const _)).pow _
  have hP_half_ne : P (1 / 2 : ℂ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun g hg => pow_ne_zero _ ?_
    have hg0 : 0 < g := (hS g hg).1
    intro h0
    have := congrArg Complex.im h0
    simp at this; linarith
  have hord_P_le_xi : ∀ z : ℂ, analyticOrderAt P z ≤ analyticOrderAt xiZeta z := by
    intro z
    have han_fac : ∀ g ∈ S,
        AnalyticAt ℂ (fun w : ℂ => (w - (1 / 2 + (g : ℂ) * Complex.I)) ^ mult g) z :=
      fun g _ => (analyticAt_id.sub analyticAt_const).pow _
    rw [analyticOrderAt_finset_prod_aux S _ z han_fac]
    have hfac_ord : ∀ g ∈ S,
        analyticOrderAt (fun w : ℂ => (w - (1 / 2 + (g : ℂ) * Complex.I)) ^ mult g) z =
        if z = 1 / 2 + (g : ℂ) * Complex.I then (mult g : ℕ∞) else 0 := by
      intro g _
      have hlin : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I)) z := by fun_prop
      change analyticOrderAt ((fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I)) ^ mult g) z = _
      rw [analyticOrderAt_pow hlin]
      by_cases hzg : z = 1 / 2 + (g : ℂ) * Complex.I
      · subst hzg
        rw [if_pos rfl]
        have h1 : analyticOrderAt (fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I))
            (1 / 2 + (g : ℂ) * Complex.I) = ((1 : ℕ) : ℕ∞) := by
          have hlin' : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I))
              (1 / 2 + (g : ℂ) * Complex.I) := by fun_prop
          rw [hlin'.analyticOrderAt_eq_natCast]
          exact ⟨fun _ => 1, analyticAt_const, one_ne_zero,
            Filter.Eventually.of_forall fun w => by simp [smul_eq_mul]⟩
        rw [h1, Nat.cast_one, nsmul_eq_mul, mul_one]
      · rw [if_neg hzg, hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hzg), smul_zero]
    rw [Finset.sum_congr rfl hfac_ord]
    by_cases hex : ∃ g ∈ S, z = 1 / 2 + (g : ℂ) * Complex.I
    · obtain ⟨g0, hg0S, rfl⟩ := hex
      have hsum_eq : (∑ g ∈ S, if (1 / 2 : ℂ) + (g0 : ℂ) * Complex.I = 1 / 2 + (g : ℂ) * Complex.I
          then (mult g : ℕ∞) else 0) = (mult g0 : ℕ∞) := by
        rw [Finset.sum_eq_single g0]
        · rw [if_pos rfl]
        · intro g _ hne
          rw [if_neg]
          intro heq
          have := congrArg Complex.im heq
          simp at this
          exact hne this.symm
        · intro hnot; exact absurd hg0S hnot
      rw [hsum_eq]
      dsimp [mult]
      rw [← analyticOrderAt_xiZeta_eq_zetaReg g0, ENat.natCast_toNat (hord_xi_ne_top _)]
    · push Not at hex
      have hsum0 : (∑ g ∈ S, if z = 1 / 2 + (g : ℂ) * Complex.I then (mult g : ℕ∞) else 0) = 0 :=
        Finset.sum_eq_zero fun g hg => if_neg (hex g hg)
      rw [hsum0]
      exact bot_le
  have hord_P_ne_top : ∀ z : ℂ, analyticOrderAt P z ≠ ⊤ := fun z htop => by
    have hle := hord_P_le_xi z
    rw [htop] at hle
    exact hord_xi_ne_top z (top_le_iff.mp hle)
  have hQ_loc : ∀ z0 : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z0 ∈ U ∧
      ∃ q : ℂ → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, xiZeta z = P z * q z := by
    intro z0
    have hfinP := hord_P_ne_top z0
    have hfinXi := hord_xi_ne_top z0
    obtain ⟨f, hf_an, _, hfeq⟩ := (xiZeta_differentiable.analyticAt z0).analyticOrderAt_ne_top.mp hfinXi
    obtain ⟨g, hg_an, hgz, hgeq⟩ := (hP_diff.analyticAt z0).analyticOrderAt_ne_top.mp hfinP
    have hle_nat : analyticOrderNatAt P z0 ≤ analyticOrderNatAt xiZeta z0 := by
      have h1 := Nat.cast_analyticOrderNatAt hfinP
      have h2 := Nat.cast_analyticOrderNatAt hfinXi
      have hle := hord_P_le_xi z0
      rw [← h1, ← h2] at hle
      exact Nat.cast_le.mp hle
    let d : ℕ := analyticOrderNatAt xiZeta z0 - analyticOrderNatAt P z0
    let q : ℂ → ℂ := fun z => (z - z0) ^ d * (f z / g z)
    have hq_an : AnalyticAt ℂ q z0 := ((analyticAt_id.sub analyticAt_const).pow d).mul (hf_an.div hg_an hgz)
    have hq_ev : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ q z ∧ xiZeta z = P z * q z := by
      filter_upwards [hq_an.eventually_analyticAt, hg_an.continuousAt.eventually_ne hgz, hfeq, hgeq] with
        z hqa hgnz hfz' hgz'
      refine ⟨hqa.differentiableAt, ?_⟩
      rw [hfz', hgz', smul_eq_mul, smul_eq_mul]
      dsimp [q]
      have hpow : (z - z0) ^ analyticOrderNatAt xiZeta z0 =
          (z - z0) ^ analyticOrderNatAt P z0 * (z - z0) ^ d := by
        rw [← pow_add, Nat.add_sub_cancel' hle_nat]
      rw [hpow]
      field_simp [hgnz]
    obtain ⟨U, hUsub, hUopen, hz0U⟩ := eventually_nhds_iff.mp hq_ev
    exact ⟨U, hUopen, hz0U, q, fun z hz => (hUsub z hz).1.differentiableWithinAt,
      fun z hz => (hUsub z hz).2⟩
  let Q : ℂ → ℂ := fun z0 => (hQ_loc z0).choose_spec.2.2.choose z0
  have hQ_eq_loc : ∀ z0 : ℂ, ∀ z ∈ (hQ_loc z0).choose,
      Q z = (hQ_loc z0).choose_spec.2.2.choose z := by
    intro z0 z hz
    let q0 := (hQ_loc z0).choose_spec.2.2.choose
    let qz := (hQ_loc z).choose_spec.2.2.choose
    have hU0 := (hQ_loc z0).choose_spec.1
    have hUz := (hQ_loc z).choose_spec.1
    have hzUz := (hQ_loc z).choose_spec.2.1
    have hq0_spec := (hQ_loc z0).choose_spec.2.2.choose_spec
    have hqz_spec := (hQ_loc z).choose_spec.2.2.choose_spec
    have hP_ev_ne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
      have hanP : AnalyticOnNhd ℂ P Set.univ := hP_diff.differentiableOn.analyticOnNhd isOpen_univ
      by_contra hnot
      have hfreq : ∃ᶠ w in 𝓝[≠] z, P w = 0 := by simpa [Filter.not_eventually] using hnot
      have h0 := hanP.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ z) hfreq (Set.mem_univ (1 / 2 : ℂ))
      exact hP_half_ne h0
    have heq_punc : ∀ᶠ w in 𝓝[≠] z, qz w = q0 w := by
      filter_upwards [nhdsWithin_le_nhds ((hU0.inter hUz).mem_nhds ⟨hz, hzUz⟩), hP_ev_ne] with w hw hPw
      exact mul_left_cancel₀ hPw ((hqz_spec.2 w hw.2).symm.trans (hq0_spec.2 w hw.1))
    have hc1 : ContinuousAt qz z := (hqz_spec.1.differentiableAt (hUz.mem_nhds hzUz)).continuousAt
    have hc2 : ContinuousAt q0 z := (hq0_spec.1.differentiableAt (hU0.mem_nhds hz)).continuousAt
    exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq_punc.mono fun _ h => h.symm))
  have hQ_diff : Differentiable ℂ Q := by
    intro z0
    have hU0 := (hQ_loc z0).choose_spec.1
    have hz0 := (hQ_loc z0).choose_spec.2.1
    have hq0_diff := (hQ_loc z0).choose_spec.2.2.choose_spec.1
    exact (hq0_diff.differentiableAt (hU0.mem_nhds hz0)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU0.mem_nhds hz0) (hQ_eq_loc z0))
  have hxi_eq_PQ : ∀ z : ℂ, xiZeta z = P z * Q z := fun z =>
    (hQ_loc z).choose_spec.2.2.choose_spec.2 z (hQ_loc z).choose_spec.2.1
  -- Circle bound on |z - 1/2| = 3 * R
  let N : ℕ := ∑ g ∈ S, mult g
  have hRpos : 0 < R := by linarith
  have hQ_circle : ∀ θ : ℝ,
      ‖Q (1 / 2 + ((3 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        Real.exp (Cxi * (3 * R) * Real.log (3 * R)) / (2 * R) ^ N := by
    intro θ
    set z : ℂ := 1 / 2 + ((3 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hznorm : ‖z - 1 / 2‖ = 3 * R := by
      dsimp [z]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hxi_up : ‖xiZeta z‖ ≤ Real.exp (Cxi * (3 * R) * Real.log (3 * R)) := by
      have h1 := hCxi z (by rw [hznorm]; linarith)
      rwa [hznorm] at h1
    have hP_lo : (2 * R) ^ N ≤ ‖P z‖ := by
      dsimp [P, N]
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun g hg => ?_
      rw [norm_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ (mult g)
      have ⟨hg0, hgR, _⟩ := hS g hg
      have hsub : z - (1 / 2 + (g : ℂ) * Complex.I) = (z - 1 / 2) - (g : ℂ) * Complex.I := by ring
      rw [hsub]
      have htri := norm_sub_norm_le (z - 1 / 2) ((g : ℂ) * Complex.I)
      rw [hznorm, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hg0.le] at htri
      linarith
    have hPpos : 0 < ‖P z‖ := lt_of_lt_of_le (by positivity) hP_lo
    have hmul : ‖P z‖ * ‖Q z‖ = ‖xiZeta z‖ := by rw [← norm_mul, ← hxi_eq_PQ z]
    rw [le_div_iff₀ (by positivity : 0 < (2 * R) ^ N)]
    calc
      ‖Q z‖ * (2 * R) ^ N = (2 * R) ^ N * ‖Q z‖ := mul_comm _ _
      _ ≤ ‖P z‖ * ‖Q z‖ := mul_le_mul_of_nonneg_right hP_lo (norm_nonneg _)
      _ = ‖xiZeta z‖ := hmul
      _ ≤ Real.exp (Cxi * (3 * R) * Real.log (3 * R)) := hxi_up
  have hQ_half : ‖Q (1 / 2 : ℂ)‖ ≤ Real.exp (Cxi * (3 * R) * Real.log (3 * R)) / (2 * R) ^ N :=
    norm_le_of_circle_bound hQ_diff (1 / 2 : ℂ) (by positivity) hQ_circle
  have hP_half : ‖P (1 / 2 : ℂ)‖ ≤ R ^ N := by
    dsimp [P, N]
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun g hg => ?_
    rw [norm_pow]
    have ⟨hg0, hgR, _⟩ := hS g hg
    have hnorm : ‖(1 / 2 : ℂ) - (1 / 2 + (g : ℂ) * Complex.I)‖ = g := by
      have : (1 / 2 : ℂ) - (1 / 2 + (g : ℂ) * Complex.I) = -((g : ℂ) * Complex.I) := by ring
      rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hg0.le]
    rw [hnorm]
    exact pow_le_pow_left₀ hg0.le hgR (mult g)
  have hxi_half_le : ‖xiZeta (1 / 2 : ℂ)‖ * (2 : ℝ) ^ N ≤ Real.exp (Cxi * (3 * R) * Real.log (3 * R)) := by
    have h1 : ‖xiZeta (1 / 2 : ℂ)‖ ≤ R ^ N * (Real.exp (Cxi * (3 * R) * Real.log (3 * R)) / (2 * R) ^ N) := by
      rw [hxi_eq_PQ (1 / 2 : ℂ), norm_mul]
      exact mul_le_mul hP_half hQ_half (norm_nonneg _) (by positivity)
    have h2 : R ^ N * (Real.exp (Cxi * (3 * R) * Real.log (3 * R)) / (2 * R) ^ N) =
        Real.exp (Cxi * (3 * R) * Real.log (3 * R)) / (2 : ℝ) ^ N := by
      rw [mul_pow]; field_simp [hRpos.ne']
    rw [h2, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)] at h1
    exact h1
  have hlog_le := Real.log_le_log (by positivity) hxi_half_le
  rw [Real.log_mul hxi_half_pos.ne' (by positivity), Real.log_pow, Real.log_exp] at hlog_le
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3R : 1 ≤ Real.log (3 * R) := by
    have hexp1 : Real.exp 1 ≤ 3 * R := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
  have hRlog_ge1 : 1 ≤ R * Real.log (3 * R) := by nlinarith
  have hN_cast : ∑ g ∈ S, (mult g : ℝ) = (N : ℝ) := by dsimp [N]; rw [Nat.cast_sum]
  rw [show ∑ g ∈ S, ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) = (N : ℝ) from hN_cast]
  have hN_half : (1 / 2 : ℝ) * (N : ℝ) ≤ (N : ℝ) * Real.log 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hneg_log : -Real.log ‖xiZeta (1 / 2 : ℂ)‖ ≤ |Real.log ‖xiZeta (1 / 2 : ℂ)‖| := neg_le_abs _
  have habs_le : |Real.log ‖xiZeta (1 / 2 : ℂ)‖| ≤ |Real.log ‖xiZeta (1 / 2 : ℂ)‖| * (R * Real.log (3 * R)) :=
    le_mul_of_one_le_right (abs_nonneg _) hRlog_ge1
  dsimp [A]
  nlinarith

lemma sum_inv_sq_zeros_bounded :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (T : ℝ) (Z : Finset ℝ), 2 ≤ T →
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ zetaReg (1 / 2 + (g : ℂ) * Complex.I) = 0) →
      ∑ g ∈ Z, ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) / (1 / 4 + g ^ 2) ≤ C0 := by
  classical
  obtain ⟨A, hApos, hA⟩ := xiZeta_zero_count_upper
  refine ⟨4 * A * Real.log 3 + 16 * A, by
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    positivity, fun T Z hT hZ => ?_⟩
  let mult : ℝ → ℕ := fun g => (analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I)).toNat
  let K : ℕ := ⌈T⌉₊
  let Z0 : Finset ℝ := Z.filter (fun g => g ≤ 1)
  let Zj : ℕ → Finset ℝ := fun j => Z.filter (fun g => (2 : ℝ) ^ j < g ∧ g ≤ (2 : ℝ) ^ (j + 1))
  have hcov : Z ⊆ Z0 ∪ (Finset.range K).biUnion Zj := by
    intro g hg
    obtain ⟨_, hgT, _⟩ := (hZ g).mp hg
    by_cases hg1 : g ≤ 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg, hg1⟩)
    · push Not at hg1
      refine Finset.mem_union_right _ ?_
      have hpow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ m ih =>
          rw [pow_succ]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          push_cast; linarith
      have hgK : g ≤ (2 : ℝ) ^ K := le_trans hgT (le_trans (Nat.le_ceil T) (hpow K))
      have hex : ∀ m : ℕ, 1 < g → g ≤ (2 : ℝ) ^ m →
          ∃ j < m, (2 : ℝ) ^ j < g ∧ g ≤ (2 : ℝ) ^ (j + 1) := by
        intro m
        induction m with
        | zero => intro h1 h2; norm_num at h2; linarith
        | succ d ih =>
          intro h1 h2
          by_cases hd : g ≤ (2 : ℝ) ^ d
          · obtain ⟨j, hjd, hlo, hhi⟩ := ih h1 hd
            exact ⟨j, Nat.lt_succ_of_lt hjd, hlo, hhi⟩
          · push Not at hd
            exact ⟨d, Nat.lt_succ_self d, hd, h2⟩
      obtain ⟨j, hjK, hlo, hhi⟩ := hex K hg1 hgK
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjK,
        Finset.mem_filter.mpr ⟨hg, hlo, hhi⟩⟩
  have hnn : ∀ g : ℝ, 0 ≤ (mult g : ℝ) / (1 / 4 + g ^ 2) := fun g => by positivity
  have hZj_disj : Pairwise (fun j1 j2 => Disjoint (Zj j1) (Zj j2)) := by
    intro j1 j2 hne
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := (Finset.mem_filter.mp hg1).2
    have h2 := (Finset.mem_filter.mp hg2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (j1 + 1) ≤ (2 : ℝ) ^ j2 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have hpow : (2 : ℝ) ^ (j2 + 1) ≤ (2 : ℝ) ^ j1 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  have hZ0_disj : Disjoint Z0 ((Finset.range K).biUnion Zj) := by
    rw [Finset.disjoint_left]
    intro g hg0 hgu
    have hle1 : g ≤ 1 := (Finset.mem_filter.mp hg0).2
    obtain ⟨j, _, hgj⟩ := Finset.mem_biUnion.mp hgu
    have hgt : (2 : ℝ) ^ j < g := (Finset.mem_filter.mp hgj).2.1
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    linarith
  have hsplit : ∑ g ∈ Z, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤
      (∑ g ∈ Z0, (mult g : ℝ) / (1 / 4 + g ^ 2)) +
      ∑ j ∈ Finset.range K, ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2) := by
    calc
      ∑ g ∈ Z, (mult g : ℝ) / (1 / 4 + g ^ 2)
          ≤ ∑ g ∈ Z0 ∪ (Finset.range K).biUnion Zj, (mult g : ℝ) / (1 / 4 + g ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun g _ _ => hnn g
      _ = (∑ g ∈ Z0, (mult g : ℝ) / (1 / 4 + g ^ 2)) +
            ∑ g ∈ (Finset.range K).biUnion Zj, (mult g : ℝ) / (1 / 4 + g ^ 2) :=
            Finset.sum_union hZ0_disj
      _ = (∑ g ∈ Z0, (mult g : ℝ) / (1 / 4 + g ^ 2)) +
            ∑ j ∈ Finset.range K, ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2) := by
            rw [Finset.sum_biUnion (fun a _ b _ hab => hZj_disj hab)]
  have hZ0_le : ∑ g ∈ Z0, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤ 4 * A * Real.log 3 := by
    have h1 : ∑ g ∈ Z0, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤ 4 * ∑ g ∈ Z0, (mult g : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ => ?_
      have hden : (1 / 4 : ℝ) ≤ 1 / 4 + g ^ 2 := by linarith [sq_nonneg g]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 / 4 + g ^ 2)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (mult g)]
    have h2 : ∑ g ∈ Z0, (mult g : ℝ) ≤ A * 1 * Real.log (3 * 1) := by
      refine hA 1 Z0 le_rfl fun g hg => ?_
      obtain ⟨hgZ, hg1⟩ := Finset.mem_filter.mp hg
      obtain ⟨hg0, _, hLz⟩ := (hZ g).mp hgZ
      exact ⟨hg0, hg1, hLz⟩
    rw [mul_one, mul_one] at h2
    linarith
  have hZj_le : ∀ j : ℕ,
      ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤ 2 * A * (((j : ℝ) + 3) / (2 : ℝ) ^ j) := by
    intro j
    have h1 : ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤
        (∑ g ∈ Zj j, (mult g : ℝ)) / ((2 : ℝ) ^ j) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun g hg => ?_
      have hlo : (2 : ℝ) ^ j < g := (Finset.mem_filter.mp hg).2.1
      have hden : ((2 : ℝ) ^ j) ^ 2 ≤ 1 / 4 + g ^ 2 := by
        have hsq : ((2 : ℝ) ^ j) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) hlo.le 2
        linarith
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
    have h2 : ∑ g ∈ Zj j, (mult g : ℝ) ≤ A * (2 : ℝ) ^ (j + 1) * Real.log (3 * (2 : ℝ) ^ (j + 1)) := by
      refine hA ((2 : ℝ) ^ (j + 1)) (Zj j) (one_le_pow₀ (by norm_num)) fun g hg => ?_
      obtain ⟨hgZ, _, hhi⟩ := Finset.mem_filter.mp hg
      obtain ⟨hg0, _, hLz⟩ := (hZ g).mp hgZ
      exact ⟨hg0, hhi, hLz⟩
    have hlog : Real.log (3 * (2 : ℝ) ^ (j + 1)) ≤ (j : ℝ) + 3 := by
      have h3le : 3 * (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (j + 3) := by
        have hrew : (2 : ℝ) ^ (j + 3) = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ 2 := by
          rw [← pow_add]
        rw [hrew]
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by positivity
        nlinarith
      have h1' := Real.log_le_log (by positivity) h3le
      rw [Real.log_pow] at h1'
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
      push_cast at h1'
      nlinarith
    have h3 : A * (2 : ℝ) ^ (j + 1) * Real.log (3 * (2 : ℝ) ^ (j + 1)) ≤
        A * (2 : ℝ) ^ (j + 1) * ((j : ℝ) + 3) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    calc
      ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2)
          ≤ (∑ g ∈ Zj j, (mult g : ℝ)) / ((2 : ℝ) ^ j) ^ 2 := h1
      _ ≤ (A * (2 : ℝ) ^ (j + 1) * ((j : ℝ) + 3)) / ((2 : ℝ) ^ j) ^ 2 :=
            div_le_div_of_nonneg_right (h2.trans h3) (by positivity)
      _ = 2 * A * (((j : ℝ) + 3) / (2 : ℝ) ^ j) := by
            rw [pow_succ, sq]
            have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [h2j]
  have hgeom : ∑ j ∈ Finset.range K, (((j : ℝ) + 3) / (2 : ℝ) ^ j) ≤ 8 := by
    have hclosed : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, (((j : ℝ) + 3) / (2 : ℝ) ^ j) = 8 - (2 * (m : ℝ) + 8) / (2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ d ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
        push_cast
        field_simp [h2d]; ring
    rw [hclosed K]
    have hnn' : 0 ≤ (2 * (K : ℝ) + 8) / (2 : ℝ) ^ K := by positivity
    linarith
  have hdyadic : ∑ j ∈ Finset.range K, ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤ 16 * A := by
    calc
      ∑ j ∈ Finset.range K, ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2)
          ≤ ∑ j ∈ Finset.range K, 2 * A * (((j : ℝ) + 3) / (2 : ℝ) ^ j) :=
            Finset.sum_le_sum fun j _ => hZj_le j
      _ = 2 * A * ∑ j ∈ Finset.range K, (((j : ℝ) + 3) / (2 : ℝ) ^ j) := (Finset.mul_sum ..).symm
      _ ≤ 2 * A * 8 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 16 * A := by ring
  exact hsplit.trans (add_le_add hZ0_le hdyadic)



/- ### Part C: Flipped-sign Fejer explicit formula -/

/- ### Step 3: Fejer kernel K_T and its exact cosine transform -/

/-- The normalized Fejer kernel K_T(v) = (1 - cos(T v)) / (π T v^2). -/
noncomputable def fejerK (T v : ℝ) : ℝ :=
  if v = 0 then T / (2 * Real.pi) else (1 - Real.cos (T * v)) / (Real.pi * T * v ^ 2)

lemma fejerK_nonneg {T : ℝ} (hT : 0 < T) (v : ℝ) : 0 ≤ fejerK T v := by
  dsimp [fejerK]
  split_ifs with hv
  · positivity
  · have h1 : Real.cos (T * v) ≤ 1 := Real.cos_le_one _
    exact div_nonneg (by linarith) (by positivity)

lemma fejerK_neg (T v : ℝ) : fejerK T (-v) = fejerK T v := by
  dsimp [fejerK]
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
    rw [if_neg hnv, if_neg hv, mul_neg, Real.cos_neg, neg_sq]

lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * (Real.sin (x / 2)) ^ 2 := by
    have hcos := Real.cos_two_mul' (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at hcos
    have hpy := Real.sin_sq_add_cos_sq (x / 2)
    nlinarith
  rw [h1]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : (Real.sin (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by
    have := sq_le_sq.mpr hsin
    simpa using this
  nlinarith

lemma fejerK_le_const {T : ℝ} (hT : 0 < T) (v : ℝ) :
    fejerK T v ≤ T / (2 * Real.pi) := by
  dsimp [fejerK]
  split_ifs with hv
  · exact le_rfl
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := one_sub_cos_le_half_sq (T * v)
    nlinarith [Real.pi_pos, hT, sq_nonneg v]

lemma fejerK_le_tail {T : ℝ} (hT : 0 < T) {v : ℝ} (hv : v ≠ 0) :
    fejerK T v ≤ 2 / (Real.pi * T * v ^ 2) := by
  dsimp [fejerK]
  rw [if_neg hv]
  have h1 : 1 - Real.cos (T * v) ≤ 2 := by linarith [Real.neg_one_le_cos (T * v)]
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma measurable_fejerK (T : ℝ) : Measurable (fejerK T) := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

lemma integrable_fejerK {T : ℝ} (hT : 0 < T) : Integrable (fejerK T) := by
  have hmeas : AEStronglyMeasurable (fejerK T) volume := (measurable_fejerK T).aestronglyMeasurable
  have h1 : IntegrableOn (fejerK T) (Set.Icc (-1 : ℝ) 1) := by
    refine (integrableOn_const (C := T / (2 * Real.pi)) (hs := measure_Icc_lt_top.ne)).mono'
      hmeas.restrict ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (fejerK_nonneg hT v)]
    exact fejerK_le_const hT v
  have h2 : IntegrableOn (fejerK T) (Set.Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun v : ℝ => (2 / (Real.pi * T)) * v ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hvpos : 0 < v := zero_lt_one.trans hv
    rw [Real.norm_of_nonneg (fejerK_nonneg hT v)]
    calc
      fejerK T v ≤ 2 / (Real.pi * T * v ^ 2) := fejerK_le_tail hT hvpos.ne'
      _ = (2 / (Real.pi * T)) * v ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hvpos.le,
              Real.rpow_natCast]; ring
  have h3 : IntegrableOn (fejerK T) (Set.Iio (-1 : ℝ)) := by
    rw [← integrable_indicator_iff measurableSet_Iio]
    have h2ind : Integrable (Set.indicator (Set.Ioi (1 : ℝ)) (fejerK T)) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr h2
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    refine (hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mp ?_
    refine h2ind.congr (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : 1 < v
    · have hnv : -v < -1 := by linarith
      simp [hv, hnv, fejerK_neg]
    · have hnv : ¬ (-v < -1) := by linarith
      simp [hv, hnv]
  have hunion : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) ∪ Set.Ioi (1 : ℝ) = Set.univ := by
    ext v; simp
  rw [← integrableOn_univ, ← hunion]
  exact (h3.union h1).union h2

/-- The positive universal constant C = ∫_0^∞ (1 - cos w) / w^2 dw. -/
noncomputable def fejerConst : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ), (1 - Real.cos w) / w ^ 2

lemma integrableOn_one_sub_cos_div_sq :
    IntegrableOn (fun w : ℝ => (1 - Real.cos w) / w ^ 2) (Set.Ioi (0 : ℝ)) := by
  have h1 := (integrable_fejerK zero_lt_one).integrableOn (s := Set.Ioi (0 : ℝ))
  have h2 := h1.const_mul Real.pi
  refine IntegrableOn.congr_fun h2 (fun w hw => ?_) measurableSet_Ioi
  have hwne : w ≠ 0 := (Set.mem_Ioi.mp hw).ne'
  dsimp [fejerK]
  rw [if_neg hwne, one_mul]
  field_simp [Real.pi_pos.ne']

lemma fejerConst_pos : 0 < fejerConst := by
  have hint := integrableOn_one_sub_cos_div_sq
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun w hw => lt_of_lt_of_le zero_lt_one hw.1
  have hge : ∫ w in Set.Icc (1 : ℝ) 2, (1 - Real.cos w) / w ^ 2 ≤ fejerConst := by
    refine setIntegral_mono_set hint ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact div_nonneg (by linarith [Real.cos_le_one w]) (sq_nonneg w)
  have hlow : (1 - Real.cos 1) / 4 ≤ ∫ w in Set.Icc (1 : ℝ) 2, (1 - Real.cos w) / w ^ 2 := by
    have hconst_int : IntegrableOn (fun _ : ℝ => (1 - Real.cos 1) / 4) (Set.Icc (1 : ℝ) 2) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hmono : ∫ _w in Set.Icc (1 : ℝ) 2, (1 - Real.cos 1) / 4 ≤
        ∫ w in Set.Icc (1 : ℝ) 2, (1 - Real.cos w) / w ^ 2 := by
      refine setIntegral_mono_on hconst_int (hint.mono_set hsub) measurableSet_Icc ?_
      intro w hw
      have hcos_le : Real.cos w ≤ Real.cos 1 := by
        refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ hw.1
        · exact ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        · exact ⟨by linarith [hw.1], by linarith [hw.2, Real.pi_gt_three]⟩
      have hw2 : w ^ 2 ≤ 4 := by nlinarith [hw.1, hw.2]
      have hwpos : 0 < w ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hw.1)
      calc
        (1 - Real.cos 1) / 4 ≤ (1 - Real.cos w) / 4 := by linarith
        _ ≤ (1 - Real.cos w) / w ^ 2 :=
              div_le_div_of_nonneg_left (by linarith [Real.cos_le_one w]) hwpos hw2
    have hval : ∫ _w in Set.Icc (1 : ℝ) 2, (1 - Real.cos 1) / 4 = (1 - Real.cos 1) / 4 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num)]; norm_num
    linarith
  have hcos1_lt : Real.cos 1 < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ zero_lt_one
    rwa [Real.cos_zero] at this
  linarith

lemma integral_one_sub_cos_mul_div_sq {α : ℝ} (hα : 0 ≤ α) :
    ∫ w in Set.Ioi (0 : ℝ), (1 - Real.cos (α * w)) / w ^ 2 = α * fejerConst := by
  rcases hα.eq_or_lt with rfl | hαpos
  · simp
  · have h1 := integral_comp_mul_left_Ioi (fun u : ℝ => (1 - Real.cos u) / u ^ 2) 0 hαpos
    rw [mul_zero, smul_eq_mul] at h1
    have h2 : ∫ w in Set.Ioi (0 : ℝ), (1 - Real.cos (α * w)) / w ^ 2 =
        α ^ 2 * ∫ w in Set.Ioi (0 : ℝ), (1 - Real.cos (α * w)) / (α * w) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hne : α ≠ 0 := hαpos.ne'
      field_simp [hne]
    rw [h2, h1]
    dsimp [fejerConst]
    field_simp [hαpos.ne']

/-- Exact Fourier transform of the Fejer tent weight equals fejerK. -/
lemma fourier_tent_eq_fejerK {T : ℝ} (hT : 0 < T) (v : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
      (fejerK T v : ℂ) := by
  have hsplit : ∫ t in (-T)..T,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
      (∫ t in (-T)..0, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I)) +
      (∫ t in (0 : ℝ)..T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I)) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm <;>
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hneg_part : ∫ t in (-T)..0,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
      ∫ t in (0 : ℝ)..T, ((1 - t / T : ℝ) : ℂ) * Complex.exp (-((t : ℂ) * (v : ℂ) * Complex.I)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
      (f := fun t : ℝ => ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT.le] at ht
    rw [abs_neg, abs_of_nonneg ht.1]
    congr 2; push_cast; ring
  have hpos_part : ∫ t in (0 : ℝ)..T,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
      ∫ t in (0 : ℝ)..T, ((1 - t / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT.le] at ht
    rw [abs_of_nonneg ht.1]
  rw [hsplit, hneg_part, hpos_part,
    ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hcomb : ∀ t : ℝ,
      ((1 - t / T : ℝ) : ℂ) * Complex.exp (-((t : ℂ) * (v : ℂ) * Complex.I)) +
      ((1 - t / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
      ((2 * (1 - t / T) * Real.cos (t * v) : ℝ) : ℂ) := fun t => by
    have hcos : Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) +
        Complex.exp (-((t : ℂ) * (v : ℂ) * Complex.I)) = (2 * Real.cos (t * v) : ℂ) := by
      have h1 : (t : ℂ) * (v : ℂ) * Complex.I = ((t * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.exp_mul_I, show -(((t * v : ℝ) : ℂ) * Complex.I) =
          ((- (t * v) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    push_cast at hcos ⊢
    linear_combination ((1 : ℂ) - (t : ℂ) / (T : ℂ)) * hcos
  simp_rw [hcomb, intervalIntegral.integral_ofReal]
  rw [← Complex.ofReal_mul]
  congr 1
  by_cases hv : v = 0
  · subst hv
    simp only [mul_zero, Real.cos_zero, mul_one, fejerK, ↓reduceIte]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => 2 * (x - x ^ 2 / (2 * T))) (2 * (1 - t / T)) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * T)) ((2 * t ^ 1) / (2 * T)) t :=
        ((hasDerivAt_pow 2 t).div_const (2 * T))
      have h2 := ((hasDerivAt_id t).sub h1).const_mul 2
      refine h2.congr_deriv ?_
      field_simp [hT.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp [Real.pi_pos.ne', hT.ne']; ring
  · simp only [fejerK, if_neg hv]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => 2 * ((1 - x / T) * Real.sin (x * v) / v -
          Real.cos (x * v) / (T * v ^ 2)))
          (2 * (1 - t / T) * Real.cos (t * v)) t := fun t _ => by
      have hxv : HasDerivAt (fun x : ℝ => x * v) v t := by
        simpa using (hasDerivAt_id t).mul_const v
      have h1 : HasDerivAt (fun x : ℝ => 1 - x / T) (-(1 / T)) t := by
        simpa using ((hasDerivAt_id t).div_const T).const_sub (1 : ℝ)
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (x * v)) (Real.cos (t * v) * v) t :=
        hxv.sin
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (x * v)) (-Real.sin (t * v) * v) t :=
        hxv.cos
      have hprod := ((h1.mul hsin).div_const v).sub (hcos.div_const (T * v ^ 2))
      refine (hprod.const_mul 2).congr_deriv ?_
      field_simp [hT.ne', hv]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [zero_mul, Real.sin_zero, Real.cos_zero, mul_comm T v]
    field_simp [Real.pi_pos.ne', hT.ne', hv]; ring

/-- Exact Fourier transform of fejerK at frequency γ ∈ [-T, T] without evaluating fejerConst. -/
lemma integral_exp_mul_fejerK {T γ : ℝ} (hT : 0 < T) (hγ : |γ| ≤ T) :
    ∫ v : ℝ, Complex.exp (-((γ : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ) =
      (((2 * fejerConst / Real.pi) * (1 - |γ| / T) : ℝ) : ℂ) := by
  have hcos_int : Integrable (fun v : ℝ => Real.cos (γ * v) * fejerK T v) := by
    refine (integrable_fejerK hT).mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (measurable_fejerK T).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerK_nonneg hT v)]
    exact mul_le_of_le_one_left (fejerK_nonneg hT v) (Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun v : ℝ => Real.sin (γ * v) * fejerK T v) := by
    refine (integrable_fejerK hT).mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (measurable_fejerK T).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerK_nonneg hT v)]
    exact mul_le_of_le_one_left (fejerK_nonneg hT v) (Real.abs_sin_le_one _)
  have hsin_zero : ∫ v : ℝ, Real.sin (γ * v) * fejerK T v = 0 := by
    have hodd := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun v : ℝ => Real.sin (γ * v) * fejerK T v)
    have hneg : (fun v : ℝ => Real.sin (γ * (-v)) * fejerK T (-v)) =
        fun v => -(Real.sin (γ * v) * fejerK T v) := by
      ext v; rw [mul_neg, Real.sin_neg, fejerK_neg]; ring
    change ∫ v : ℝ, Real.sin (γ * (-v)) * fejerK T (-v) = ∫ v : ℝ, Real.sin (γ * v) * fejerK T v at hodd
    rw [hneg, integral_neg] at hodd
    linarith
  have hsplit : ∀ v : ℝ,
      Complex.exp (-((γ : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ) =
      ((Real.cos (γ * v) * fejerK T v : ℝ) : ℂ) -
        Complex.I * ((Real.sin (γ * v) * fejerK T v : ℝ) : ℂ) := fun v => by
    have h1 : -((γ : ℂ) * (v : ℂ) * Complex.I) = ((-(γ * v) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp_rw [hsplit]
  have hcos_C : Integrable (fun v : ℝ => ((Real.cos (γ * v) * fejerK T v : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hcos_int
  have hsin_C : Integrable (fun v : ℝ => Complex.I * ((Real.sin (γ * v) * fejerK T v : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hsin_int).const_mul Complex.I
  have hcos_ofR : ∫ v : ℝ, ((Real.cos (γ * v) * fejerK T v : ℝ) : ℂ) =
      ((∫ v : ℝ, Real.cos (γ * v) * fejerK T v : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hcos_int
  have hsin_ofR : ∫ v : ℝ, ((Real.sin (γ * v) * fejerK T v : ℝ) : ℂ) =
      ((∫ v : ℝ, Real.sin (γ * v) * fejerK T v : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hsin_int
  rw [integral_sub hcos_C hsin_C, integral_const_mul, hcos_ofR, hsin_ofR,
    hsin_zero, Complex.ofReal_zero, mul_zero, sub_zero]
  congr 1
  -- Even function on ℝ equals 2 * ∫_{Ioi 0}
  have heven : ∫ v : ℝ, Real.cos (γ * v) * fejerK T v =
      2 * ∫ v in Set.Ioi (0 : ℝ), Real.cos (γ * v) * fejerK T v := by
    have hIic : ∫ v in Set.Iic (0 : ℝ), Real.cos (γ * v) * fejerK T v =
        ∫ v in Set.Ioi (0 : ℝ), Real.cos (γ * v) * fejerK T v := by
      rw [integral_Iic_eq_integral_Iio]
      have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun v : ℝ => Set.indicator (Set.Iio (0 : ℝ)) (fun x => Real.cos (γ * x) * fejerK T x) v)
      change ∫ v : ℝ, Set.indicator (Set.Iio (0 : ℝ)) (fun x => Real.cos (γ * x) * fejerK T x) (-v) =
        ∫ v : ℝ, Set.indicator (Set.Iio (0 : ℝ)) (fun x => Real.cos (γ * x) * fejerK T x) v at h1
      rw [integral_indicator measurableSet_Iio] at h1
      have h2 : (fun v : ℝ => Set.indicator (Set.Iio (0 : ℝ))
          (fun x => Real.cos (γ * x) * fejerK T x) (-v)) =
          Set.indicator (Set.Ioi (0 : ℝ)) (fun x => Real.cos (γ * x) * fejerK T x) := by
        ext v
        by_cases hv : 0 < v
        · simp [hv, mul_neg, Real.cos_neg, fejerK_neg]
        · have hv' : ¬ (-v < 0) := by linarith
          simp [hv, hv']
      rw [h2, integral_indicator measurableSet_Ioi] at h1
      exact h1.symm
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Set.Iic_union_Ioi
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hcos_int.integrableOn hcos_int.integrableOn, hIic]
    ring
  rw [heven]
  -- Replace γ with |γ| since cos(|γ| v) = cos(γ v)
  set a : ℝ := |γ|
  have ha0 : 0 ≤ a := abs_nonneg γ
  have haT : a ≤ T := hγ
  have hcos_a : ∀ v : ℝ, Real.cos (γ * v) = Real.cos (a * v) := fun v => by
    rcases le_or_gt 0 γ with h | h
    · simp [a, abs_of_nonneg h]
    · simp [a, abs_of_neg h, neg_mul, Real.cos_neg]
  have htrig : ∀ v ∈ Set.Ioi (0 : ℝ),
      Real.cos (γ * v) * fejerK T v =
      (1 / (Real.pi * T)) *
        ((1 / 2) * ((1 - Real.cos ((T + a) * v)) / v ^ 2) +
         (1 / 2) * ((1 - Real.cos ((T - a) * v)) / v ^ 2) -
         (1 - Real.cos (a * v)) / v ^ 2) := by
    intro v hv
    have hvne : v ≠ 0 := (Set.mem_Ioi.mp hv).ne'
    rw [hcos_a v]
    dsimp [fejerK]
    rw [if_neg hvne]
    have hc1 := Real.cos_add (T * v) (a * v)
    have hc2 := Real.cos_sub (T * v) (a * v)
    have he1 : (T + a) * v = T * v + a * v := by ring
    have he2 : (T - a) * v = T * v - a * v := by ring
    rw [he1, he2, hc1, hc2]
    field_simp [Real.pi_pos.ne', hT.ne', hvne]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi htrig, integral_const_mul]
  have hint_scale : ∀ c : ℝ, 0 ≤ c →
      IntegrableOn (fun v : ℝ => (1 - Real.cos (c * v)) / v ^ 2) (Set.Ioi (0 : ℝ)) := by
    intro c hc
    rcases hc.eq_or_lt with rfl | hcpos
    · simp
    · have h1 := ((integrable_fejerK hcpos).integrableOn (s := Set.Ioi (0 : ℝ))).const_mul (Real.pi * c)
      refine IntegrableOn.congr_fun h1 (fun v hv => ?_) measurableSet_Ioi
      have hvne : v ≠ 0 := (Set.mem_Ioi.mp hv).ne'
      dsimp [fejerK]
      rw [if_neg hvne]
      field_simp [Real.pi_pos.ne', hcpos.ne']
  have hi1 := (hint_scale (T + a) (by linarith)).const_mul (1 / 2 : ℝ)
  have hi2 := (hint_scale (T - a) (by linarith)).const_mul (1 / 2 : ℝ)
  have hi12 : IntegrableOn (fun v : ℝ =>
      (1 / 2 : ℝ) * ((1 - Real.cos ((T + a) * v)) / v ^ 2) +
      (1 / 2 : ℝ) * ((1 - Real.cos ((T - a) * v)) / v ^ 2)) (Set.Ioi (0 : ℝ)) := hi1.add hi2
  have hi3 := hint_scale a ha0
  rw [integral_sub hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul,
    integral_one_sub_cos_mul_div_sq (by linarith),
    integral_one_sub_cos_mul_div_sq (by linarith),
    integral_one_sub_cos_mul_div_sq ha0]
  field_simp [Real.pi_pos.ne', hT.ne']
  ring

lemma integral_fejerK {T : ℝ} (hT : 0 < T) :
    ∫ v : ℝ, fejerK T v = 2 * fejerConst / Real.pi := by
  have h := integral_exp_mul_fejerK hT (γ := 0) (by simpa using hT.le)
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul,
    abs_zero, zero_div, sub_zero, mul_one] at h
  have hof : ∫ v : ℝ, (fejerK T v : ℂ) = ((∫ v : ℝ, fejerK T v : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (integrable_fejerK hT)
  rw [hof] at h
  exact Complex.ofReal_injective h

/- ### Step 4: Riemann-Lebesgue lemma on [-T, T] -/

lemma tendsto_integral_exp_Icc {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ) :
    Tendsto (fun x : ℝ => ∫ t in (-T)..T, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * f t)
      atTop (𝓝 0) := by
  let g : ℝ → ℂ := Set.indicator (Set.Ioc (-T) T) f
  have hRL := Real.tendsto_integral_exp_smul_cocompact g
  have hcomp : Tendsto (fun x : ℝ => -(x / (2 * Real.pi))) atTop (cocompact ℝ) := by
    have hbot : Tendsto (fun x : ℝ => -(x / (2 * Real.pi))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))
    exact hbot.mono_right atBot_le_cocompact
  refine (hRL.comp hcomp).congr fun x => ?_
  dsimp only [Function.comp_apply]
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp [g]
  by_cases ht : t ∈ Set.Ioc (-T) T
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply,
      smul_eq_mul]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast; field_simp [hpi]
  · simp [ht]

/- ### Step 5: Laplace-Mellin representation, Tonelli extension, and local factorization -/

lemma integral_ofReal_eq {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

lemma hasDerivAt_neg_mul_const (s c : ℂ) :
    HasDerivAt (fun w : ℂ => -(w * c)) (-c) s := by
  simpa using ((hasDerivAt_id s).mul_const c).fun_neg


/-- Truncated `Π(e^u) - li(e^u)` in logarithmic variable `u` (zero for `u ≤ log 3`). -/
noncomputable def jExp (u : ℝ) : ℝ :=
  if u ≤ Real.log 3 then 0 else piWeight (Real.exp u) - Real.logIntegral (Real.exp u)

noncomputable def jExpConst : ℝ := |Real.logIntegralTwo| + 3

lemma jExpConst_pos : 0 < jExpConst := by
  dsimp [jExpConst]; linarith [abs_nonneg Real.logIntegralTwo]

lemma measurable_jExp : Measurable jExp := by
  have hpi : Measurable (fun u : ℝ => piWeight (Real.exp u)) :=
    measurable_piWeight.comp Real.continuous_exp.measurable
  have hli : ContinuousOn (fun u : ℝ => Real.logIntegral (Real.exp u)) (Set.Ioi (Real.log 3)) :=
    continuousOn_logIntegral_Ioi.comp Real.continuous_exp.continuousOn fun u hu => by
      have h3 : (3 : ℝ) < Real.exp u := by
        simpa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using Real.exp_lt_exp.mpr (Set.mem_Ioi.mp hu)
      show (1 : ℝ) < Real.exp u; linarith
  refine measurable_of_restrict_of_restrict_compl (s := Set.Ioi (Real.log 3)) measurableSet_Ioi ?_ ?_
  · have heq : (Set.Ioi (Real.log 3)).domRestrict jExp =
        (Set.Ioi (Real.log 3)).domRestrict (fun u => piWeight (Real.exp u) - Real.logIntegral (Real.exp u)) := by
      ext ⟨u, hu⟩; simp [Set.domRestrict, jExp, not_le.mpr (Set.mem_Ioi.mp hu)]
    rw [heq]
    exact (hpi.comp measurable_subtype_coe).sub (continuousOn_iff_continuous_domRestrict.mp hli).measurable
  · have heq : (Set.Ioi (Real.log 3))ᶜ.domRestrict jExp = fun _ => 0 := by
      ext ⟨u, hu⟩
      have hle : u ≤ Real.log 3 := not_lt.mp (by simpa using hu)
      simp [Set.domRestrict, jExp, hle]
    rw [heq]
    exact measurable_const

lemma aestronglyMeasurable_jExp : AEStronglyMeasurable jExp (volume.restrict (Set.Ioi (0 : ℝ))) :=
  measurable_jExp.aestronglyMeasurable

lemma abs_jExp_le (u : ℝ) : |jExp u| ≤ jExpConst * Real.exp u := by
  dsimp [jExp, jExpConst]
  split_ifs with h
  · rw [abs_zero]; positivity
  · push Not at h
    have h3 : (3 : ℝ) < Real.exp u := by
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using Real.exp_lt_exp.mpr h
    have h1 := abs_piWeight_le (Real.exp_pos u).le
    have h2 := abs_logIntegral_le (by linarith : (2 : ℝ) ≤ Real.exp u)
    calc |piWeight (Real.exp u) - Real.logIntegral (Real.exp u)|
        ≤ |piWeight (Real.exp u)| + |Real.logIntegral (Real.exp u)| := abs_sub _ _
      _ ≤ Real.exp u + (|Real.logIntegralTwo| + 2) * Real.exp u := by linarith
      _ = (|Real.logIntegralTwo| + 3) * Real.exp u := by ring

lemma integrableOn_jExp_pow_exp (k : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun u : ℝ => |jExp u| * u ^ k * Real.exp (-σ * u)) (Set.Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => |jExp u| * u ^ k * Real.exp (-σ * u))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((continuous_abs.comp_aestronglyMeasurable aestronglyMeasurable_jExp).mul
      (measurable_id.pow_const k).aestronglyMeasurable).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  have hδ : 0 < (σ - 1) / 2 := by linarith
  have hdom : IntegrableOn (fun u : ℝ => jExpConst * ((k ! : ℝ) / ((σ - 1) / 2) ^ k) * Real.exp (-((σ - 1) / 2) * u))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow_le : (((σ - 1) / 2) * u) ^ k / (k ! : ℝ) ≤ Real.exp (((σ - 1) / 2) * u) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have hu_le : u ^ k ≤ ((k ! : ℝ) / ((σ - 1) / 2) ^ k) * Real.exp (((σ - 1) / 2) * u) := by
    rw [mul_pow] at hpow_le
    have hfac : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hdk : (0 : ℝ) < ((σ - 1) / 2) ^ k := by positivity
    rw [div_le_iff₀ hfac] at hpow_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hdk]
    nlinarith
  have hjc := jExpConst_pos
  calc
    |jExp u| * u ^ k * Real.exp (-σ * u)
        ≤ (jExpConst * Real.exp u) * (((k ! : ℝ) / ((σ - 1) / 2) ^ k) * Real.exp (((σ - 1) / 2) * u)) *
            Real.exp (-σ * u) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul (abs_jExp_le u) hu_le (by positivity) (by positivity))
            (Real.exp_pos _).le
    _ = jExpConst * ((k ! : ℝ) / ((σ - 1) / 2) ^ k) *
          (Real.exp u * Real.exp (((σ - 1) / 2) * u) * Real.exp (-σ * u)) := by ring
    _ = jExpConst * ((k ! : ℝ) / ((σ - 1) / 2) ^ k) * Real.exp (-((σ - 1) / 2) * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

lemma hasDerivAt_laplace_jExp {s0 : ℂ} (hs0 : 1 < s0.re) :
    HasDerivAt (fun s : ℂ => ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * Complex.exp (-(s * (u : ℂ))))
      (-(∫ u in Set.Ioi (0 : ℝ), ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s0 * (u : ℂ))))) s0 := by
  set δ : ℝ := (s0.re - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let σ0 : ℝ := 1 + δ
  have hσ0 : 1 < σ0 := by dsimp [σ0]; linarith
  have hre_ge : ∀ s ∈ Metric.ball s0 δ, σ0 ≤ s.re := by
    intro s hs
    have h1 : |s.re - s0.re| ≤ ‖s - s0‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s0)
    have h2 : ‖s - s0‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
    dsimp [σ0, δ] at *; linarith
  let F : ℂ → ℝ → ℂ := fun s u => (jExp u : ℂ) * Complex.exp (-(s * (u : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun s u => -(((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ))))
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (0 : ℝ))) := fun s =>
    (Complex.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_jExp).mul (by fun_prop)
  have hF'_meas : AEStronglyMeasurable (F' s0) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (measurable_id.aestronglyMeasurable.mul aestronglyMeasurable_jExp)).mul (by fun_prop)).neg
  have hF_int : IntegrableOn (F s0) (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_jExp_pow_exp 0 hs0).mono' (hF_meas s0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, neg_re, mul_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero, pow_zero, mul_one, neg_mul]
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun u => |jExp u| * u ^ 1 * Real.exp (-σ0 * u))
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have hre := hre_ge s hs
      dsimp [F']
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu0,
        Complex.norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, pow_one]
      have hexp : Real.exp (-(s.re * u)) ≤ Real.exp (-σ0 * u) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc
        u * |jExp u| * Real.exp (-(s.re * u)) = |jExp u| * u * Real.exp (-(s.re * u)) := by ring
        _ ≤ |jExp u| * u * Real.exp (-σ0 * u) := mul_le_mul_of_nonneg_left hexp (by positivity))
    (integrableOn_jExp_pow_exp 1 hσ0)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ s _
      dsimp [F, F']
      have h1 := hasDerivAt_neg_mul_const s (u : ℂ)
      have h2 := h1.cexp.const_mul (jExp u : ℂ)
      refine h2.congr_deriv ?_
      push_cast; ring)).2
  simpa [F', integral_neg] using hdiff

lemma logDeriv_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (z : ℂ)
    (hF : ∀ i ∈ s, DifferentiableAt ℂ (F i) z) (hne : ∀ i ∈ s, F i z ≠ 0) :
    deriv (fun w => ∏ i ∈ s, F i w) z / (∏ i ∈ s, F i z) =
      ∑ i ∈ s, deriv (F i) z / F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : DifferentiableAt ℂ (fun w => ∏ i ∈ s, F i w) z :=
      DifferentiableAt.fun_finsetProd fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hnea := hne a (Finset.mem_insert_self a s)
    have hnes : (∏ i ∈ s, F i z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_insert_of_mem hi)
    have hprod_eq : (fun w => ∏ i ∈ insert a s, F i w) =
        fun w => F a w * (∏ i ∈ s, F i w) := by
      ext w; exact Finset.prod_insert ha
    rw [hprod_eq, Finset.prod_insert ha, Finset.sum_insert ha,
      deriv_fun_mul hFa hFs, add_div,
      mul_div_mul_right _ _ hnes, mul_div_mul_left _ _ hnea,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
         (fun i hi => hne i (Finset.mem_insert_of_mem hi))]

lemma intervalIntegrable_abs_log_abs_sub (a b c : ℝ) :
    IntervalIntegrable (fun t : ℝ => abs (Real.log |t - c|)) volume a b := by
  have h1 : IntervalIntegrable (fun u : ℝ => Real.log u) volume (a - c) (b - c) :=
    intervalIntegral.intervalIntegrable_log'
  have h2 : IntervalIntegrable (fun u : ℝ => |Real.log u|) volume (a - c) (b - c) := h1.abs
  have h3 := h2.comp_sub_right c
  simp only [sub_add_cancel] at h3
  refine h3.congr_ae ?_
  filter_upwards with t
  simp [Real.log_abs]


set_option maxHeartbeats 1600000 in
theorem fejer_explicit_formula_upper {B0 : ℝ} (hB0 : 1 ≤ B0)
    (hJ : ∀ᶠ x : ℝ in atTop, piWeight x - Real.logIntegral x ≤ B0 * (Real.sqrt x / Real.log x))
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → zetaReg s ≠ 0)
    (T : ℝ) (Z : Finset ℝ) (hT : 2 ≤ T)
    (hZ : ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ zetaReg (1 / 2 + (g : ℂ) * Complex.I) = 0) :
    ∀ᶠ k : ℕ in atTop,
      (∑ g ∈ Z, let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (-g / T) : ℂ)
                ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
                  ((1 - g / T) * (-(v.re / 2 + g * v.im)) / (1 / 4 + g ^ 2))) ≤ B0 + 1 := by
  classical
  have hTpos : 0 < T := by linarith
  let P3 : ℂ → ℂ := fun s =>
    ∑ m ∈ Finset.Ico (1 : ℕ) 3, (piWeight (m : ℝ) : ℂ) * ((m : ℂ) ^ (-s) - ((m : ℂ) + 1) ^ (-s))
  have hP3_diff : Differentiable ℂ P3 := by
    refine Differentiable.fun_sum fun m hm => ?_
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    exact (differentiable_const _).mul
      (((differentiable_const _).cpow differentiable_id.neg (fun _ => Or.inl (by simp [hmpos]))).sub
        ((differentiable_const _).cpow differentiable_id.neg (fun _ => Or.inl (by simp; positivity))))
  obtain ⟨Eli3, hEli3_diff, hEli3_eq⟩ := exists_entire_logIntegral_mellin 3 le_rfl
  let E_full : ℂ → ℂ := fun s => -P3 s - Eli3 s
  have hE_full_diff : Differentiable ℂ E_full := hP3_diff.neg.sub hEli3_diff
  let Mfun : ℂ → ℂ := fun s => zetaReg s * Complex.exp (E_full s)
  have hM_diff : Differentiable ℂ Mfun := zetaReg_differentiable.mul hE_full_diff.cexp
  have hM_eq_zero : ∀ s : ℂ, Mfun s = 0 ↔ zetaReg s = 0 := fun s => by
    dsimp [Mfun]; simp [Complex.exp_ne_zero]
  have hM_RH : ∀ s : ℂ, 1 / 2 < s.re → Mfun s ≠ 0 := fun s hs =>
    mt (hM_eq_zero s).mp (hRH s hs)
  have Mfun_real_ne_zero : ∀ {σ : ℝ}, 0 < σ → Mfun (σ : ℂ) ≠ 0 := fun hσ =>
    mul_ne_zero (zetaReg_real_ne_zero hσ) (Complex.exp_ne_zero _)
  have hM_ord : ∀ z : ℂ, analyticOrderAt Mfun z = analyticOrderAt zetaReg z := fun z => by
    have hev : Mfun = zetaReg * (fun w => Complex.exp (E_full w)) := rfl
    rw [hev, analyticOrderAt_mul (zetaReg_differentiable.analyticAt z) (hE_full_diff.cexp.analyticAt z),
      (hE_full_diff.cexp.analyticAt z).analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _), add_zero]
  have hZ_M : ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ Mfun (1 / 2 + (g : ℂ) * Complex.I) = 0 := fun g => by
    rw [hZ g, hM_eq_zero]
  have hM_eq_lap : ∀ s : ℂ, 1 < s.re →
      Mfun s = Complex.exp (s * ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * Complex.exp (-(s * (u : ℂ)))) := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
    have hsub_int : ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * Complex.exp (-(s * (u : ℂ))) =
        ∫ t in Set.Ioi (3 : ℝ), ((piWeight t - Real.logIntegral t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hunion : Set.Ioc (0 : ℝ) (Real.log 3) ∪ Set.Ioi (Real.log 3) = Set.Ioi (0 : ℝ) :=
        Set.Ioc_union_Ioi_eq_Ioi hlog3_pos.le
      have hint_all : IntegrableOn (fun u : ℝ => (jExp u : ℂ) * Complex.exp (-(s * (u : ℂ)))) (Set.Ioi (0 : ℝ)) := by
        refine (integrableOn_jExp_pow_exp 0 hs).mono'
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_jExp).mul (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, neg_re, mul_re,
          ofReal_re, ofReal_im, mul_zero, sub_zero, pow_zero, mul_one, neg_mul]
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_all.mono_set Set.Ioc_subset_Ioi_self) (hint_all.mono_set (Set.Ioi_subset_Ioi hlog3_pos.le))]
      have hzero : ∫ u in Set.Ioc (0 : ℝ) (Real.log 3), (jExp u : ℂ) * Complex.exp (-(s * (u : ℂ))) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        dsimp [jExp]; rw [if_pos hu.2]; simp
      rw [hzero, zero_add]
      have hcomp := integral_comp_exp_Ioi (fun t : ℝ => ((piWeight t - Real.logIntegral t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Real.log 3)
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hcomp
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hgt : ¬ u ≤ Real.log 3 := not_le.mpr hu
      dsimp [jExp]; rw [if_neg hgt]
      rw [Complex.ofReal_exp,
        show Complex.exp (u : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (u : ℂ)) by
          rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
            show Complex.log (Complex.exp (u : ℂ)) = (u : ℂ) by
              rw [← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp],
            mul_comm]]
      have : Complex.exp (u : ℂ) * (((piWeight (Real.exp u) - Real.logIntegral (Real.exp u) : ℝ) : ℂ) *
          Complex.exp (-(s + 1) * (u : ℂ))) =
          ((piWeight (Real.exp u) - Real.logIntegral (Real.exp u) : ℝ) : ℂ) *
          (Complex.exp (u : ℂ) * Complex.exp (-(s + 1) * (u : ℂ))) := by ring
      rw [this, ← Complex.exp_add]; congr 3; ring
    have hint_pi : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (3 : ℝ)) :=
      (integrableOn_piWeight_cpow hs).mono_set (Set.Ioi_subset_Ioi (by norm_num))
    have hint_li : IntegrableOn (fun t : ℝ => (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (3 : ℝ)) :=
      integrableOn_logIntegral_cpow (N := 3) le_rfl hs
    have hsplit : ∫ t in Set.Ioi (3 : ℝ), ((piWeight t - Real.logIntegral t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Set.Ioi (3 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) -
        (∫ t in Set.Ioi (3 : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      have hfun : (fun t : ℝ => ((piWeight t - Real.logIntegral t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
          (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) - (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
        ext t; push_cast; ring
      rw [hfun, integral_sub hint_pi hint_li]
    have hpi_split : ∫ t in Set.Ioi (1 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Set.Ioc (1 : ℝ) (3 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
        (∫ t in Set.Ioi (3 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      have hunion : Set.Ioc (1 : ℝ) (3 : ℝ) ∪ Set.Ioi (3 : ℝ) = Set.Ioi (1 : ℝ) :=
        Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((integrableOn_piWeight_cpow hs).mono_set Set.Ioc_subset_Ioi_self) hint_pi]
    have hP3_eq : s * ∫ t in Set.Ioc (1 : ℝ) (3 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) = P3 s := by
      have h := integral_Ioc_piWeight_eq_sum 3 (by omega) (by linarith : 0 < s.re)
      simpa [P3] using h
    rw [hsub_int, hsplit, mul_sub]
    have hrearr : s * ∫ t in Set.Ioi (3 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (s * ∫ t in Set.Ioi (1 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) - P3 s := by
      rw [hpi_split, mul_add, hP3_eq]; ring
    rw [hrearr, Complex.exp_sub, Complex.exp_sub, ← riemannZeta_eq_exp_mul_integral hs]
    have hEli3_s : Complex.exp (s * ∫ t in Set.Ioi (3 : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
        (s - 1)⁻¹ * Complex.exp (Eli3 s) := by simpa using hEli3_eq s hs
    rw [hEli3_s]
    dsimp [Mfun, E_full]
    rw [zetaReg_of_ne_one hs1, Complex.exp_sub, Complex.exp_neg]
    have hs1sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hEne1 : Complex.exp (P3 s) ≠ 0 := Complex.exp_ne_zero _
    have hEne2 : Complex.exp (Eli3 s) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hs1sub, hEne1, hEne2]
  have hM_conj : ∀ s : ℂ, Mfun (starRingEnd ℂ s) = starRingEnd ℂ (Mfun s) := by
    have hdiff : Differentiable ℂ (fun w => starRingEnd ℂ (Mfun (starRingEnd ℂ w))) := fun w =>
      differentiableAt_conj_comp (hM_diff _)
    have han1 : AnalyticOnNhd ℂ (fun w => starRingEnd ℂ (Mfun (starRingEnd ℂ w))) Set.univ :=
      hdiff.differentiableOn.analyticOnNhd isOpen_univ
    have han2 : AnalyticOnNhd ℂ Mfun Set.univ :=
      hM_diff.differentiableOn.analyticOnNhd isOpen_univ
    have hev : (fun w => starRingEnd ℂ (Mfun (starRingEnd ℂ w))) =ᶠ[𝓝 (2 : ℂ)] Mfun := by
      refine Filter.eventually_of_mem
        ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)) ?_
      intro w hw
      dsimp only
      have hcw : 1 < (starRingEnd ℂ w).re := by simpa using hw
      rw [hM_eq_lap (starRingEnd ℂ w) hcw, hM_eq_lap w hw, ← Complex.exp_conj, map_mul, Complex.conj_conj]
      congr 2
      have hconj_int : starRingEnd ℂ (∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * Complex.exp (-(starRingEnd ℂ w * (u : ℂ)))) =
          ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * Complex.exp (-(w * (u : ℂ))) := by
        have hint_cw : IntegrableOn (fun u : ℝ => (jExp u : ℂ) * Complex.exp (-(starRingEnd ℂ w * (u : ℂ)))) (Set.Ioi (0 : ℝ)) := by
          refine (integrableOn_jExp_pow_exp 0 hcw).mono'
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_jExp).mul (by fun_prop)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, neg_re, mul_re,
            ofReal_re, ofReal_im, mul_zero, sub_zero, pow_zero, mul_one, neg_mul]
        change (Complex.conjCLE : ℂ →L[ℝ] ℂ) _ = _
        rw [← ContinuousLinearMap.integral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ) hint_cw]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_conj]
      exact hconj_int
    intro s
    have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ (Set.mem_univ 2) hev (Set.mem_univ s)
    simpa using congrArg (starRingEnd ℂ) heq
  let Hhalf : Set ℂ := {s : ℂ | 1 / 2 < s.re}
  have hH_open : IsOpen Hhalf := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hH_conv : Convex ℝ Hhalf := convex_halfSpace_re_gt (1 / 2)
  have h2_mem : (2 : ℂ) ∈ Hhalf := by simp [Hhalf]; norm_num
  have hint_real2 : IntegrableOn (fun u : ℝ => jExp u * Real.exp (-2 * u)) (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_jExp_pow_exp 0 (by norm_num : (1 : ℝ) < 2)).mono'
      (aestronglyMeasurable_jExp.mul (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, mul_one]
  let r2_log : ℝ := 2 * ∫ u in Set.Ioi (0 : ℝ), jExp u * Real.exp (-2 * u)
  have hv0 : Complex.exp (r2_log : ℂ) = Mfun (2 : ℂ) := by
    rw [hM_eq_lap 2 (by simp)]
    dsimp [r2_log]
    congr 1
    have heq_fn : (fun u : ℝ => (jExp u : ℂ) * Complex.exp (-((2 : ℂ) * (u : ℂ)))) =
        fun u : ℝ => ((jExp u * Real.exp (-2 * u) : ℝ) : ℂ) := by
      ext u; rw [Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; ring
    rw [heq_fn, integral_ofReal_eq hint_real2]; push_cast; ring
  obtain ⟨logMfun, hlogMfun_2, hlogMfun_deriv, hlogMfun_exp⟩ :=
    exists_holomorphic_log_on_convex hH_open hH_conv h2_mem
      hM_diff.differentiableOn hM_RH (r2_log : ℂ) hv0
  have hlogMfun_diff : DifferentiableOn ℂ logMfun Hhalf := fun s hs =>
    (hlogMfun_deriv s hs).differentiableAt.differentiableWithinAt
  have hlogMfun_eq_lap : ∀ s : ℂ, 1 < s.re →
      logMfun s = s * ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * Complex.exp (-(s * (u : ℂ))) := by
    let F : ℂ → ℂ := fun s => s * ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * Complex.exp (-(s * (u : ℂ)))
    have hH1_open : IsOpen {s : ℂ | 1 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have hH1_conv : Convex ℝ {s : ℂ | 1 < s.re} := convex_halfSpace_re_gt 1
    have hF_diff : DifferentiableOn ℂ F {s : ℂ | 1 < s.re} := fun s hs =>
      ((hasDerivAt_id s).mul (hasDerivAt_laplace_jExp hs)).differentiableAt.differentiableWithinAt
    have hF_deriv : ∀ s : ℂ, 1 < s.re → HasDerivAt F (deriv Mfun s / Mfun s) s := by
      intro s hs
      have h1 : HasDerivAt (fun w => Complex.exp (F w)) (Complex.exp (F s) * deriv F s) s :=
        ((hF_diff.differentiableAt (hH1_open.mem_nhds hs)).hasDerivAt).cexp
      have h2 : HasDerivAt (fun w => Complex.exp (F w)) (deriv Mfun s) s := by
        refine (hM_diff s).hasDerivAt.congr_of_eventuallyEq ?_
        filter_upwards [hH1_open.mem_nhds hs] with w hw
        exact (hM_eq_lap w hw).symm
      have heq := h1.unique h2
      rw [← hM_eq_lap s hs] at heq
      have hne := hM_RH s (by linarith)
      have hdv : deriv F s = deriv Mfun s / Mfun s := by
        field_simp [hne]; linear_combination heq
      rw [← hdv]
      exact (hF_diff.differentiableAt (hH1_open.mem_nhds hs)).hasDerivAt
    have hdiff_zero : ∀ s ∈ {w : ℂ | 1 < w.re}, HasDerivAt (fun w => logMfun w - F w) 0 s := fun s hs => by
      have hsre : 1 < s.re := hs
      exact ((hlogMfun_deriv s (show 1 / 2 < s.re by linarith)).sub (hF_deriv s hsre)).congr_deriv (sub_self _)
    have hF2 : F (2 : ℂ) = logMfun (2 : ℂ) := by
      dsimp [F]
      have heq_fn : (fun u : ℝ => (jExp u : ℂ) * Complex.exp (-((2 : ℂ) * (u : ℂ)))) =
          fun u : ℝ => ((jExp u * Real.exp (-2 * u) : ℝ) : ℂ) := by
        ext u; rw [Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; ring
      rw [heq_fn, integral_ofReal_eq hint_real2, hlogMfun_2]
      dsimp [r2_log]; push_cast; ring
    intro s hs
    have h0 : logMfun s - F s = logMfun 2 - F 2 := hH1_conv.is_const_of_fderivWithin_eq_zero
      (f := fun w => logMfun w - F w)
      (fun w hw => (hdiff_zero w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen hH1_open hw, (hdiff_zero w hw).hasFDerivAt.fderiv]; simp)
      hs (by simp : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})
    rw [hF2, sub_self] at h0
    exact sub_eq_zero.mp h0
  have huJ_eq : ∀ s : ℂ, 1 < s.re →
      ∫ u in Set.Ioi (0 : ℝ), ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ))) =
        -(deriv Mfun s / (s * Mfun s)) + logMfun s / s ^ 2 := by
    intro s hs
    have hsne : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
    have hLne : Mfun s ≠ 0 := hM_RH s (by linarith)
    have h1 := hasDerivAt_laplace_jExp hs
    have h2 : HasDerivAt (fun w : ℂ => logMfun w / w)
        ((deriv Mfun s / Mfun s * s - logMfun s * 1) / s ^ 2) s :=
      (hlogMfun_deriv s (by change 1 / 2 < s.re; linarith)).div (hasDerivAt_id s) hsne
    have h2' : HasDerivAt (fun w : ℂ => ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * Complex.exp (-(w * (u : ℂ))))
        ((deriv Mfun s / Mfun s * s - logMfun s * 1) / s ^ 2) s := by
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs] with w hw
      have hwre : 1 < w.re := hw
      have hwne : w ≠ 0 := fun h => by rw [h, zero_re] at hwre; linarith
      rw [hlogMfun_eq_lap w hwre, mul_div_cancel_left₀ _ hwne]
    have heq := h1.unique h2'
    have hneg : ∫ u in Set.Ioi (0 : ℝ), ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ))) =
        -((deriv Mfun s / Mfun s * s - logMfun s * 1) / s ^ 2) := by
      linear_combination -heq
    rw [hneg]
    field_simp [hsne, hLne]; ring
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hJ
  let u1 : ℝ := max (Real.log (max X0 3)) 40
  have hu1_ge40 : 40 ≤ u1 := le_max_right _ _
  have hu1_pos : 0 < u1 := by linarith
  let Gfun : ℝ → ℝ := fun u => (B0 + 1) * Real.exp (u / 2) - u * jExp u
  have hG_meas : Measurable Gfun :=
    (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_id.div_const 2))).sub
      (measurable_id.mul measurable_jExp)
  have hG_nonneg : ∀ u ∈ Set.Ioi u1, 0 ≤ Gfun u := by
    intro u hu
    have hu40 : 40 ≤ u := le_trans hu1_ge40 (Set.mem_Ioi.mp hu).le
    have hupos : 0 < u := by linarith
    have hmax_pos : (0 : ℝ) < max X0 3 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hexp_ge : max X0 3 ≤ Real.exp u := by
      have h1 : Real.log (max X0 3) ≤ u := le_trans (le_max_left _ _) (Set.mem_Ioi.mp hu).le
      simpa [Real.exp_log hmax_pos] using Real.exp_le_exp.mpr h1
    have hexp_gt3 : (3 : ℝ) < Real.exp u := by
      have h1 : Real.log 3 < u := by
        have hlog3_lt : Real.log 3 < 40 := by
          have : Real.log 3 < 3 := lt_trans (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)) (by norm_num)
          linarith
        linarith
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using Real.exp_lt_exp.mpr h1
    have hlog3_lt_u : Real.log 3 < u := by
      have := Real.log_lt_log (by norm_num) hexp_gt3
      rwa [Real.log_exp] at this
    have hJhi := hX0 (Real.exp u) (le_trans (le_max_left _ _) hexp_ge)
    have hsqrt : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
      rw [show Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) by
        rw [← Real.exp_add]; congr 1; ring, Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [hsqrt, Real.log_exp] at hJhi
    dsimp [Gfun, jExp]
    rw [if_neg (not_le.mpr hlog3_lt_u)]
    have hmul := mul_le_mul_of_nonneg_left hJhi hupos.le
    rw [show u * (B0 * (Real.exp (u / 2) / u)) = B0 * Real.exp (u / 2) by field_simp [hupos.ne']] at hmul
    have hexp_pos : 0 < Real.exp (u / 2) := Real.exp_pos _
    linarith
  -- Analytic right-hand side Phi(s) on Hhalf
  let Phi : ℂ → ℂ := fun s =>
    (deriv Mfun s / (s * Mfun s)) - logMfun s / s ^ 2 +
      (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ)))) +
      ((B0 + 1 : ℝ) : ℂ) * (Complex.exp (-((s - 1 / 2) * (u1 : ℂ))) / (s - 1 / 2))
  have hint_fin_diff : Differentiable ℂ
      (fun s : ℂ => ∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ)))) := by
    intro s0
    let F : ℂ → ℝ → ℂ := fun s u => ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ)))
    let F' : ℂ → ℝ → ℂ := fun s u => -(((u ^ 2 * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ))))
    have hmeas_F : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioc 0 u1)) := fun s =>
      ((Complex.continuous_ofReal.measurable.comp (measurable_id.mul measurable_jExp)).mul (by fun_prop)).aestronglyMeasurable
    have hmeas_F' : AEStronglyMeasurable (F' s0) (volume.restrict (Set.Ioc 0 u1)) :=
      (((Complex.continuous_ofReal.measurable.comp ((measurable_id.pow_const 2).mul measurable_jExp)).mul (by fun_prop)).neg).aestronglyMeasurable
    let B : ℝ := u1 ^ 2 * (jExpConst * Real.exp u1) * Real.exp ((‖s0‖ + 1) * u1)
    have hF_int : IntegrableOn (F s0) (Set.Ioc 0 u1) := by
      refine (integrableOn_const (C := u1 * (jExpConst * Real.exp u1) * Real.exp (‖s0‖ * u1))
        (hs := measure_Ioc_lt_top.ne)).mono' (hmeas_F s0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 ≤ u := hu.1.le
      dsimp [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu0, Complex.norm_exp,
        neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have hre_le : -(s0.re * u) ≤ ‖s0‖ * u1 := by
        have h1 : -s0.re ≤ ‖s0‖ := by
          have := (abs_le.mp (Complex.abs_re_le_norm s0)).1; linarith
        nlinarith [hu.2, norm_nonneg s0]
      have := jExpConst_pos
      exact mul_le_mul (mul_le_mul hu.2 ((abs_jExp_le u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) jExpConst_pos.le))
        (abs_nonneg _) hu1_pos.le) (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le (by positivity)
    have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ => B)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      (Filter.Eventually.of_forall hmeas_F) hF_int hmeas_F'
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu s hs
        have hu0 : 0 ≤ u := hu.1.le
        have hsnorm : ‖s‖ ≤ ‖s0‖ + 1 := by
          have h1 : ‖s - s0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
          calc ‖s‖ = ‖(s - s0) + s0‖ := by ring_nf
            _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
            _ ≤ ‖s0‖ + 1 := by linarith
        dsimp [F', B]
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg u), Complex.norm_exp, neg_re, mul_re, ofReal_re, ofReal_im,
          mul_zero, sub_zero]
        have hre_le : -(s.re * u) ≤ (‖s0‖ + 1) * u1 := by
          have h1 : -s.re ≤ ‖s‖ := by
            have := (abs_le.mp (Complex.abs_re_le_norm s)).1; linarith
          nlinarith [hu.2, norm_nonneg s]
        have := jExpConst_pos
        exact mul_le_mul
          (mul_le_mul (pow_le_pow_left₀ hu0 hu.2 2) ((abs_jExp_le u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) jExpConst_pos.le))
            (abs_nonneg _) (sq_nonneg u1))
          (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le (by positivity))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _ s _
        dsimp [F, F']
        have h1 := hasDerivAt_neg_mul_const s (u : ℂ)
        have h2 := h1.cexp.const_mul ((u * jExp u : ℝ) : ℂ)
        refine h2.congr_deriv ?_
        push_cast; ring)).2
    exact hdiff.differentiableAt
  have hPhi_diff : DifferentiableOn ℂ Phi Hhalf := by
    intro s hs
    have hsre : 1 / 2 < s.re := hs
    have hsne : s ≠ 0 := fun h => by rw [h, zero_re] at hsre; linarith
    have hs_half_ne : s - 1 / 2 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hLne := hM_RH s hsre
    have h1 : DifferentiableAt ℂ (fun w => deriv Mfun w / (w * Mfun w)) s :=
      (hM_diff.deriv s).div ((differentiableAt_id).mul (hM_diff s))
        (mul_ne_zero hsne hLne)
    have h2 : DifferentiableAt ℂ (fun w => logMfun w / w ^ 2) s :=
      (hlogMfun_diff.differentiableAt (hH_open.mem_nhds hs)).div (differentiableAt_id.pow 2)
        (pow_ne_zero 2 hsne)
    have h3 : DifferentiableAt ℂ
        (fun w => ((B0 + 1 : ℝ) : ℂ) * (Complex.exp (-((w - 1 / 2) * (u1 : ℂ))) / (w - 1 / 2))) s := by
      refine (differentiableAt_const _).mul ?_
      refine ((((differentiableAt_id.sub (differentiableAt_const _)).mul
        (differentiableAt_const _)).neg).cexp).div
        (differentiableAt_id.sub (differentiableAt_const _)) hs_half_ne
    exact (((h1.sub h2).add (hint_fin_diff s)).add h3).differentiableWithinAt
  -- For Re(s) > 1, Phi s = ∫_{Ioi u1} Gfun u * exp(-s*u)
  have hPhi_eq_G_gt1 : ∀ s : ℂ, 1 < s.re →
      Phi s = ∫ u in Set.Ioi u1, (Gfun u : ℂ) * Complex.exp (-(s * (u : ℂ))) := by
    intro s hs
    have hint_uJ : IntegrableOn (fun u : ℝ => ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ))))
        (Set.Ioi (0 : ℝ)) := by
      refine (integrableOn_jExp_pow_exp 1 hs).mono'
        (((Complex.continuous_ofReal.measurable.comp (measurable_id.mul measurable_jExp)).mul (by fun_prop)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu0, Complex.norm_exp,
        neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, pow_one, neg_mul]
      linarith [mul_comm u |jExp u|]
    have hsplit : ∫ u in Set.Ioi (0 : ℝ), ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ))) =
        (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ)))) +
        (∫ u in Set.Ioi u1, ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ)))) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hu1_pos.le,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hint_uJ.mono_set Set.Ioc_subset_Ioi_self)
          (hint_uJ.mono_set (Set.Ioi_subset_Ioi hu1_pos.le))]
    have hexp_int : ∫ u in Set.Ioi u1,
        ((B0 + 1) * Real.exp (u / 2) : ℂ) * Complex.exp (-(s * (u : ℂ))) =
        ((B0 + 1 : ℝ) : ℂ) * (Complex.exp (-((s - 1 / 2) * (u1 : ℂ))) / (s - 1 / 2)) := by
      have hcongr : ∀ u : ℝ,
          (((B0 + 1) * Real.exp (u / 2) : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ))) =
          ((B0 + 1 : ℝ) : ℂ) * Complex.exp ((-(s - 1 / 2)) * (u : ℂ)) := fun u => by
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        push_cast
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; ring
      have hcongr' : Set.EqOn
          (fun u : ℝ => ((B0 + 1) * Real.exp (u / 2) : ℂ) * Complex.exp (-(s * (u : ℂ))))
          (fun u : ℝ => ((B0 + 1 : ℝ) : ℂ) * Complex.exp ((-(s - 1 / 2)) * (u : ℂ))) (Set.Ioi u1) := by
        intro u _; simpa using hcongr u
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr', integral_const_mul,
        integral_exp_mul_complex_Ioi (by simp; linarith) u1]
      congr 1
      have hsne : s - 1 / 2 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      field_simp [hsne]
    have hint_exp_half : IntegrableOn
        (fun u : ℝ => ((B0 + 1) * Real.exp (u / 2) : ℂ) * Complex.exp (-(s * (u : ℂ))))
        (Set.Ioi u1) := by
      have h1 := (integrableOn_exp_mul_complex_Ioi (a := -(s - 1 / 2)) (by simp; linarith) u1).const_mul
        ((B0 + 1 : ℝ) : ℂ)
      refine IntegrableOn.congr_fun h1 (fun u _ => ?_) measurableSet_Ioi
      have : ((B0 + 1 : ℝ) : ℂ) * Complex.exp (-(s - 1 / 2) * (u : ℂ)) =
          ((B0 + 1) * Real.exp (u / 2) : ℂ) * Complex.exp (-(s * (u : ℂ))) := by
        rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
        push_cast; congr 2; ring
      simpa using this
    have hG_split : (fun u : ℝ => (Gfun u : ℂ) * Complex.exp (-(s * (u : ℂ)))) =
        fun u : ℝ => ((B0 + 1) * Real.exp (u / 2) : ℂ) * Complex.exp (-(s * (u : ℂ))) -
          ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(s * (u : ℂ))) := by
      ext u; dsimp [Gfun]; push_cast; ring
    rw [hG_split, integral_sub hint_exp_half (hint_uJ.mono_set (Set.Ioi_subset_Ioi hu1_pos.le)),
      hexp_int]
    dsimp [Phi]
    have h3 := huJ_eq s hs
    rw [hsplit] at h3
    linear_combination h3
  -- Iterated derivatives of Phi at s = 2 via induction on k
  have hG_pow_int : ∀ (k : ℕ) {σ : ℝ}, 1 < σ →
      IntegrableOn (fun u : ℝ => |Gfun u| * u ^ k * Real.exp (-σ * u)) (Set.Ioi u1) := by
    intro k σ hσ
    have h1 := (integrableOn_jExp_pow_exp (k + 1) hσ).mono_set (Set.Ioi_subset_Ioi hu1_pos.le)
    have h2 : IntegrableOn (fun u : ℝ => (B0 + 1) * Real.exp (u / 2) * u ^ k * Real.exp (-σ * u))
        (Set.Ioi u1) := by
      have hδ : 0 < (σ - 1 / 2) / 2 := by linarith
      have hdom : IntegrableOn
          (fun u : ℝ => (B0 + 1) * ((k ! : ℝ) / ((σ - 1 / 2) / 2) ^ k) *
            Real.exp (-((σ - 1 / 2) / 2) * u)) (Set.Ioi u1) :=
        (integrableOn_exp_mul_Ioi (by linarith) u1).const_mul _
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
      rw [Real.norm_of_nonneg (by positivity)]
      have hpow_le : (((σ - 1 / 2) / 2) * u) ^ k / (k ! : ℝ) ≤ Real.exp (((σ - 1 / 2) / 2) * u) :=
        Real.pow_div_factorial_le_exp _ (by positivity) k
      have hu_le : u ^ k ≤ ((k ! : ℝ) / ((σ - 1 / 2) / 2) ^ k) * Real.exp (((σ - 1 / 2) / 2) * u) := by
        rw [mul_pow] at hpow_le
        have hfac : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hdk : (0 : ℝ) < ((σ - 1 / 2) / 2) ^ k := by positivity
        rw [div_le_iff₀ hfac] at hpow_le
        rw [div_mul_eq_mul_div, le_div_iff₀ hdk]
        nlinarith
      calc
        (B0 + 1) * Real.exp (u / 2) * u ^ k * Real.exp (-σ * u)
            ≤ (B0 + 1) * Real.exp (u / 2) *
                (((k ! : ℝ) / ((σ - 1 / 2) / 2) ^ k) * Real.exp (((σ - 1 / 2) / 2) * u)) *
                Real.exp (-σ * u) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hu_le (by positivity)) (Real.exp_pos _).le
        _ = (B0 + 1) * ((k ! : ℝ) / ((σ - 1 / 2) / 2) ^ k) *
              (Real.exp (u / 2) * Real.exp (((σ - 1 / 2) / 2) * u) * Real.exp (-σ * u)) := by ring
        _ = (B0 + 1) * ((k ! : ℝ) / ((σ - 1 / 2) / 2) ^ k) *
              Real.exp (-((σ - 1 / 2) / 2) * u) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    refine (h1.add h2).mono' ((hG_meas.abs.mul (measurable_id.pow_const k)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
    rw [Real.norm_of_nonneg (by positivity)]
    have habs : |Gfun u| ≤ u * |jExp u| + (B0 + 1) * Real.exp (u / 2) := by
      dsimp [Gfun]
      calc
        |(B0 + 1) * Real.exp (u / 2) - u * jExp u|
            ≤ |(B0 + 1) * Real.exp (u / 2)| + |u * jExp u| := abs_sub _ _
        _ = u * |jExp u| + (B0 + 1) * Real.exp (u / 2) := by
              rw [abs_of_pos (mul_pos (by linarith) (Real.exp_pos (u / 2))), abs_mul, abs_of_nonneg hu0]; ring
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (pow_nonneg hu0 k))
      (Real.exp_pos (-σ * u)).le
    have hlhs : (u * |jExp u| + (B0 + 1) * Real.exp (u / 2)) * u ^ k * Real.exp (-σ * u) =
        |jExp u| * u ^ (k + 1) * Real.exp (-σ * u) +
          (B0 + 1) * Real.exp (u / 2) * u ^ k * Real.exp (-σ * u) := by rw [pow_succ]; ring
    exact hmul.trans_eq hlhs
  have hPhi_iterDeriv : ∀ (k : ℕ) (s : ℂ), 1 < s.re →
      iteratedDeriv k Phi s =
        (-1 : ℂ) ^ k * ∫ u in Set.Ioi u1, (Gfun u : ℂ) * (u : ℂ) ^ k * Complex.exp (-(s * (u : ℂ))) := by
    intro k
    induction k with
    | zero =>
      intro s hs; simp [iteratedDeriv_zero, hPhi_eq_G_gt1 s hs]
    | succ k ih =>
      intro s0 hs0
      rw [iteratedDeriv_succ]
      set δ : ℝ := (s0.re - 1) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let σ0 : ℝ := 1 + δ
      have hσ0 : 1 < σ0 := by dsimp [σ0]; linarith
      have hre_ge : ∀ s ∈ Metric.ball s0 δ, σ0 ≤ s.re := by
        intro s hs
        have h1 : |s.re - s0.re| ≤ ‖s - s0‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s0)
        have h2 : ‖s - s0‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
        dsimp [σ0, δ] at *; linarith
      let F : ℂ → ℝ → ℂ := fun s u => (Gfun u : ℂ) * (u : ℂ) ^ k * Complex.exp (-(s * (u : ℂ)))
      let F' : ℂ → ℝ → ℂ := fun s u => -((Gfun u : ℂ) * (u : ℂ) ^ (k + 1) * Complex.exp (-(s * (u : ℂ))))
      have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi u1)) := fun s =>
        (((Complex.continuous_ofReal.measurable.comp hG_meas).mul (by fun_prop)).mul
          (by fun_prop)).aestronglyMeasurable
      have hF'_meas : AEStronglyMeasurable (F' s0) (volume.restrict (Set.Ioi u1)) :=
        ((((Complex.continuous_ofReal.measurable.comp hG_meas).mul (by fun_prop)).mul
          (by fun_prop)).neg).aestronglyMeasurable
      have hF_int : IntegrableOn (F s0) (Set.Ioi u1) := by
        refine (hG_pow_int k hs0).mono' (hF_meas s0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
        dsimp [F]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hu0, Complex.norm_exp, neg_re, mul_re, ofReal_re, ofReal_im,
          mul_zero, sub_zero, neg_mul]
      have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
        (bound := fun u => |Gfun u| * u ^ (k + 1) * Real.exp (-σ0 * u))
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
          have hre := hre_ge s hs
          dsimp [F']
          rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hu0, Complex.norm_exp, neg_re, mul_re,
            ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
        (hG_pow_int (k + 1) hσ0)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ s _
          dsimp [F, F']
          have h1 := hasDerivAt_neg_mul_const s (u : ℂ)
          have h2 := h1.cexp.const_mul ((Gfun u : ℂ) * (u : ℂ) ^ k)
          refine h2.congr_deriv ?_
          rw [pow_succ]; ring)).2
      have hcongr : deriv (iteratedDeriv k Phi) s0 =
          deriv (fun s => (-1 : ℂ) ^ k * ∫ u in Set.Ioi u1, F s u) s0 := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs0] with w hw
        exact ih w hw
      rw [hcongr, (hdiff.const_mul ((-1 : ℂ) ^ k)).deriv]
      dsimp [F']
      rw [integral_neg, pow_succ]; ring
  -- Tonelli theorem: Gfun u * exp(-σ * u) is integrable on Ioi u1 for ALL σ > 1/2!
  have hG_int_half : ∀ σ : ℝ, 1 / 2 < σ →
      IntegrableOn (fun u : ℝ => Gfun u * Real.exp (-σ * u)) (Set.Ioi u1) := by
    intro σ hσ
    by_cases hσ1 : 1 < σ
    · refine (hG_pow_int 0 hσ1).mono' ((hG_meas.mul (by fun_prop)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (mul_nonneg (hG_nonneg u hu) (Real.exp_pos _).le),
        abs_of_nonneg (hG_nonneg u hu), pow_zero, mul_one]
    · push Not at hσ1
      have h2σ : 0 ≤ 2 - σ := by linarith
      have hball_sub : Metric.ball (2 : ℂ) (3 / 2) ⊆ Hhalf := by
        intro z hz
        have h1 : |z.re - (2 : ℂ).re| ≤ ‖z - 2‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - 2)
        have h2 : ‖z - 2‖ < 3 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
        change 1 / 2 < z.re; simp at h3; linarith
      have hσ_mem : (σ : ℂ) ∈ Metric.ball (2 : ℂ) (3 / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      have hts := (Complex.hasSum_taylorSeries_on_ball (hPhi_diff.mono hball_sub) hσ_mem).summable
      have hre_sum : Summable (fun k : ℕ =>
          ((2 - σ) ^ k / (k ! : ℝ)) * ∫ u in Set.Ioi u1, Gfun u * u ^ k * Real.exp (-2 * u)) := by
        refine (Complex.reCLM.summable hts).congr fun k => ?_
        have hiter := hPhi_iterDeriv k (2 : ℂ) (by simp)
        have hint_k : IntegrableOn (fun u : ℝ => Gfun u * u ^ k * Real.exp (-2 * u)) (Set.Ioi u1) := by
          refine (hG_pow_int k (by norm_num : (1 : ℝ) < 2)).mono'
            (((hG_meas.mul (measurable_id.pow_const k)).mul (by fun_prop)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
          rw [Real.norm_of_nonneg (by positivity [hG_nonneg u hu]), abs_of_nonneg (hG_nonneg u hu)]
        have hofR : ∫ u in Set.Ioi u1, (Gfun u : ℂ) * (u : ℂ) ^ k * Complex.exp (-((2 : ℂ) * (u : ℂ))) =
            ((∫ u in Set.Ioi u1, Gfun u * u ^ k * Real.exp (-2 * u) : ℝ) : ℂ) := by
          have hfn : (fun u : ℝ => (Gfun u : ℂ) * (u : ℂ) ^ k * Complex.exp (-((2 : ℂ) * (u : ℂ)))) =
              fun u : ℝ => ((Gfun u * u ^ k * Real.exp (-2 * u) : ℝ) : ℂ) := by
            ext u; rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
            congr 2; push_cast; ring
          rw [hfn, integral_ofReal_eq hint_k]
        rw [hiter, hofR, smul_eq_mul, smul_eq_mul]
        have hsub : ((σ : ℂ) - 2) ^ k * (-1 : ℂ) ^ k = (((2 - σ) ^ k : ℝ) : ℂ) := by
          rw [← mul_pow]; push_cast; congr 1; ring
        have hterm : ((k ! : ℂ)⁻¹ * (((σ : ℂ) - 2) ^ k * ((-1 : ℂ) ^ k *
            ((∫ u in Set.Ioi u1, Gfun u * u ^ k * Real.exp (-2 * u) : ℝ) : ℂ)))) =
            ((((2 - σ) ^ k / (k ! : ℝ)) *
              ∫ u in Set.Ioi u1, Gfun u * u ^ k * Real.exp (-2 * u) : ℝ) : ℂ) := by
          have : (k ! : ℂ)⁻¹ * (((σ : ℂ) - 2) ^ k * ((-1 : ℂ) ^ k *
              ((∫ u in Set.Ioi u1, Gfun u * u ^ k * Real.exp (-2 * u) : ℝ) : ℂ))) =
              (((σ : ℂ) - 2) ^ k * (-1 : ℂ) ^ k) * (k ! : ℂ)⁻¹ *
              ((∫ u in Set.Ioi u1, Gfun u * u ^ k * Real.exp (-2 * u) : ℝ) : ℂ) := by ring
          rw [this, hsub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv]
        change (Complex.reCLM _ ) = _
        rw [hterm, Complex.reCLM_apply, Complex.ofReal_re]
      have hlint : ∫⁻ u in Set.Ioi u1, ENNReal.ofReal (Gfun u * Real.exp (-σ * u)) < ⊤ := by
        have hpoint : ∀ u ∈ Set.Ioi u1,
            ENNReal.ofReal (Gfun u * Real.exp (-σ * u)) =
            ∑' k : ℕ, ENNReal.ofReal
              (((2 - σ) ^ k / (k ! : ℝ)) * (Gfun u * u ^ k * Real.exp (-2 * u))) := by
          intro u hu
          have hG0 := hG_nonneg u hu
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
          have hhs : HasSum (fun k : ℕ =>
              ((2 - σ) ^ k / (k ! : ℝ)) * (Gfun u * u ^ k * Real.exp (-2 * u)))
              (Gfun u * Real.exp (-σ * u)) := by
            have hexp := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((2 - σ) * u))
            have hmul := hexp.mul_right (Gfun u * Real.exp (-2 * u))
            have hlim : Real.exp ((2 - σ) * u) * (Gfun u * Real.exp (-2 * u)) = Gfun u * Real.exp (-σ * u) := by
              rw [← mul_assoc, mul_comm (Real.exp ((2 - σ) * u)), mul_assoc, ← Real.exp_add]
              congr 2; ring
            rw [hlim] at hmul
            refine hmul.congr_fun fun k => ?_
            rw [mul_pow]; ring
          rw [← hhs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hhs.summable]
        rw [setLIntegral_congr_fun measurableSet_Ioi hpoint,
          lintegral_tsum (fun k => (by fun_prop : Measurable fun u =>
            ENNReal.ofReal (((2 - σ) ^ k / (k ! : ℝ)) * (Gfun u * u ^ k * Real.exp (-2 * u)))).aemeasurable)]
        have hterm_eq : ∀ k : ℕ,
            ∫⁻ u in Set.Ioi u1, ENNReal.ofReal
              (((2 - σ) ^ k / (k ! : ℝ)) * (Gfun u * u ^ k * Real.exp (-2 * u))) =
            ENNReal.ofReal (((2 - σ) ^ k / (k ! : ℝ)) *
              ∫ u in Set.Ioi u1, Gfun u * u ^ k * Real.exp (-2 * u)) := by
          intro k
          have hint_k : IntegrableOn (fun u : ℝ => Gfun u * u ^ k * Real.exp (-2 * u)) (Set.Ioi u1) := by
            refine (hG_pow_int k (by norm_num : (1 : ℝ) < 2)).mono'
              (((hG_meas.mul (measurable_id.pow_const k)).mul (by fun_prop)).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
            rw [Real.norm_of_nonneg (by positivity [hG_nonneg u hu]), abs_of_nonneg (hG_nonneg u hu)]
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_k.const_mul _)]
          · rw [integral_const_mul]
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
            have := hG_nonneg u hu
            positivity
        simp_rw [hterm_eq]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by
          refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u hu => ?_)
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
          have := hG_nonneg u hu
          positivity) hre_sum]
        exact ENNReal.ofReal_lt_top
      refine ⟨(hG_meas.mul (by fun_prop)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact hlint
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (hG_nonneg u hu) (Real.exp_pos _).le
  -- Analytic continuation of Phi s = ∫_{Ioi u1} Gfun u * exp(-s*u) to ALL of Hhalf!
  have hPhi_eq_G : ∀ s ∈ Hhalf,
      Phi s = ∫ u in Set.Ioi u1, (Gfun u : ℂ) * Complex.exp (-(s * (u : ℂ))) := by
    let Psi : ℂ → ℂ := fun s => ∫ u in Set.Ioi u1, (Gfun u : ℂ) * Complex.exp (-(s * (u : ℂ)))
    have hPsi_diff : DifferentiableOn ℂ Psi Hhalf := by
      intro s0 hs0
      have hs0re : 1 / 2 < s0.re := hs0
      set δ : ℝ := (s0.re - 1 / 2) / 3
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let σ1 : ℝ := 1 / 2 + δ
      let σ2 : ℝ := 1 / 2 + 2 * δ
      have hσ1 : 1 / 2 < σ1 := by dsimp [σ1]; linarith
      have hre_ge : ∀ s ∈ Metric.ball s0 δ, σ2 ≤ s.re := by
        intro s hs
        have h1 : |s.re - s0.re| ≤ ‖s - s0‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s0)
        have h2 : ‖s - s0‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
        dsimp [σ2, δ] at *; linarith
      let F : ℂ → ℝ → ℂ := fun s u => (Gfun u : ℂ) * Complex.exp (-(s * (u : ℂ)))
      let F' : ℂ → ℝ → ℂ := fun s u => -((Gfun u : ℂ) * (u : ℂ) * Complex.exp (-(s * (u : ℂ))))
      have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi u1)) := fun s =>
        ((Complex.continuous_ofReal.measurable.comp hG_meas).mul (by fun_prop)).aestronglyMeasurable
      have hF'_meas : AEStronglyMeasurable (F' s0) (volume.restrict (Set.Ioi u1)) :=
        ((((Complex.continuous_ofReal.measurable.comp hG_meas).mul (by fun_prop)).mul
          (by fun_prop)).neg).aestronglyMeasurable
      have hF_int : IntegrableOn (F s0) (Set.Ioi u1) := by
        refine (hG_int_half s0.re hs0re).mono' (hF_meas s0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        dsimp [F]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG_nonneg u hu), Complex.norm_exp,
          neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]
      have hdom : IntegrableOn (fun u : ℝ => (1 / δ) * (Gfun u * Real.exp (-σ1 * u))) (Set.Ioi u1) :=
        (hG_int_half σ1 hσ1).const_mul (1 / δ)
      have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
        (bound := fun u => (1 / δ) * (Gfun u * Real.exp (-σ1 * u)))
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
          have hG0 := hG_nonneg u hu
          have hre := hre_ge s hs
          dsimp [F']
          rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG0,
            Complex.norm_real, Real.norm_of_nonneg hu0, Complex.norm_exp, neg_re, mul_re,
            ofReal_re, ofReal_im, mul_zero, sub_zero]
          have hdu : δ * u ≤ Real.exp (δ * u) := by linarith [Real.add_one_le_exp (δ * u)]
          have hu_le : u ≤ (1 / δ) * Real.exp (δ * u) := by
            rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
          have hexp_le : Real.exp (-(s.re * u)) ≤ Real.exp (-σ2 * u) :=
            Real.exp_le_exp.mpr (by nlinarith)
          calc
            Gfun u * u * Real.exp (-(s.re * u))
                ≤ Gfun u * ((1 / δ) * Real.exp (δ * u)) * Real.exp (-σ2 * u) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hu_le hG0) hexp_le (Real.exp_pos _).le (by positivity)
            _ = (1 / δ) * (Gfun u * (Real.exp (δ * u) * Real.exp (-σ2 * u))) := by ring
            _ = (1 / δ) * (Gfun u * Real.exp (-σ1 * u)) := by
                  rw [← Real.exp_add]; congr 3; dsimp [σ1, σ2]; ring)
        hdom
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ s _
          dsimp [F, F']
          have h1 := hasDerivAt_neg_mul_const s (u : ℂ)
          have h2 := h1.cexp.const_mul (Gfun u : ℂ)
          refine h2.congr_deriv ?_; ring)).2
      exact hdiff.differentiableAt.differentiableWithinAt
    have han1 : AnalyticOnNhd ℂ Phi Hhalf := hPhi_diff.analyticOnNhd hH_open
    have han2 : AnalyticOnNhd ℂ Psi Hhalf := hPsi_diff.analyticOnNhd hH_open
    have hev : Phi =ᶠ[𝓝 (2 : ℂ)] Psi := by
      refine Filter.eventually_of_mem
        ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 1 < (2 : ℂ).re)) ?_
      intro s hs; exact hPhi_eq_G_gt1 s hs
    exact fun s hs => han1.eqOn_of_preconnected_of_eventuallyEq han2 hH_conv.isPreconnected h2_mem hev hs
  -- Step 6c: Local factorization of Mfun on a convex open rectangle containing [1/2 - iT, 1/2 + iT]
  let SZ : Finset ℝ := Z ∪ Z.image Neg.neg
  let mult : ℝ → ℕ := fun g => (analyticOrderAt Mfun (1 / 2 + (g : ℂ) * Complex.I)).toNat
  have hMfun_ord_ne_top : ∀ z : ℂ, analyticOrderAt Mfun z ≠ ⊤ := by
    intro z htop
    have hev := analyticOrderAt_eq_top.mp htop
    have han : AnalyticOnNhd ℂ Mfun Set.univ := hM_diff.differentiableOn.analyticOnNhd isOpen_univ
    have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) hev (Set.mem_univ (2 : ℂ))
    exact Mfun_real_ne_zero (by norm_num : (0 : ℝ) < 2) (by simpa using h0)
  have hMfun_ord_conj : ∀ g : ℝ,
      analyticOrderAt Mfun (1 / 2 - (g : ℂ) * Complex.I) =
      analyticOrderAt Mfun (1 / 2 + (g : ℂ) * Complex.I) := by
    intro g
    set z : ℂ := 1 / 2 + (g : ℂ) * Complex.I
    set zc : ℂ := 1 / 2 - (g : ℂ) * Complex.I
    have hzc : starRingEnd ℂ z = zc := by
      dsimp [z, zc]
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hzc' : starRingEnd ℂ zc = z := by rw [← hzc, Complex.conj_conj]
    have hfin := hMfun_ord_ne_top z
    obtain ⟨f, hf_an, hfz, hfeq⟩ := (hM_diff.analyticAt z).analyticOrderAt_ne_top.mp hfin
    let n := analyticOrderNatAt Mfun z
    have hn_eq : analyticOrderAt Mfun z = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
    let fc : ℂ → ℂ := fun w => starRingEnd ℂ (f (starRingEnd ℂ w))
    have hfc_an : AnalyticAt ℂ fc zc := by
      have hdiff_on : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w :=
        (hf_an.eventually_analyticAt).mono fun w hw => hw.differentiableAt
      obtain ⟨U, hUsub, hUopen, hzU⟩ := eventually_nhds_iff.mp hdiff_on
      have hUc_open : IsOpen (starRingEnd ℂ ⁻¹' U) := hUopen.preimage Complex.continuous_conj
      have hzcU : zc ∈ starRingEnd ℂ ⁻¹' U := by change starRingEnd ℂ zc ∈ U; rwa [hzc']
      have hdiff_c : DifferentiableOn ℂ fc (starRingEnd ℂ ⁻¹' U) := fun w hw =>
        (differentiableAt_conj_comp (hUsub _ hw)).differentiableWithinAt
      exact (DifferentiableOn.analyticOnNhd hdiff_c hUc_open) zc hzcU
    have hfcz : fc zc ≠ 0 := by
      dsimp [fc]; rw [hzc']; exact (map_ne_zero (starRingEnd ℂ)).mpr hfz
    have hfeqc : ∀ᶠ w in 𝓝 zc, Mfun w = (w - zc) ^ n • fc w := by
      have hnh : Filter.Tendsto (starRingEnd ℂ) (𝓝 zc) (𝓝 z) := by
        simpa [hzc'] using Complex.continuous_conj.tendsto zc
      filter_upwards [hnh hfeq] with w hw
      have h1 := congrArg (starRingEnd ℂ) hw
      rw [← hM_conj, Complex.conj_conj, smul_eq_mul, map_mul, map_pow, map_sub,
        Complex.conj_conj, hzc] at h1
      simpa [fc, smul_eq_mul] using h1
    rw [hn_eq, (hM_diff.analyticAt zc).analyticOrderAt_eq_natCast]
    exact ⟨fc, hfc_an, hfcz, hfeqc⟩
  have hmult_neg : ∀ g : ℝ, mult (-g) = mult g := fun g => by
    dsimp [mult]
    rw [show (1 / 2 : ℂ) + ((-g : ℝ) : ℂ) * Complex.I = 1 / 2 - (g : ℂ) * Complex.I by
      push_cast; ring, hMfun_ord_conj]
  have hSZ_mem : ∀ g : ℝ, g ∈ SZ ↔ |g| ≤ T ∧ Mfun (1 / 2 + (g : ℂ) * Complex.I) = 0 := by
    intro g
    constructor
    · intro hg
      rcases Finset.mem_union.mp hg with hgZ | hgN
      · obtain ⟨hg0, hgT, hLz⟩ := (hZ_M g).mp hgZ
        exact ⟨by rwa [abs_of_pos hg0], hLz⟩
      · obtain ⟨g', hg'Z, rfl⟩ := Finset.mem_image.mp hgN
        obtain ⟨hg0, hgT, hLz⟩ := (hZ_M g').mp hg'Z
        refine ⟨by rw [abs_neg, abs_of_pos hg0]; exact hgT, ?_⟩
        have hzc : starRingEnd ℂ (1 / 2 + (g' : ℂ) * Complex.I) =
            1 / 2 + ((-g' : ℝ) : ℂ) * Complex.I := by
          simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        rw [← hzc, hM_conj, hLz, _root_.map_zero]
    · rintro ⟨hgT, hLz⟩
      rcases lt_trichotomy g 0 with hlt | rfl | hgt
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-g, ?_, neg_neg g⟩)
        rw [hZ]
        have hzc : starRingEnd ℂ (1 / 2 + (g : ℂ) * Complex.I) =
            1 / 2 + ((-g : ℝ) : ℂ) * Complex.I := by
          simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        exact ⟨by linarith, by rw [abs_of_neg hlt] at hgT; exact hgT, by rw [← hM_eq_zero, ← hzc, hM_conj, hLz, _root_.map_zero]⟩
      · exfalso
        have hhalf : Mfun (1 / 2 : ℂ) ≠ 0 := by
          simpa using Mfun_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at hLz
        exact hhalf hLz
      · refine Finset.mem_union_left _ ((hZ_M g).mpr ⟨hgt, by rwa [abs_of_pos hgt] at hgT, hLz⟩)
  have hZ_disj : Disjoint Z (Z.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro g hgZ hgN
    obtain ⟨hg0, _, _⟩ := (hZ_M g).mp hgZ
    obtain ⟨g', hg'Z, rfl⟩ := Finset.mem_image.mp hgN
    obtain ⟨hg'0, _, _⟩ := (hZ_M g').mp hg'Z
    linarith
  -- Factored polynomial QZ(s) = ∏_{g ∈ SZ} (s - (1/2 + g*I))^{mult g}
  let QZ : ℂ → ℂ := fun s => ∏ g ∈ SZ, (s - (1 / 2 + (g : ℂ) * Complex.I)) ^ mult g
  have hQZ_diff : Differentiable ℂ QZ := fun s =>
    DifferentiableAt.fun_finsetProd fun g _ =>
      ((differentiableAt_id.sub (differentiableAt_const _)).pow _)
  have hQZ_ord : ∀ t ∈ Set.Icc (-T) T,
      analyticOrderAt QZ (1 / 2 + (t : ℂ) * Complex.I) =
      analyticOrderAt Mfun (1 / 2 + (t : ℂ) * Complex.I) := by
    intro t ht
    set z : ℂ := 1 / 2 + (t : ℂ) * Complex.I
    have han_fac : ∀ g ∈ SZ,
        AnalyticAt ℂ (fun w : ℂ => (w - (1 / 2 + (g : ℂ) * Complex.I)) ^ mult g) z :=
      fun g _ => (analyticAt_id.sub analyticAt_const).pow _
    rw [analyticOrderAt_finset_prod_aux SZ _ z han_fac]
    have hfac_ord : ∀ g ∈ SZ,
        analyticOrderAt (fun w : ℂ => (w - (1 / 2 + (g : ℂ) * Complex.I)) ^ mult g) z =
        if g = t then (mult t : ℕ∞) else 0 := by
      intro g _
      have hlin : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I)) z := by fun_prop
      change analyticOrderAt ((fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I)) ^ mult g) z = _
      rw [analyticOrderAt_pow hlin]
      by_cases hgt : g = t
      · subst hgt
        rw [if_pos rfl]
        have h1 : analyticOrderAt (fun w : ℂ => w - z) z = ((1 : ℕ) : ℕ∞) := by
          have hlin' : AnalyticAt ℂ (fun w : ℂ => w - z) z := by fun_prop
          rw [hlin'.analyticOrderAt_eq_natCast]
          exact ⟨fun _ => 1, analyticAt_const, one_ne_zero,
            Filter.Eventually.of_forall fun w => by simp [smul_eq_mul]⟩
        rw [h1, Nat.cast_one, nsmul_eq_mul, mul_one]
      · rw [if_neg hgt]
        have hne : z - (1 / 2 + (g : ℂ) * Complex.I) ≠ 0 := by
          intro h0
          have := congrArg Complex.im h0
          simp [z] at this; exact hgt (by linarith)
        rw [hlin.analyticOrderAt_eq_zero.mpr hne, smul_zero]
    rw [Finset.sum_congr rfl hfac_ord]
    by_cases htSZ : t ∈ SZ
    · rw [Finset.sum_ite_eq' SZ t (fun _ => (mult t : ℕ∞)), if_pos htSZ]
      dsimp [mult]
      exact ENat.natCast_toNat (hMfun_ord_ne_top z)
    · rw [Finset.sum_ite_eq' SZ t (fun _ => (mult t : ℕ∞)), if_neg htSZ]
      have hLne : Mfun z ≠ 0 := by
        intro h0
        exact htSZ ((hSZ_mem t).mpr ⟨abs_le.mpr ht, h0⟩)
      exact ((hM_diff.analyticAt z).analyticOrderAt_eq_zero.mpr hLne).symm
  -- Local quotient Hreg near every point of K = {1/2 + t*I | t ∈ [-T, T]}
  let Kseg : Set ℂ := (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) '' Set.Icc (-T) T
  have hHreg_loc : ∀ z0 ∈ Kseg, ∃ U : Set ℂ, IsOpen U ∧ z0 ∈ U ∧
      ∃ q : ℂ → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, q z ≠ 0 ∧ Mfun z = QZ z * q z := by
    rintro z0 ⟨t, ht, rfl⟩
    set z0 : ℂ := 1 / 2 + (t : ℂ) * Complex.I
    have hord_eq := hQZ_ord t ht
    have hfinL := hMfun_ord_ne_top z0
    have hfinQ : analyticOrderAt QZ z0 ≠ ⊤ := hord_eq ▸ hfinL
    obtain ⟨f, hf_an, hfz, hfeq⟩ := (hM_diff.analyticAt z0).analyticOrderAt_ne_top.mp hfinL
    obtain ⟨g, hg_an, hgz, hgeq⟩ := (hQZ_diff.analyticAt z0).analyticOrderAt_ne_top.mp hfinQ
    have hneq_ord : analyticOrderNatAt QZ z0 = analyticOrderNatAt Mfun z0 := by
      have h1 := Nat.cast_analyticOrderNatAt hfinQ
      have h2 := Nat.cast_analyticOrderNatAt hfinL
      rw [hord_eq] at h1
      exact Nat.cast_injective (h1.trans h2.symm)
    let q : ℂ → ℂ := fun z => f z / g z
    have hq_an : AnalyticAt ℂ q z0 := hf_an.div hg_an hgz
    have hq_ev : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ q z ∧ q z ≠ 0 ∧ Mfun z = QZ z * q z := by
      filter_upwards [hq_an.eventually_analyticAt, hq_an.continuousAt.eventually_ne (div_ne_zero hfz hgz),
        hg_an.continuousAt.eventually_ne hgz, hfeq, hgeq] with z hqa hqnz hgnz hfz' hgz'
      refine ⟨hqa.differentiableAt, hqnz, ?_⟩
      rw [hfz', hgz', hneq_ord, smul_eq_mul, smul_eq_mul]
      dsimp [q]; field_simp [hgnz]
    obtain ⟨U, hUsub, hUopen, hz0U⟩ := eventually_nhds_iff.mp hq_ev
    exact ⟨U, hUopen, hz0U, q, fun z hz => (hUsub z hz).1.differentiableWithinAt,
      fun z hz => ⟨(hUsub z hz).2.1, (hUsub z hz).2.2⟩⟩
  -- Build global open neighborhood of Kseg and Hreg on it
  have hHreg_global : ∃ U : Set ℂ, IsOpen U ∧ Kseg ⊆ U ∧
      ∃ Hreg : ℂ → ℂ, DifferentiableOn ℂ Hreg U ∧ ∀ z ∈ U, Hreg z ≠ 0 ∧ Mfun z = QZ z * Hreg z := by
    have hU_each : ∀ z0 : Kseg, ∃ U : Set ℂ, IsOpen U ∧ (z0 : ℂ) ∈ U ∧
        ∃ q : ℂ → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, q z ≠ 0 ∧ Mfun z = QZ z * q z :=
      fun z0 => hHreg_loc z0.1 z0.2
    let Uc : Kseg → Set ℂ := fun z0 => (hU_each z0).choose
    let qc : Kseg → ℂ → ℂ := fun z0 => (hU_each z0).choose_spec.2.2.choose
    let U : Set ℂ := ⋃ z0 : Kseg, Uc z0
    have hUopen : IsOpen U := isOpen_iUnion fun z0 => (hU_each z0).choose_spec.1
    have hKsub : Kseg ⊆ U := fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, (hU_each ⟨z, hz⟩).choose_spec.2.1⟩
    have hQ_nz_ev : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, QZ w ≠ 0 := by
      intro z
      have hanQ : AnalyticOnNhd ℂ QZ Set.univ := hQZ_diff.differentiableOn.analyticOnNhd isOpen_univ
      by_contra hnot
      have hfreq : ∃ᶠ w in 𝓝[≠] z, QZ w = 0 := by simpa [Filter.not_eventually] using hnot
      have h0 := hanQ.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ z) hfreq (Set.mem_univ (2 : ℂ))
      have hQZ2 : QZ (2 : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => pow_ne_zero _ (by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this)
      exact hQZ2 h0
    have hagree : ∀ (a b : Kseg) (z : ℂ), z ∈ Uc a → z ∈ Uc b → qc a z = qc b z := by
      intro a b z hza hzb
      have hUa := (hU_each a).choose_spec.1
      have hUb := (hU_each b).choose_spec.1
      have hqa := (hU_each a).choose_spec.2.2.choose_spec
      have hqb := (hU_each b).choose_spec.2.2.choose_spec
      have hev : ∀ᶠ w in 𝓝[≠] z, qc a w = qc b w := by
        filter_upwards [nhdsWithin_le_nhds ((hUa.inter hUb).mem_nhds ⟨hza, hzb⟩), hQ_nz_ev z] with w hw hQw
        exact mul_left_cancel₀ hQw ((hqa.2 w hw.1).2.symm.trans (hqb.2 w hw.2).2)
      have hca : ContinuousAt (qc a) z := (hqa.1.differentiableAt (hUa.mem_nhds hza)).continuousAt
      have hcb : ContinuousAt (qc b) z := (hqb.1.differentiableAt (hUb.mem_nhds hzb)).continuousAt
      exact tendsto_nhds_unique (hca.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcb.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h => h.symm))
    let Hreg : ℂ → ℂ := fun z => if hz : z ∈ U then qc (Set.mem_iUnion.mp hz).choose z else 1
    have hHreg_eq : ∀ (a : Kseg) (z : ℂ), z ∈ Uc a → Hreg z = qc a z := by
      intro a z hza
      have hzU : z ∈ U := Set.mem_iUnion.mpr ⟨a, hza⟩
      simp only [Hreg, dif_pos hzU]
      exact hagree _ a z (Set.mem_iUnion.mp hzU).choose_spec hza
    refine ⟨U, hUopen, hKsub, Hreg, ?_, ?_⟩
    · intro z hz
      obtain ⟨a, hza⟩ := Set.mem_iUnion.mp hz
      have hUa := (hU_each a).choose_spec.1
      have hqa := (hU_each a).choose_spec.2.2.choose_spec.1
      exact ((hqa.differentiableAt (hUa.mem_nhds hza)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUa.mem_nhds hza) (hHreg_eq a))).differentiableWithinAt
    · intro z hz
      obtain ⟨a, hza⟩ := Set.mem_iUnion.mp hz
      rw [hHreg_eq a z hza]
      exact (hU_each a).choose_spec.2.2.choose_spec.2 z hza
  obtain ⟨Ureg, hUreg_open, hKseg_sub, Hreg, hHreg_diff, hHreg_spec⟩ := hHreg_global
  have hKseg_comp : IsCompact Kseg := isCompact_Icc.image (by fun_prop)
  obtain ⟨r_th, hr_th_pos, hthick_sub⟩ :=
    hKseg_comp.exists_thickening_subset_open hUreg_open hKseg_sub
  let δ : ℝ := min (1 / 4) (r_th / 2)
  have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  let Rect : Set ℂ := {s : ℂ | 1 / 2 - δ < s.re ∧ s.re < 1 / 2 + δ ∧ -(T + δ) < s.im ∧ s.im < T + δ}
  have hRect_sub : Rect ⊆ Ureg := by
    intro s hs
    refine hthick_sub ?_
    rw [Metric.mem_thickening_iff]
    let t0 : ℝ := max (-T) (min T s.im)
    have ht0 : t0 ∈ Set.Icc (-T) T := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    refine ⟨1 / 2 + (t0 : ℂ) * Complex.I, ⟨t0, ht0, rfl⟩, ?_⟩
    have him : |s.im - t0| < δ := by
      dsimp [t0]
      rcases le_or_gt s.im (-T) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith)]; linarith [hs.2.2.1]
      · rcases le_or_gt s.im T with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1.le, sub_self, abs_zero]; exact hδpos
        · rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_pos (by linarith)]; linarith [hs.2.2.2]
    have hre : |s.re - 1 / 2| < δ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
    have hdist : dist s (1 / 2 + (t0 : ℂ) * Complex.I) ≤ |s.re - 1 / 2| + |s.im - t0| := by
      rw [dist_eq_norm]
      have hdecomp : s - (1 / 2 + (t0 : ℂ) * Complex.I) =
          ((s.re - 1 / 2 : ℝ) : ℂ) + ((s.im - t0 : ℝ) : ℂ) * Complex.I :=
        Complex.ext (by simp) (by simp)
      rw [hdecomp]
      calc
        ‖((s.re - 1 / 2 : ℝ) : ℂ) + ((s.im - t0 : ℝ) : ℂ) * Complex.I‖
            ≤ ‖((s.re - 1 / 2 : ℝ) : ℂ)‖ + ‖((s.im - t0 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |s.re - 1 / 2| + |s.im - t0| := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
    have hδr : 2 * δ ≤ r_th := by have := min_le_right (1 / 4 : ℝ) (r_th / 2); linarith
    linarith
  have hRect_eq : Rect = {s : ℂ | 1 / 2 - δ < s.re} ∩ {s : ℂ | s.re < 1 / 2 + δ} ∩
      ({s : ℂ | -(T + δ) < s.im} ∩ {s : ℂ | s.im < T + δ}) := by ext s; simp [Rect]; tauto
  have hRect_open : IsOpen Rect := by
    rw [hRect_eq]
    exact ((continuous_re.isOpen_preimage _ isOpen_Ioi).inter
      (continuous_re.isOpen_preimage _ isOpen_Iio)).inter
      ((continuous_im.isOpen_preimage _ isOpen_Ioi).inter
        (continuous_im.isOpen_preimage _ isOpen_Iio))
  have hRect_conv : Convex ℝ Rect := by
    rw [hRect_eq]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have hRect_half_mem : (1 / 2 : ℂ) ∈ Rect := by
    refine ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
  have hHreg_half_ne : Hreg (1 / 2 : ℂ) ≠ 0 := (hHreg_spec _ (hRect_sub hRect_half_mem)).1
  obtain ⟨logH, _, hlogH_deriv, _⟩ := exists_holomorphic_log_on_convex hRect_open hRect_conv
    hRect_half_mem (hHreg_diff.mono hRect_sub) (fun z hz => (hHreg_spec z (hRect_sub hz)).1)
    (Complex.log (Hreg (1 / 2 : ℂ))) (Complex.exp_log hHreg_half_ne)
  -- Express logMfun and -Mfun'/(s*Mfun) on Rect ∩ Hhalf
  have hM_RH_open : IsOpen (Rect ∩ Hhalf) := hRect_open.inter hH_open
  have hM_RH_conv : Convex ℝ (Rect ∩ Hhalf) := hRect_conv.inter hH_conv
  have hpt_mem : ((1 / 2 + δ / 2 : ℝ) : ℂ) ∈ Rect ∩ Hhalf := by
    refine ⟨⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩,
      show 1 / 2 < (((1 / 2 + δ / 2 : ℝ) : ℂ)).re by simp; linarith⟩
  have hlogDeriv_split : ∀ s ∈ Rect ∩ Hhalf,
      deriv Mfun s / Mfun s =
        (∑ g ∈ SZ, (mult g : ℂ) / (s - (1 / 2 + (g : ℂ) * Complex.I))) +
        deriv Hreg s / Hreg s := by
    intro s hs
    have hsU := hRect_sub hs.1
    have hsH : 1 / 2 < s.re := hs.2
    have hHne : Hreg s ≠ 0 := (hHreg_spec s hsU).1
    have hfac_ne : ∀ g ∈ SZ, s - (1 / 2 + (g : ℂ) * Complex.I) ≠ 0 := fun g _ h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hQne : QZ s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g hg => pow_ne_zero _ (hfac_ne g hg)
    have hL_eq_ev : Mfun =ᶠ[𝓝 s] fun w => QZ w * Hreg w :=
      Filter.eventually_of_mem (hUreg_open.mem_nhds hsU) fun w hw => (hHreg_spec w hw).2
    have hderiv_L : deriv Mfun s = deriv QZ s * Hreg s + QZ s * deriv Hreg s := by
      rw [hL_eq_ev.deriv_eq,
        deriv_fun_mul (hQZ_diff s) (hHreg_diff.differentiableAt (hUreg_open.mem_nhds hsU))]
    rw [hderiv_L, (hHreg_spec s hsU).2, add_div, mul_div_mul_right _ _ hHne,
      mul_div_mul_left _ _ hQne]
    congr 1
    rw [logDeriv_finset_prod SZ (fun g w => (w - (1 / 2 + (g : ℂ) * Complex.I)) ^ mult g) s
      (fun g _ => (differentiableAt_id.sub (differentiableAt_const _)).pow _)
      (fun g hg => pow_ne_zero _ (hfac_ne g hg))]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hd : HasDerivAt (fun w : ℂ => (w - (1 / 2 + (g : ℂ) * Complex.I)) ^ mult g)
        ((mult g : ℂ) * (s - (1 / 2 + (g : ℂ) * Complex.I)) ^ (mult g - 1)) s := by
      simpa using ((hasDerivAt_id s).sub_const (1 / 2 + (g : ℂ) * Complex.I)).fun_pow (mult g)
    rw [hd.deriv]
    rcases Nat.eq_zero_or_pos (mult g) with hm0 | hmpos
    · simp [hm0]
    · have hne := hfac_ne g hg
      have hpow : (s - (1 / 2 + (g : ℂ) * Complex.I)) ^ mult g =
          (s - (1 / 2 + (g : ℂ) * Complex.I)) ^ (mult g - 1) * (s - (1 / 2 + (g : ℂ) * Complex.I)) := by
        rw [← pow_succ, Nat.sub_add_cancel hmpos]
      rw [hpow, ← div_div, mul_div_cancel_right₀ _ (pow_ne_zero (mult g - 1) hne)]
  -- Constant c0 relating logMfun to ∑ mult g * log(s - ρ_g) + logH on Rect ∩ Hhalf
  let logSum : ℂ → ℂ := fun s => ∑ g ∈ SZ, (mult g : ℂ) * Complex.log (s - (1 / 2 + (g : ℂ) * Complex.I))
  let c0 : ℂ := logMfun ((1 / 2 + δ / 2 : ℝ) : ℂ) - (logSum ((1 / 2 + δ / 2 : ℝ) : ℂ) + logH ((1 / 2 + δ / 2 : ℝ) : ℂ))
  have hlogMfun_split : ∀ s ∈ Rect ∩ Hhalf, logMfun s = logSum s + logH s + c0 := by
    have hdiff0 : ∀ s ∈ Rect ∩ Hhalf,
        HasDerivAt (fun w => logMfun w - (logSum w + logH w)) 0 s := by
      intro s hs
      have hlogSum_d : HasDerivAt logSum
          (∑ g ∈ SZ, (mult g : ℂ) / (s - (1 / 2 + (g : ℂ) * Complex.I))) s := by
        have hsum := HasDerivAt.fun_sum (u := SZ)
          (A := fun g w => (mult g : ℂ) * Complex.log (w - (1 / 2 + (g : ℂ) * Complex.I)))
          (A' := fun g => (mult g : ℂ) / (s - (1 / 2 + (g : ℂ) * Complex.I))) (x := s) fun g _ => by
            have hre_pos : 0 < (s - (1 / 2 + (g : ℂ) * Complex.I)).re := by
              have : 1 / 2 < s.re := hs.2; simp; linarith
            have hd := ((hasDerivAt_id s).sub_const (1 / 2 + (g : ℂ) * Complex.I)).clog (Or.inl hre_pos)
            simpa [div_eq_mul_inv] using hd.const_mul (mult g : ℂ)
        exact hsum
      have h1 := (hlogMfun_deriv s hs.2).sub (hlogSum_d.add (hlogH_deriv s hs.1))
      rw [hlogDeriv_split s hs, sub_self] at h1
      exact h1
    intro s hs
    have hconst := hM_RH_conv.is_const_of_fderivWithin_eq_zero
      (f := fun w => logMfun w - (logSum w + logH w))
      (fun w hw => (hdiff0 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen hM_RH_open hw, (hdiff0 w hw).hasFDerivAt.fderiv]; simp)
      hs hpt_mem
    dsimp [c0]; linear_combination hconst
  -- Smooth remainder R1 on Rect
  let R1 : ℂ → ℂ := fun s =>
    -(∑ g ∈ SZ, (mult g : ℂ) / ((1 / 2 + (g : ℂ) * Complex.I) * s)) + deriv Hreg s / (s * Hreg s)
  have hR1_cont : ContinuousOn R1 Rect := by
    have hne0 : ∀ s ∈ Rect, s ≠ 0 := fun s hs h0 => by
      have := hs.1; rw [h0, zero_re] at this; linarith
    have hHdiff : DifferentiableOn ℂ Hreg Rect := hHreg_diff.mono hRect_sub
    have h1 : ContinuousOn (fun s => ∑ g ∈ SZ, (mult g : ℂ) / ((1 / 2 + (g : ℂ) * Complex.I) * s)) Rect :=
      continuousOn_finsetSum SZ fun g _ =>
        continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun s hs =>
          mul_ne_zero (fun h => by have := congrArg Complex.re h; simp at this) (hne0 s hs)
    have h2 : ContinuousOn (fun s => deriv Hreg s / (s * Hreg s)) Rect :=
      (hHdiff.deriv hRect_open).continuousOn.div
        (continuousOn_id.mul hHdiff.continuousOn) fun s hs =>
          mul_ne_zero (hne0 s hs) (hHreg_spec s (hRect_sub hs)).1
    exact h1.neg.add h2
  have hpos_logDeriv_split : ∀ s ∈ Rect ∩ Hhalf,
      deriv Mfun s / (s * Mfun s) =
        (∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
          (1 / (s - (1 / 2 + (g : ℂ) * Complex.I)))) + R1 s := by
    intro s hs
    have hsne : s ≠ 0 := fun h0 => by have : 1 / 2 < s.re := hs.2; rw [h0, zero_re] at this; linarith
    have hLne := hM_RH s hs.2
    have hld := hlogDeriv_split s hs
    rw [show deriv Mfun s / (s * Mfun s) = (deriv Mfun s / Mfun s) / s by field_simp [hsne, hLne],
      hld, add_div, Finset.sum_div]
    dsimp [R1]
    have hpf : ∑ g ∈ SZ, (mult g : ℂ) / (s - (1 / 2 + (g : ℂ) * Complex.I)) / s =
        (∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
          (1 / (s - (1 / 2 + (g : ℂ) * Complex.I)))) -
        (∑ g ∈ SZ, (mult g : ℂ) / ((1 / 2 + (g : ℂ) * Complex.I) * s)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      set ρ : ℂ := 1 / 2 + (g : ℂ) * Complex.I
      have hρ : ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [ρ] at this
      have hsub : s - ρ ≠ 0 := fun h => by
        have h1 : s.re - 1 / 2 = 0 := by simpa [ρ] using congrArg Complex.re h
        have h2 : 1 / 2 < s.re := hs.2
        linarith
      field_simp [hρ, hsub, hsne]; ring
    rw [hpf]
    have hHne : Hreg s ≠ 0 := (hHreg_spec s (hRect_sub hs.1)).1
    have hdivH : deriv Hreg s / Hreg s / s = deriv Hreg s / (s * Hreg s) := by
      field_simp [hsne, hHne]
    rw [hdivH]; ring
  -- Step 6d: Fejer convolution at fixed x > u1 + 1 and ε ∈ (0, δ/2], then ε ↓ 0!
  let fBdry : ℝ → ℂ := fun t =>
    R1 (1 / 2 + (t : ℂ) * Complex.I) -
      ((∑ g ∈ SZ, (mult g : ℂ) * Complex.log (((t - g : ℝ) : ℂ) * Complex.I)) +
        logH (1 / 2 + (t : ℂ) * Complex.I) + c0) / (1 / 2 + (t : ℂ) * Complex.I) ^ 2
  let C_fin : ℝ := (2 / (Real.pi * T)) * (u1 * u1 * (jExpConst * Real.exp u1))
  have hmain_x : ∀ x : ℝ, u1 + 1 < x →
      0 ≤ (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
              Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
              ∫ v in Set.Iio x, Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ))).re +
          (((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t in (-T)..T, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
              (((1 - |t| / T : ℝ) : ℂ) * fBdry t)).re +
          C_fin / (x - u1) ^ 2 +
          (B0 + 1) * (2 * fejerConst / Real.pi) := by
    intro x hx
    -- Evaluate the Fejer integral along the sequence ε n = δ / (2 * (n + 1)) → 0
    let eps : ℕ → ℝ := fun n => δ / (2 * ((n : ℝ) + 1))
    have heps_pos : ∀ n : ℕ, 0 < eps n := fun n => by dsimp [eps]; positivity
    have heps_le : ∀ n : ℕ, eps n ≤ δ / 2 := fun n => by
      dsimp [eps]
      refine div_le_div_of_nonneg_left hδpos.le (by positivity) ?_
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have heps_tend : Tendsto eps atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 := tendsto_const_nhds (x := δ / 2) |>.div_atTop h1
      refine h2.congr fun n => ?_
      dsimp [eps]; rw [div_div]
    have hrect_mem : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (-T) T →
        (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) ∈ Rect ∩ Hhalf := fun n t ht => by
      have he1 := heps_pos n
      have he2 := heps_le n
      refine ⟨⟨by simp; linarith, by simp; linarith, by simp; linarith [ht.1], by simp; linarith [ht.2]⟩,
        show 1 / 2 < (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I).re by simp; linarith⟩
    -- For each n, 0 ≤ Re((1/(2π)) ∫_{-T}^T (1 - |t|/T) e^{itx} Phi(1/2 + eps n + it) dt)
    have hnonneg_n : ∀ n : ℕ,
        0 ≤ (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
                ∫ u in Set.Ioi (0 : ℝ),
                  Complex.exp (-((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * Complex.I) *
                    (fejerK T (x - u) : ℂ))).re +
            (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
                (R1 (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) -
                  logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) /
                    (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) ^ 2)).re +
            C_fin / (x - u1) ^ 2 +
            (B0 + 1) * (2 * fejerConst / Real.pi) := by
      intro n
      set e : ℝ := eps n
      have hepos : 0 < e := heps_pos n
      -- Helper Fubini lemma: for f integrable on Set.Ioi a,
      -- (1/(2π)) ∫_{-T}^T (1 - |t|/T) e^{itx} (∫_{Ioi a} f u e^{-itu} du) dt = ∫_{Ioi a} f u K_T(x - u) du
      have hfubini : ∀ (S : Set ℝ) (hSm : MeasurableSet S) (f : ℝ → ℂ),
          IntegrableOn f S →
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
              (∫ u in S, f u * Complex.exp (-((t : ℂ) * (u : ℂ) * Complex.I))) =
          ∫ u in S, f u * (fejerK T (x - u) : ℂ) := by
        intro S hSm f hf
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hmul_in : ∀ t : ℝ,
            ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
              (∫ u in S, f u * Complex.exp (-((t : ℂ) * (u : ℂ) * Complex.I))) =
            ∫ u in S, f u * (((1 - |t| / T : ℝ) : ℂ) *
              Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I)) := fun t => by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun hSm fun u _ => ?_
          have : ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
              (f u * Complex.exp (-((t : ℂ) * (u : ℂ) * Complex.I))) =
              f u * (((1 - |t| / T : ℝ) : ℂ) *
                (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
                  Complex.exp (-((t : ℂ) * (u : ℂ) * Complex.I)))) := by ring
          rw [this, ← Complex.exp_add]; congr 3; push_cast; ring
        simp_rw [hmul_in]
        have hprod_int : Integrable (Function.uncurry fun (t u : ℝ) =>
            f u * (((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I)))
            ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict S)) := by
          have hmeas_prod : AEStronglyMeasurable
              (Function.uncurry fun (t u : ℝ) =>
                f u * (((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I)))
              ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict S)) := by
            have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2)
                ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict S)) :=
              hf.aestronglyMeasurable.comp_snd
            have h2 : Continuous (fun p : ℝ × ℝ =>
                ((1 - |p.1| / T : ℝ) : ℂ) * Complex.exp ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I)) := by
              fun_prop
            exact h1.mul h2.aestronglyMeasurable
          have hdom_prod : Integrable (Function.uncurry fun (_t u : ℝ) => ‖f u‖)
              ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict S)) := by
            have hfin_Ioc : volume (Set.Ioc (-T) T) < ⊤ := measure_Ioc_lt_top
            have hc1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (-T) T) volume :=
              integrableOn_const (hs := hfin_Ioc.ne)
            exact (hc1.mul_prod hf.norm).congr (Filter.Eventually.of_forall fun p => by simp [Function.uncurry])
          refine hdom_prod.mono' hmeas_prod ?_
          have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (-T) T)), t ∈ Set.Ioc (-T) T :=
            ae_restrict_mem measurableSet_Ioc
          have hfst : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict S)),
              p.1 ∈ Set.Ioc (-T) T :=
            Measure.quasiMeasurePreserving_fst.ae hae
          filter_upwards [hfst] with p hp
          dsimp [Function.uncurry]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show (p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I = ((p.1 * (x - p.2) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have hwt : |1 - |p.1| / T| ≤ 1 := by
            have habs : |p.1| ≤ T := abs_le.mpr ⟨hp.1.le, hp.2⟩
            have hdiv : |p.1| / T ≤ 1 := (div_le_one hTpos).mpr habs
            rw [abs_of_nonneg (by linarith)]
            linarith [div_nonneg (abs_nonneg p.1) hTpos.le]
          exact mul_le_of_le_one_right (norm_nonneg _) hwt
        rw [integral_integral_swap hprod_int, ← integral_const_mul]
        refine setIntegral_congr_fun hSm fun u _ => ?_
        rw [integral_const_mul, ← mul_assoc, mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc]
        congr 1
        rw [← intervalIntegral.integral_of_le (by linarith)]
        exact fourier_tent_eq_fejerK hTpos (x - u)
      -- 1. LHS via Gfun is non-negative real!
      have hG_int_e : IntegrableOn (fun u : ℝ => (Gfun u : ℂ) * Complex.exp (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))))
          (Set.Ioi u1) := by
        refine (hG_int_half (1 / 2 + e) (by linarith)).mono'
          (((Complex.continuous_ofReal.measurable.comp hG_meas).mul (by fun_prop)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG_nonneg u hu),
          ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
      have hLHS_fub := hfubini (Set.Ioi u1) measurableSet_Ioi
        (fun u => (Gfun u : ℂ) * Complex.exp (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ)))) hG_int_e
      have hLHS_eq_Phi : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
            Phi (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) =
          ∫ u in Set.Ioi u1, (Gfun u : ℂ) * Complex.exp (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))) *
            (fejerK T (x - u) : ℂ) := by
        rw [← hLHS_fub]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hPhi_eq_G _ (show 1 / 2 < (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I).re by simp; linarith)]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have hLHS_re_nonneg : 0 ≤ (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
            Phi (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I)).re := by
        rw [hLHS_eq_Phi]
        have hint_real : IntegrableOn (fun u : ℝ => Gfun u * Real.exp (-(1 / 2 + e) * u) * fejerK T (x - u))
            (Set.Ioi u1) := by
          refine ((hG_int_half (1 / 2 + e) (by linarith)).mul_const (T / (2 * Real.pi))).mono'
            (((hG_meas.mul (by fun_prop)).mul
              ((measurable_fejerK T).comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hG0 := hG_nonneg u hu
          have hK0 := fejerK_nonneg hTpos (x - u)
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (fejerK_le_const hTpos (x - u)) (by positivity)
        have hfn : (fun u : ℝ => (Gfun u : ℂ) * Complex.exp (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))) *
            (fejerK T (x - u) : ℂ)) =
            fun u : ℝ => ((Gfun u * Real.exp (-(1 / 2 + e) * u) * fejerK T (x - u) : ℝ) : ℂ) := by
          ext u
          rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
          congr 3; push_cast; ring
        rw [hfn, integral_ofReal_eq hint_real, Complex.ofReal_re]
        exact setIntegral_nonneg measurableSet_Ioi fun u hu =>
          mul_nonneg (mul_nonneg (hG_nonneg u hu) (Real.exp_pos _).le) (fejerK_nonneg hTpos _)
      -- 2. Decompose Phi(1/2 + e + t*I) on [-T, T] into 4 pieces and integrate each
      let wt : ℝ → ℂ := fun t => ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
      have hwt_cont : Continuous wt := by dsimp [wt]; fun_prop
      have hpiece_eq : ∀ t ∈ Set.uIcc (-T) T,
          wt t * Phi (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) =
          (∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
              (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I)))) +
          wt t * (R1 (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) -
              logMfun (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) /
                (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) ^ 2) +
          wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) *
              Complex.exp (-((1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)))) +
          ((B0 + 1 : ℝ) : ℂ) * (wt t * (Complex.exp (-(((e : ℂ) + (t : ℂ) * Complex.I) * (u1 : ℂ))) /
              ((e : ℂ) + (t : ℂ) * Complex.I))) := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have hmem := hrect_mem n t ht
        dsimp [Phi]
        rw [hpos_logDeriv_split _ hmem]
        have hsub1 : (1 / 2 : ℂ) + (e : ℂ) + (t : ℂ) * Complex.I - 1 / 2 =
            (e : ℂ) + (t : ℂ) * Complex.I := by ring
        rw [hsub1]
        have hsum_mul : wt t * ∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
              (1 / (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I - (1 / 2 + (g : ℂ) * Complex.I))) =
            ∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
              (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          have hsubg : 1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I - (1 / 2 + (g : ℂ) * Complex.I) =
              (e : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hsubg]; ring
        linear_combination hsum_mul
      -- Integrability of each piece on [-T, T] (all are continuous on [-T, T] since e > 0!)
      have hi_pole : ∀ g ∈ SZ, IntervalIntegrable
          (fun t : ℝ => wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I))) volume (-T) T := by
        intro g _
        refine Continuous.intervalIntegrable ?_ (-T) T
        refine hwt_cont.mul (continuous_const.div (by fun_prop) fun t => ?_)
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hi_poles : IntervalIntegrable
          (fun t : ℝ => ∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
            (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I)))) volume (-T) T := by
        have hsum_eq : (fun t : ℝ => ∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
            (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I)))) =
            ∑ g ∈ SZ, fun t : ℝ => ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
              (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I))) := by
          ext t; simp
        rw [hsum_eq]
        exact IntervalIntegrable.sum SZ fun g hg => (hi_pole g hg).const_mul _
      have hi_smooth : IntervalIntegrable
          (fun t : ℝ => wt t * (R1 (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) -
            logMfun (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) /
              (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) ^ 2)) volume (-T) T := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
        have hmap : ContinuousOn (fun t : ℝ => (1 / 2 : ℂ) + (e : ℂ) + (t : ℂ) * Complex.I) (Set.Icc (-T) T) := by
          fun_prop
        have hR1c : ContinuousOn (fun t : ℝ => R1 (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I)) (Set.Icc (-T) T) :=
          hR1_cont.comp hmap fun t ht => (hrect_mem n t ht).1
        have hlogc : ContinuousOn (fun t : ℝ => logMfun (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I)) (Set.Icc (-T) T) :=
          hlogMfun_diff.continuousOn.comp hmap fun t ht => (hrect_mem n t ht).2
        refine hwt_cont.continuousOn.mul (hR1c.sub (hlogc.div (hmap.pow 2) fun t _ h0 => ?_))
        have := congrArg Complex.re (eq_zero_of_pow_eq_zero h0); simp at this; linarith
      have hi_fin : IntervalIntegrable
          (fun t : ℝ => wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) *
            Complex.exp (-((1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))))) volume (-T) T :=
        Continuous.intervalIntegrable
          (hwt_cont.mul (hint_fin_diff.continuous.comp (by fun_prop))) (-T) T
      have hi_11 : IntervalIntegrable
          (fun t : ℝ => ((B0 + 1 : ℝ) : ℂ) * (wt t * (Complex.exp (-(((e : ℂ) + (t : ℂ) * Complex.I) * (u1 : ℂ))) /
            ((e : ℂ) + (t : ℂ) * Complex.I)))) volume (-T) T := by
        refine (Continuous.intervalIntegrable ?_ (-T) T).const_mul _
        refine hwt_cont.mul ((by fun_prop : Continuous fun t : ℝ =>
          Complex.exp (-(((e : ℂ) + (t : ℂ) * Complex.I) * (u1 : ℂ)))).div (by fun_prop) fun t h0 => ?_)
        have := congrArg Complex.re h0; simp at this; linarith
      -- Evaluate each piece by Fubini!
      have hpole_eval : ∀ g ∈ SZ,
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t in (-T)..T, wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I)) =
          ∫ u in Set.Ioi (0 : ℝ),
            Complex.exp (-((e : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * Complex.I) * (fejerK T (x - u) : ℂ) := by
        intro g _
        have hint_g : IntegrableOn
            (fun u : ℝ => Complex.exp (-((e : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * Complex.I))
            (Set.Ioi (0 : ℝ)) := by
          refine (integrableOn_exp_mul_Ioi (a := -e) (by linarith) 0).mono' (by fun_prop) ?_
          filter_upwards with u
          rw [Complex.norm_exp]; simp [neg_mul]
        rw [← hfubini (Set.Ioi 0) measurableSet_Ioi _ hint_g]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        congr 1
        have heq_exp : (fun u : ℝ => Complex.exp (-((e : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * Complex.I) *
            Complex.exp (-((t : ℂ) * (u : ℂ) * Complex.I))) =
            fun u : ℝ => Complex.exp ((-((e : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I)) * (u : ℂ)) := by
          ext u; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [heq_exp, integral_exp_mul_complex_Ioi (by simp; linarith) 0]
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        have hne : (e : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        field_simp [hne]
      have hfin_eval : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) *
            Complex.exp (-((1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))))‖ ≤
          C_fin / (x - u1) ^ 2 := by
        have hint_fin_e : IntegrableOn
            (fun u : ℝ => ((u * jExp u : ℝ) : ℂ) * Complex.exp (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))))
            (Set.Ioc 0 u1) := by
          refine (integrableOn_const (C := u1 * (jExpConst * Real.exp u1)) (hs := measure_Ioc_lt_top.ne)).mono'
            (((Complex.continuous_ofReal.measurable.comp (measurable_id.mul measurable_jExp)).mul (by fun_prop)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hu0 : 0 ≤ u := hu.1.le
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu0,
            Complex.norm_exp, neg_re, mul_re]
          simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          have hexp1 : Real.exp (-((1 / 2 + e) * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hmul1 : u * |jExp u| ≤ u1 * (jExpConst * Real.exp u1) :=
            mul_le_mul hu.2 ((abs_jExp_le u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) jExpConst_pos.le)) (abs_nonneg _) hu1_pos.le
          exact (mul_le_of_le_one_right (by positivity) hexp1).trans hmul1
        have hfub_fin := hfubini (Set.Ioc 0 u1) measurableSet_Ioc _ hint_fin_e
        have heq_f : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t in (-T)..T, wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) *
              Complex.exp (-((1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)))) =
            ∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) *
              Complex.exp (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))) * (fejerK T (x - u) : ℂ) := by
          rw [← hfub_fin]
          congr 1
          refine intervalIntegral.integral_congr fun t _ => ?_
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
          rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [heq_f]
        calc
          ‖∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) *
              Complex.exp (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))) * (fejerK T (x - u) : ℂ)‖
              ≤ ∫ u in Set.Ioc (0 : ℝ) u1, ‖((u * jExp u : ℝ) : ℂ) *
                  Complex.exp (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))) * (fejerK T (x - u) : ℂ)‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ _u in Set.Ioc (0 : ℝ) u1, (u1 * (jExpConst * Real.exp u1)) * (2 / (Real.pi * T * (x - u1) ^ 2)) := by
                refine setIntegral_mono_on
                  ((hint_fin_e.norm.mul_const (T / (2 * Real.pi))).mono'
                    ((hint_fin_e.aestronglyMeasurable.mul
                      ((Complex.continuous_ofReal.measurable.comp
                        ((measurable_fejerK T).comp (measurable_const.sub measurable_id))).aestronglyMeasurable)).norm)
                    (by
                      filter_upwards with u
                      rw [norm_norm, norm_mul, Complex.norm_real,
                        Real.norm_of_nonneg (fejerK_nonneg hTpos _)]
                      exact mul_le_mul_of_nonneg_left (fejerK_le_const hTpos _) (norm_nonneg _)))
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu => ?_
                have hu0 : 0 ≤ u := hu.1.le
                have hxu : x - u1 ≤ x - u := by linarith [hu.2]
                have hxu_pos : 0 < x - u1 := by linarith
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg hu0, Complex.norm_exp, neg_re, mul_re, Complex.norm_real,
                  Real.norm_of_nonneg (fejerK_nonneg hTpos _)]
                simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
                have hexp1 : Real.exp (-((1 / 2 + e) * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
                have hmul1 : u * |jExp u| * Real.exp (-((1 / 2 + e) * u)) ≤ u1 * (jExpConst * Real.exp u1) := by
                  have h0 := mul_le_mul hu.2 ((abs_jExp_le u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) jExpConst_pos.le))
                    (abs_nonneg _) hu1_pos.le
                  exact (mul_le_of_le_one_right (by positivity) hexp1).trans h0
                have hK_le : fejerK T (x - u) ≤ 2 / (Real.pi * T * (x - u1) ^ 2) :=
                  (fejerK_le_tail hTpos (by linarith)).trans
                    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
                      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxu_pos.le hxu 2) (by positivity)))
                have := jExpConst_pos; exact mul_le_mul hmul1 hK_le (fejerK_nonneg hTpos _) (by positivity)
          _ = C_fin / (x - u1) ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
                  ENNReal.toReal_ofReal hu1_pos.le]
                dsimp [C_fin]; field_simp [Real.pi_pos.ne', hTpos.ne']
      have h11_eval : (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, ((B0 + 1 : ℝ) : ℂ) * (wt t *
            (Complex.exp (-(((e : ℂ) + (t : ℂ) * Complex.I) * (u1 : ℂ))) /
              ((e : ℂ) + (t : ℂ) * Complex.I)))).re ≤
          (B0 + 1) * (2 * fejerConst / Real.pi) := by
        have hint_e : IntegrableOn (fun u : ℝ => Complex.exp (-((e : ℂ) * (u : ℂ)))) (Set.Ioi u1) := by
          refine (integrableOn_exp_mul_Ioi (a := -e) (by linarith) u1).mono' (by fun_prop) ?_
          filter_upwards with u; rw [Complex.norm_exp]; simp [neg_mul]
        have hfub_11 := hfubini (Set.Ioi u1) measurableSet_Ioi _ hint_e
        have heq_11 : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t in (-T)..T, ((B0 + 1 : ℝ) : ℂ) * (wt t *
              (Complex.exp (-(((e : ℂ) + (t : ℂ) * Complex.I) * (u1 : ℂ))) /
                ((e : ℂ) + (t : ℂ) * Complex.I))) =
            ((B0 + 1 : ℝ) : ℂ) * ∫ u in Set.Ioi u1, Complex.exp (-((e : ℂ) * (u : ℂ))) * (fejerK T (x - u) : ℂ) := by
          rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)),
            mul_assoc, ← hfub_11]
          congr 2
          refine intervalIntegral.integral_congr fun t _ => ?_
          congr 1
          have heq_exp : (fun u : ℝ => Complex.exp (-((e : ℂ) * (u : ℂ))) *
              Complex.exp (-((t : ℂ) * (u : ℂ) * Complex.I))) =
              fun u : ℝ => Complex.exp ((-((e : ℂ) + (t : ℂ) * Complex.I)) * (u : ℂ)) := by
            ext u; rw [← Complex.exp_add]; congr 1; ring
          rw [heq_exp, integral_exp_mul_complex_Ioi (by simp; linarith) u1]
          have hne : (e : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h => by
            have := congrArg Complex.re h; simp at this; linarith
          field_simp [hne]
        rw [heq_11]
        have hint_re11 : IntegrableOn (fun u : ℝ => Real.exp (-e * u) * fejerK T (x - u)) (Set.Ioi u1) := by
          refine ((integrable_fejerK hTpos).comp_sub_left x).integrableOn.mono'
            ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
              ((measurable_fejerK T).comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (fejerK_nonneg hTpos _))]
          exact mul_le_of_le_one_left (fejerK_nonneg hTpos _) (Real.exp_le_one_iff.mpr (by nlinarith))
        have hfn : (fun u : ℝ => Complex.exp (-((e : ℂ) * (u : ℂ))) * (fejerK T (x - u) : ℂ)) =
            fun u : ℝ => ((Real.exp (-e * u) * fejerK T (x - u) : ℝ) : ℂ) := by
          ext u; rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
        rw [hfn, integral_ofReal_eq hint_re11]
        have hre_val : (((B0 + 1 : ℝ) : ℂ) * ((∫ u in Set.Ioi u1, Real.exp (-e * u) * fejerK T (x - u) : ℝ) : ℂ)).re =
            (B0 + 1) * ∫ u in Set.Ioi u1, Real.exp (-e * u) * fejerK T (x - u) := by
          simp
        rw [hre_val]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc
          ∫ u in Set.Ioi u1, Real.exp (-e * u) * fejerK T (x - u)
              ≤ ∫ u in Set.Ioi u1, fejerK T (x - u) := by
                refine setIntegral_mono_on hint_re11
                  ((integrable_fejerK hTpos).comp_sub_left x).integrableOn measurableSet_Ioi fun u hu => ?_
                have hu0 : 0 ≤ u := le_trans hu1_pos.le (Set.mem_Ioi.mp hu).le
                exact mul_le_of_le_one_left (fejerK_nonneg hTpos _) (Real.exp_le_one_iff.mpr (by nlinarith))
          _ ≤ ∫ u : ℝ, fejerK T (x - u) :=
                setIntegral_le_integral ((integrable_fejerK hTpos).comp_sub_left x)
                  (Filter.Eventually.of_forall fun u => fejerK_nonneg hTpos _)
          _ = ∫ v : ℝ, fejerK T v := integral_sub_left_eq_self (fejerK T) volume x
          _ = 2 * fejerConst / Real.pi := integral_fejerK hTpos
      -- Combine all 4 pieces!
      have hdecomp : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t in (-T)..T, wt t * Phi (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I)) =
          (∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
              (∫ u in Set.Ioi (0 : ℝ),
                Complex.exp (-((e : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * Complex.I) * (fejerK T (x - u) : ℂ))) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t in (-T)..T, wt t * (R1 (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) -
              logMfun (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) /
                (1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) ^ 2)) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t in (-T)..T, wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) *
              Complex.exp (-((1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))))) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t in (-T)..T, ((B0 + 1 : ℝ) : ℂ) * (wt t *
              (Complex.exp (-(((e : ℂ) + (t : ℂ) * Complex.I) * (u1 : ℂ))) /
                ((e : ℂ) + (t : ℂ) * Complex.I)))) := by
        rw [intervalIntegral.integral_congr hpiece_eq,
          intervalIntegral.integral_add ((hi_poles.add hi_smooth).add hi_fin) hi_11,
          intervalIntegral.integral_add (hi_poles.add hi_smooth) hi_fin,
          intervalIntegral.integral_add hi_poles hi_smooth,
          intervalIntegral.integral_finsetSum fun g hg => (hi_pole g hg).const_mul _]
        have hpoles_simp : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∑ g ∈ SZ, ∫ t in (-T)..T, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
              (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I)))) =
            ∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
              ∫ u in Set.Ioi (0 : ℝ),
                Complex.exp (-((e : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * Complex.I) *
                  (fejerK T (x - u) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg => ?_
          rw [intervalIntegral.integral_const_mul, ← mul_assoc,
            mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc, hpole_eval g hg]
        rw [mul_add, mul_add, mul_add, hpoles_simp]
      rw [hdecomp] at hLHS_re_nonneg
      simp only [Complex.add_re] at hLHS_re_nonneg
      have hfin_re : (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) *
            Complex.exp (-((1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))))).re ≤
          C_fin / (x - u1) ^ 2 := by
        have h1 := (abs_le.mp (Complex.abs_re_le_norm (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) *
            Complex.exp (-((1 / 2 + (e : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))))))).2
        linarith [hfin_eval]
      dsimp only [wt] at hLHS_re_nonneg hfin_re h11_eval
      linarith
    -- Now take n → ∞ (eps n → 0) by Dominated Convergence on both the pole integrals and the smooth+log integral!
    have htend_poles : Tendsto (fun n : ℕ =>
        (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
          ∫ u in Set.Ioi (0 : ℝ),
            Complex.exp (-((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * Complex.I) *
              (fejerK T (x - u) : ℂ))).re) atTop
        (𝓝 (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
          Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
          ∫ v in Set.Iio x, Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ))).re) := by
      simp_rw [Complex.re_sum]
      refine tendsto_finsetSum SZ fun g _ => ?_
      have ht_int : Tendsto (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ),
            Complex.exp (-((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * Complex.I) *
              (fejerK T (x - u) : ℂ)) atTop
          (𝓝 (∫ u in Set.Ioi (0 : ℝ),
            Complex.exp ((g : ℂ) * (u : ℂ) * Complex.I) * (fejerK T (x - u) : ℂ))) := by
        refine tendsto_integral_of_dominated_convergence (fun u => fejerK T (x - u))
          (fun n => (by fun_prop : Continuous fun u : ℝ =>
            Complex.exp (-((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * Complex.I)).aestronglyMeasurable.mul
            ((Complex.continuous_ofReal.measurable.comp
              ((measurable_fejerK T).comp (measurable_const.sub measurable_id))).aestronglyMeasurable))
          ((integrable_fejerK hTpos).comp_sub_left x).integrableOn
          (fun n => by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
            rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (fejerK_nonneg hTpos _)]
            have hre : (-((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * Complex.I).re = -(eps n * u) := by
              simp
            rw [hre]
            exact mul_le_of_le_one_left (fejerK_nonneg hTpos _) (Real.exp_le_one_iff.mpr (by nlinarith [heps_pos n])))
          (by
            filter_upwards with u
            have h1 : Tendsto (fun n : ℕ => -((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * Complex.I)
                atTop (𝓝 ((g : ℂ) * (u : ℂ) * Complex.I)) := by
              have hc : Tendsto (fun n : ℕ => (eps n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
                simpa only [Function.comp_def, Complex.ofReal_zero] using
                  (Complex.continuous_ofReal.tendsto 0).comp heps_tend
              simpa using (hc.mul_const (u : ℂ)).neg.add_const ((g : ℂ) * (u : ℂ) * Complex.I)
            exact ((Complex.continuous_exp.tendsto _).comp h1).mul_const _)
      -- Change variable v = x - u in the limit integral
      have hchg : ∫ u in Set.Ioi (0 : ℝ),
            Complex.exp ((g : ℂ) * (u : ℂ) * Complex.I) * (fejerK T (x - u) : ℂ) =
          Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
            ∫ v in Set.Iio x, Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ) := by
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
          ← integral_indicator measurableSet_Iio]
        have hsub := integral_sub_left_eq_self
          (fun v : ℝ => Set.indicator (Set.Iio x)
            (fun w => Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
              (Complex.exp (-((g : ℂ) * (w : ℂ) * Complex.I)) * (fejerK T w : ℂ))) v) volume x
        rw [← hsub]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        by_cases hu : 0 < u
        · have hu' : u ∈ Set.Ioi (0 : ℝ) := hu
          have hxu' : x - u ∈ Set.Iio x := by change x - u < x; linarith
          rw [Set.indicator_of_mem hu', Set.indicator_of_mem hxu', ← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        · have hu' : u ∉ Set.Ioi (0 : ℝ) := hu
          have hxu' : x - u ∉ Set.Iio x := by change ¬ (x - u < x); linarith
          rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hxu']
      rw [hchg] at ht_int
      have hmul := ht_int.const_mul ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I))
      have hre_t := (Complex.continuous_re.tendsto _).comp hmul
      simpa only [Function.comp_def, mul_assoc] using hre_t
    have htend_smooth : Tendsto (fun n : ℕ =>
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
            (R1 (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) -
              logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) /
                (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) ^ 2)).re) atTop
        (𝓝 ((((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
            (((1 - |t| / T : ℝ) : ℂ) * fBdry t)).re)) := by
      -- Uniform bound on compact box Kbox = [1/2, 1/2 + δ/2] × [-T, T] ⊆ Rect
      let Kbox : Set ℂ := (fun p : ℝ × ℝ => (1 / 2 + p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (Set.Icc (0 : ℝ) (δ / 2) ×ˢ Set.Icc (-T) T)
      have hKbox_sub : Kbox ⊆ Rect := by
        rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
        refine ⟨by simp; linarith [ha.1], by simp; linarith [ha.2],
          by simp; linarith [ht.1], by simp; linarith [ht.2]⟩
      have hKbox_comp : IsCompact Kbox :=
        (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
      obtain ⟨MR1, hMR1⟩ := hKbox_comp.exists_bound_of_continuousOn (hR1_cont.mono hKbox_sub)
      have hlogH_diff : DifferentiableOn ℂ logH Rect :=
        fun z hz => (hlogH_deriv z hz).differentiableAt.differentiableWithinAt
      have hlogH_cont : ContinuousOn logH Rect := hlogH_diff.continuousOn
      obtain ⟨MlogH, hMlogH⟩ := hKbox_comp.exists_bound_of_continuousOn (hlogH_cont.mono hKbox_sub)
      let Mdom : ℝ := 2 * T + δ + 1
      have hMdom1 : 1 ≤ Mdom := by dsimp [Mdom]; linarith
      let bound_t : ℝ → ℝ := fun t =>
        max 0 MR1 + 4 * ((∑ g ∈ SZ, (mult g : ℝ) * (abs (Real.log |t - g|) + Real.log (2 * Mdom) + Real.pi)) +
          max 0 MlogH + ‖c0‖)
      have hbound_int : IntegrableOn bound_t (Set.Ioc (-T) T) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        have hsum_int : IntervalIntegrable
            (fun t : ℝ => ∑ g ∈ SZ, (mult g : ℝ) * (abs (Real.log |t - g|) + Real.log (2 * Mdom) + Real.pi))
            volume (-T) T := by
          have hsum_eq : (fun t : ℝ => ∑ g ∈ SZ, (mult g : ℝ) * (abs (Real.log |t - g|) + Real.log (2 * Mdom) + Real.pi)) =
              ∑ g ∈ SZ, fun t : ℝ => (mult g : ℝ) * (abs (Real.log |t - g|) + Real.log (2 * Mdom) + Real.pi) := by
            ext t; simp
          rw [hsum_eq]
          refine IntervalIntegrable.sum SZ fun g _ => ?_
          exact (((intervalIntegrable_abs_log_abs_sub (-T) T g).add intervalIntegrable_const).add
            intervalIntegrable_const).const_mul (mult g : ℝ)
        exact intervalIntegrable_const.add (((hsum_int.add intervalIntegrable_const).add
          intervalIntegrable_const).const_mul 4)
      have ht_int : Tendsto (fun n : ℕ => ∫ t in Set.Ioc (-T) T,
            ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
              (R1 (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) -
                logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) /
                  (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) ^ 2)) atTop
          (𝓝 (∫ t in Set.Ioc (-T) T, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
            (((1 - |t| / T : ℝ) : ℂ) * fBdry t))) := by
        refine tendsto_integral_of_dominated_convergence bound_t (fun n => ?_) hbound_int (fun n => ?_) ?_
        · have hmap : ContinuousOn (fun t : ℝ => (1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * Complex.I)
              (Set.Icc (-T) T) := by fun_prop
          have hc : ContinuousOn (fun t : ℝ =>
              ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
                (R1 (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) -
                  logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) /
                    (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) ^ 2)) (Set.Icc (-T) T) := by
            refine (Continuous.continuousOn (by fun_prop)).mul
              ((hR1_cont.comp hmap fun t ht => (hrect_mem n t ht).1).sub
                ((hlogMfun_diff.continuousOn.comp hmap fun t ht => (hrect_mem n t ht).2).div
                  (hmap.pow 2) fun t _ h0 => by
                    have := congrArg Complex.re (eq_zero_of_pow_eq_zero h0); simp at this; linarith [heps_pos n]))
          exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · have hfin_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (-T) T)), t ∉ (SZ : Set ℝ) := by
            rw [ae_iff]
            have hsub : {t : ℝ | ¬ t ∉ (SZ : Set ℝ)} ⊆ (SZ : Set ℝ) := fun t ht => by simpa using ht
            exact measure_mono_null hsub (SZ.finite_toSet.measure_zero _)
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hfin_ae] with t ht hnotSZ
          have htIcc : t ∈ Set.Icc (-T) T := Set.Ioc_subset_Icc_self ht
          have hmem := hrect_mem n t htIcc
          have hmemK : (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I) ∈ Kbox :=
            ⟨(eps n, t), ⟨⟨(heps_pos n).le, heps_le n⟩, htIcc⟩, by push_cast; ring⟩
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have hwt1 : |1 - |t| / T| ≤ 1 := by
            have habs : |t| ≤ T := abs_le.mpr htIcc
            have hdiv : |t| / T ≤ 1 := (div_le_one hTpos).mpr habs
            rw [abs_of_nonneg (by linarith)]
            linarith [div_nonneg (abs_nonneg t) hTpos.le]
          refine (mul_le_of_le_one_left (norm_nonneg _) hwt1).trans ?_
          refine (norm_sub_le _ _).trans (add_le_add
            ((hMR1 _ hmemK).trans (le_max_right _ _)) ?_)
          rw [norm_div, norm_pow]
          have hden : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * Complex.I‖ := by
            have h1 := Complex.abs_re_le_norm ((1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * Complex.I)
            simp at h1; rw [abs_of_pos (by linarith [heps_pos n])] at h1; linarith [heps_pos n]
          have hden2 : (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
            nlinarith
          have hdiv4 : ‖logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I)‖ /
              ‖(1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 ≤
              4 * ‖logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I)‖ := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg (logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I))]
          refine hdiv4.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          rw [hlogMfun_split _ hmem]
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_
            ((hMlogH _ hmemK).trans (le_max_right _ _)))) le_rfl)
          dsimp [logSum]
          refine (norm_sum_le SZ _).trans (Finset.sum_le_sum fun g hg => ?_)
          rw [norm_mul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsub : 1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I - (1 / 2 + (g : ℂ) * Complex.I) =
              (eps n : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hsub]
          have htne : t - g ≠ 0 := fun h0 => hnotSZ (by rw [sub_eq_zero.mp h0]; exact hg)
          have htg_le : |t - g| ≤ Mdom := by
            have h1 : |t| ≤ T := abs_le.mpr htIcc
            have h2 : |g| ≤ T := ((hSZ_mem g).mp hg).1
            dsimp [Mdom]; linarith [abs_sub t g]
          have heM : eps n ≤ Mdom := by dsimp [Mdom]; linarith [heps_le n]
          -- Note: norm_complex_log_le_of_re_pos needs u ≠ 0 inside; prove directly here!
          set z : ℂ := (eps n : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I
          have hzpos : 0 < ‖z‖ := by
            have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
            have hzre : z.re = eps n := by simp [z]
            rw [hzre, abs_of_pos (heps_pos n)] at h1
            linarith [heps_pos n]
          have hz_ge : |t - g| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
          have hz_le : ‖z‖ ≤ 2 * Mdom := by
            calc
              ‖z‖ ≤ ‖(eps n : ℂ)‖ + ‖((t - g : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = eps n + |t - g| := by
                    rw [Complex.norm_real, Real.norm_of_nonneg (heps_pos n).le, norm_mul,
                      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ 2 * Mdom := by linarith
          have hlog_abs : |Real.log ‖z‖| ≤ abs (Real.log |t - g|) + Real.log (2 * Mdom) := by
            have hlog2M : 0 ≤ Real.log (2 * Mdom) := Real.log_nonneg (by linarith)
            by_cases h1 : 1 ≤ ‖z‖
            · rw [abs_of_nonneg (Real.log_nonneg h1)]
              linarith [Real.log_le_log hzpos hz_le, abs_nonneg (Real.log |t - g|)]
            · push Not at h1
              rw [abs_of_nonpos (Real.log_nonpos hzpos.le h1.le)]
              have hle := Real.log_le_log (abs_pos.mpr htne) hz_ge
              linarith [neg_le_abs (Real.log |t - g|)]
          have hdef : Complex.log z = (Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * Complex.I :=
            Complex.ext (by simp [Complex.log_re]) (by simp [Complex.log_im])
          rw [hdef]
          calc
            ‖(Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * Complex.I‖
                ≤ ‖(Real.log ‖z‖ : ℂ)‖ + ‖(Complex.arg z : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |Real.log ‖z‖| + |Complex.arg z| := by
                  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                    Complex.norm_real, Real.norm_eq_abs]
            _ ≤ abs (Real.log |t - g|) + Real.log (2 * Mdom) + Real.pi := by
                  linarith [Complex.abs_arg_le_pi z]
        · have hfin_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (-T) T)), t ∉ (SZ : Set ℝ) := by
            rw [ae_iff]
            have hsub : {t : ℝ | ¬ t ∉ (SZ : Set ℝ)} ⊆ (SZ : Set ℝ) := fun t ht => by simpa using ht
            exact measure_mono_null hsub (SZ.finite_toSet.measure_zero _)
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hfin_ae] with t ht hnotSZ
          have htIcc : t ∈ Set.Icc (-T) T := Set.Ioc_subset_Icc_self ht
          have hbase_mem : (1 / 2 + (t : ℂ) * Complex.I) ∈ Rect :=
            ⟨by simp; linarith, by simp; linarith, by simp; linarith [htIcc.1], by simp; linarith [htIcc.2]⟩
          have hz_tend : Tendsto (fun n : ℕ => (1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * Complex.I)
              atTop (𝓝 (1 / 2 + (t : ℂ) * Complex.I)) := by
            have hc : Tendsto (fun n : ℕ => (eps n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
              simpa only [Function.comp_def, Complex.ofReal_zero] using
                (Complex.continuous_ofReal.tendsto 0).comp heps_tend
            simpa using (hc.const_add (1 / 2 : ℂ)).add_const ((t : ℂ) * Complex.I)
          have hR1_tend : Tendsto (fun n : ℕ => R1 (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I))
              atTop (𝓝 (R1 (1 / 2 + (t : ℂ) * Complex.I))) :=
            (hR1_cont.continuousAt (hRect_open.mem_nhds hbase_mem)).tendsto.comp hz_tend
          have hlogH_tend : Tendsto (fun n : ℕ => logH (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I))
              atTop (𝓝 (logH (1 / 2 + (t : ℂ) * Complex.I))) :=
            (hlogH_cont.continuousAt (hRect_open.mem_nhds hbase_mem)).tendsto.comp hz_tend
          have hlogSum_tend : Tendsto (fun n : ℕ => logSum (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I))
              atTop (𝓝 (∑ g ∈ SZ, (mult g : ℂ) * Complex.log (((t - g : ℝ) : ℂ) * Complex.I))) := by
            refine tendsto_finsetSum SZ fun g hg => ?_
            have htne : t - g ≠ 0 := fun h0 => hnotSZ (by rw [sub_eq_zero.mp h0]; exact hg)
            have hslit : (((t - g : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane :=
              Or.inr (by simpa using htne)
            have harg_t : Tendsto (fun n : ℕ =>
                (1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * Complex.I - (1 / 2 + (g : ℂ) * Complex.I))
                atTop (𝓝 (((t - g : ℝ) : ℂ) * Complex.I)) := by
              have hc : Tendsto (fun n : ℕ => (eps n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
                simpa only [Function.comp_def, Complex.ofReal_zero] using
                  (Complex.continuous_ofReal.tendsto 0).comp heps_tend
              have h0 : (0 : ℂ) + ((t - g : ℝ) : ℂ) * Complex.I = ((t - g : ℝ) : ℂ) * Complex.I := zero_add _
              rw [← h0]
              exact (hc.add_const (((t - g : ℝ) : ℂ) * Complex.I)).congr fun n => by push_cast; ring
            exact (((hasDerivAt_id (((t - g : ℝ) : ℂ) * Complex.I)).clog hslit).continuousAt.tendsto.comp harg_t).const_mul _
          have hlogMfun_tend : Tendsto (fun n : ℕ => logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * Complex.I))
              atTop (𝓝 ((∑ g ∈ SZ, (mult g : ℂ) * Complex.log (((t - g : ℝ) : ℂ) * Complex.I)) +
                logH (1 / 2 + (t : ℂ) * Complex.I) + c0)) := by
            refine ((hlogSum_tend.add hlogH_tend).add_const c0).congr fun n => ?_
            exact (hlogMfun_split _ (hrect_mem n t htIcc)).symm
          have hden_ne : (1 / 2 + (t : ℂ) * Complex.I) ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => by
            have := congrArg Complex.re h; simp at this)
          have htot := (hR1_tend.sub (hlogMfun_tend.div (hz_tend.pow 2) hden_ne)).const_mul
            (((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
          refine htot.trans ?_
          dsimp [fBdry]; ring_nf; exact le_rfl
      simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      exact (Complex.continuous_re.tendsto _).comp (ht_int.const_mul _)
    -- Apply ge_of_tendsto to pass to the limit n → ∞!
    have htend_rhs := ((htend_poles.add htend_smooth).add_const (C_fin / (x - u1) ^ 2)).add_const
      ((B0 + 1) * (2 * fejerConst / Real.pi))
    exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hnonneg_n)
  -- Step 6e: Take x = k - 1/T → ∞!
  have hx_tend : Tendsto (fun k : ℕ => (k : ℝ) - 1 / T) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + (-(1 / T))) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact h1.congr fun k => by ring
  have hRL_tend : Tendsto (fun k : ℕ =>
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t in (-T)..T, Complex.exp ((t : ℂ) * (((k : ℝ) - 1 / T : ℝ) : ℂ) * Complex.I) *
          (((1 - |t| / T : ℝ) : ℂ) * fBdry t)).re) atTop (𝓝 0) := by
    have h1 := (tendsto_integral_exp_Icc hTpos (fun t => ((1 - |t| / T : ℝ) : ℂ) * fBdry t)).comp hx_tend
    have h2 := (Complex.continuous_re.tendsto ((((1 / (2 * Real.pi) : ℝ) : ℂ) * 0))).comp
      (h1.const_mul (((1 / (2 * Real.pi) : ℝ) : ℂ)))
    simpa only [Function.comp_def, mul_zero, Complex.zero_re] using h2
  have hfin_tend : Tendsto (fun k : ℕ => C_fin / (((k : ℝ) - 1 / T) - u1) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (((k : ℝ) - 1 / T) - u1) ^ 2) atTop atTop := by
      have hlin : Tendsto (fun k : ℕ => ((k : ℝ) - 1 / T) - u1) atTop atTop := by
        have h0 := hx_tend.atTop_add (tendsto_const_nhds (x := -u1))
        exact h0.congr fun k => by ring
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    exact tendsto_const_nhds.div_atTop h1
  have htail_tend : Tendsto (fun k : ℕ =>
      (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
        Complex.exp ((g : ℂ) * (((k : ℝ) - 1 / T : ℝ) : ℂ) * Complex.I) *
        ∫ v in Set.Ici ((k : ℝ) - 1 / T),
          Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ))).re) atTop (𝓝 0) := by
    have hsum0 : (0 : ℝ) = ∑ _g ∈ SZ, (0 : ℝ) := by simp
    rw [hsum0]
    simp_rw [Complex.re_sum]
    refine tendsto_finsetSum SZ fun g _ => ?_
    have hnorm0 : Tendsto (fun k : ℕ =>
        ‖((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
          Complex.exp ((g : ℂ) * (((k : ℝ) - 1 / T : ℝ) : ℂ) * Complex.I) *
          ∫ v in Set.Ici ((k : ℝ) - 1 / T),
            Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ)‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun k : ℕ =>
          ‖(mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)‖ * (2 / (Real.pi * T * ((k : ℝ) - 1 / T)))) ?_ ?_
      · refine Filter.eventually_atTop.mpr ⟨2, fun k hk => ?_⟩
        set x : ℝ := (k : ℝ) - 1 / T
        have hxpos : 0 < x := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h1T : 1 / T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT
          dsimp [x]; linarith
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul,
          show (g : ℂ) * (x : ℂ) * Complex.I = ((g * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [integral_Ici_eq_integral_Ioi]
        calc
          ‖∫ v in Set.Ioi x, Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ)‖
              ≤ ∫ v in Set.Ioi x, ‖Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ)‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ v in Set.Ioi x, (2 / (Real.pi * T)) * v ^ (-2 : ℝ) := by
                refine setIntegral_mono_on
                  (((integrable_fejerK hTpos).integrableOn).mono'
                    (((by fun_prop : Continuous fun v : ℝ =>
                      Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I))).aestronglyMeasurable.mul
                      ((Complex.continuous_ofReal.measurable.comp (measurable_fejerK T)).aestronglyMeasurable)).norm)
                    (by
                      filter_upwards with v
                      rw [norm_norm, norm_mul,
                        show -((g : ℂ) * (v : ℂ) * Complex.I) = ((-(g * v) : ℝ) : ℂ) * Complex.I by
                          push_cast; ring,
                        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
                        Real.norm_of_nonneg (fejerK_nonneg hTpos _)]))
                  ((integrableOn_Ioi_rpow_of_lt (by norm_num) hxpos).const_mul _) measurableSet_Ioi fun v hv => ?_
                have hvpos : 0 < v := hxpos.trans hv
                rw [norm_mul,
                  show -((g : ℂ) * (v : ℂ) * Complex.I) = ((-(g * v) : ℝ) : ℂ) * Complex.I by
                    push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
                  Real.norm_of_nonneg (fejerK_nonneg hTpos _)]
                calc
                  fejerK T v ≤ 2 / (Real.pi * T * v ^ 2) := fejerK_le_tail hTpos hvpos.ne'
                  _ = (2 / (Real.pi * T)) * v ^ (-2 : ℝ) := by
                        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hvpos.le,
                          Real.rpow_natCast]; ring
          _ = 2 / (Real.pi * T * x) := by
                rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hxpos]
                rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
                field_simp [Real.pi_pos.ne', hTpos.ne', hxpos.ne']
      · have hlin : Tendsto (fun k : ℕ => Real.pi * T * ((k : ℝ) - 1 / T)) atTop atTop :=
          hx_tend.const_mul_atTop (by positivity)
        simpa using (tendsto_const_nhds (x := (2 : ℝ)) |>.div_atTop hlin).const_mul
          ‖(mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)‖
    exact squeeze_zero_norm (fun k => Complex.abs_re_le_norm _) hnorm0
  let errK : ℕ → ℝ := fun k =>
    -(∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
      Complex.exp ((g : ℂ) * (((k : ℝ) - 1 / T : ℝ) : ℂ) * Complex.I) *
      ∫ v in Set.Ici ((k : ℝ) - 1 / T),
        Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ))).re +
    (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t in (-T)..T, Complex.exp ((t : ℂ) * (((k : ℝ) - 1 / T : ℝ) : ℂ) * Complex.I) *
        (((1 - |t| / T : ℝ) : ℂ) * fBdry t)).re +
    C_fin / (((k : ℝ) - 1 / T) - u1) ^ 2
  have herr_tend : Tendsto errK atTop (𝓝 0) := by
    simpa [errK] using (htail_tend.neg.add hRL_tend).add hfin_tend
  have hC4_pos : 0 < 4 * fejerConst / Real.pi := by
    have := fejerConst_pos; positivity
  have hC2_pos : 0 < 2 * fejerConst / Real.pi := by
    have := fejerConst_pos; positivity
  have herr_small : ∀ᶠ k : ℕ in atTop, errK k ≤ 2 * fejerConst / Real.pi := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr_tend) (2 * fejerConst / Real.pi) hC2_pos
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero] at h1
    linarith [(abs_lt.mp h1).2]
  have hk_big : ∀ᶠ k : ℕ in atTop, u1 + 1 < (k : ℝ) - 1 / T := by
    refine Filter.eventually_atTop.mpr ⟨⌈u1 + 2⌉₊, fun k hk => ?_⟩
    have h1 : u1 + 2 ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
    have h1T : 1 / T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT
    linarith
  filter_upwards [herr_small, hk_big] with k hk_err hk_x
  set x : ℝ := (k : ℝ) - 1 / T
  have hineq := hmain_x x hk_x
  have hsplit_pole : (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
      Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
      ∫ v in Set.Iio x, Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ))).re =
      (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
        Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
        (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ))).re -
      (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
        Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
        ∫ v in Set.Ici x, Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ))).re := by
    simp_rw [Complex.re_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hint_g : Integrable (fun v : ℝ =>
        Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ)) := by
      refine (integrable_fejerK hTpos).mono'
        ((by fun_prop : Continuous fun v : ℝ =>
          Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I))).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.measurable.comp (measurable_fejerK T)).aestronglyMeasurable) ?_
      filter_upwards with v
      rw [norm_mul,
        show -((g : ℂ) * (v : ℂ) * Complex.I) = ((-(g * v) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (fejerK_nonneg hTpos _)]
    have hadd : (∫ v in Set.Iio x, Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ)) +
        (∫ v in Set.Ici x, Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ)) =
        (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ) := by
      rw [← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici hint_g.integrableOn hint_g.integrableOn,
        Set.Iio_union_Ici, setIntegral_univ, integral_exp_mul_fejerK hTpos ((hSZ_mem g).mp hg).1]
    have hsub : ∫ v in Set.Iio x, Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ) =
        (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ) -
        ∫ v in Set.Ici x, Complex.exp (-((g : ℂ) * (v : ℂ) * Complex.I)) * (fejerK T v : ℂ) := by
      linear_combination hadd
    rw [hsub, mul_sub, Complex.sub_re]
  have hpair_sum : (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
      Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
      (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ))).re =
      -((4 * fejerConst / Real.pi) *
        ∑ g ∈ Z, let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (-g / T) : ℂ)
          ((analyticOrderAt Mfun (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
            ((1 - g / T) * (-(v.re / 2 + g * v.im)) / (1 / 4 + g ^ 2))) := by
    dsimp only [SZ]
    rw [Complex.re_sum, Finset.sum_union hZ_disj, Finset.sum_image (fun a _ b _ h => neg_injective h),
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg0 : 0 < g := ((hZ_M g).mp hg).1
    have hv_eq : (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (-g / T) : ℂ) =
        Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) := by
      have hpow_c : ∀ n : ℕ, (((Circle.exp g : Circle) ^ n : Circle) : ℂ) = ((Circle.exp g : ℂ)) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, Circle.coe_mul, ih]
      rw [hpow_c k, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; dsimp [x]; push_cast; ring
    have hterm_re : (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
        Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
        (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ)).re =
        (2 * fejerConst / Real.pi) * ((mult g : ℝ) *
          ((1 - g / T) * ((Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I)).re / 2 +
            g * (Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I)).im) / (1 / 4 + g ^ 2))) := by
      rw [abs_of_pos hg0]
      have hdiv_eq : (1 : ℂ) / (1 / 2 + (g : ℂ) * Complex.I) =
          (((1 / 2 : ℝ) : ℂ) - (g : ℂ) * Complex.I) / (((1 / 4 + g ^ 2 : ℝ) : ℂ)) := by
        have h1 : (1 / 2 : ℂ) + (g : ℂ) * Complex.I ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this
        have h2 : ((1 / 4 + g ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        rw [div_eq_div_iff h1 h2]
        push_cast
        linear_combination (g : ℂ) ^ 2 * Complex.I_sq
      have hrew : ((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
          Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
          (((2 * fejerConst / Real.pi) * (1 - g / T) : ℝ) : ℂ) =
          (((2 * fejerConst / Real.pi) * (mult g : ℝ) * (1 - g / T) / (1 / 4 + g ^ 2) : ℝ) : ℂ) *
            ((((1 / 2 : ℝ) : ℂ) - (g : ℂ) * Complex.I) * Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I)) := by
        rw [div_eq_mul_inv, (one_div (1 / 2 + (g : ℂ) * Complex.I)).symm, hdiv_eq]
        push_cast; ring
      rw [hrew, Complex.re_ofReal_mul]
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_im, Complex.sub_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hneg_re : (((mult (-g) : ℂ) / (1 / 2 + ((-g : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((-g : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
        (((2 * fejerConst / Real.pi) * (1 - |-g| / T) : ℝ) : ℂ)).re =
        (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
          Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
          (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ)).re := by
      have hconj : starRingEnd ℂ (((mult g : ℂ) / (1 / 2 + (g : ℂ) * Complex.I)) *
          Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) *
          (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ)) =
          ((mult (-g) : ℂ) / (1 / 2 + ((-g : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((-g : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
          (((2 * fejerConst / Real.pi) * (1 - |-g| / T) : ℝ) : ℂ) := by
        rw [hmult_neg g, abs_neg]
        simp only [map_mul, map_div₀, map_natCast, map_add, map_one, map_ofNat,
          Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj]
        push_cast; ring
      rw [← hconj, Complex.conj_re]
    rw [hneg_re, hterm_re, hv_eq]
    dsimp [mult]; ring
  rw [hsplit_pole, hpair_sum] at hineq
  have hS_le : (4 * fejerConst / Real.pi) *
      (∑ g ∈ Z, let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (-g / T) : ℂ)
        ((analyticOrderAt Mfun (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
          ((1 - g / T) * (-(v.re / 2 + g * v.im)) / (1 / 4 + g ^ 2))) ≤
      (4 * fejerConst / Real.pi) * (B0 + 1) := by
    have h41 : (B0 + 1) * (2 * fejerConst / Real.pi) + 2 * fejerConst / Real.pi ≤
        (4 * fejerConst / Real.pi) * (B0 + 1) := by
      have := fejerConst_pos
      have := Real.pi_pos
      have hle : (2 * B0 + 4) * (fejerConst / Real.pi) ≤ (4 * B0 + 4) * (fejerConst / Real.pi) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have he1 : (B0 + 1) * (2 * fejerConst / Real.pi) + 2 * fejerConst / Real.pi =
          (2 * B0 + 4) * (fejerConst / Real.pi) := by ring
      have he2 : (4 * fejerConst / Real.pi) * (B0 + 1) = (4 * B0 + 4) * (fejerConst / Real.pi) := by ring
      linarith
    dsimp [errK] at hk_err
    linarith
  have hS_final := le_of_mul_le_mul_left hS_le hC4_pos
  refine le_trans ?_ hS_final
  refine le_of_eq (Finset.sum_congr rfl fun g _ => ?_)
  dsimp only
  rw [hM_ord]

/- ### Part D: Compact-group recurrence and final contradiction -/

lemma trig_bounds_upper {g T : ℝ} (hg : 0 < g) (hT : 0 < T) (hle : g ≤ T) :
    0 ≤ (1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2) ∧
    (1 - g / T) * (Real.cos (g / T) / 2) / (1 / 4 + g ^ 2) ≤ (1 / 2) / (1 / 4 + g ^ 2) ∧
    (1 ≤ g → g ≤ T / 2 →
      1 / (8 * T) ≤ (1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2)) := by
  have h0 : 0 ≤ g / T := div_nonneg hg.le hT.le
  have h1 : g / T ≤ 1 := (div_le_one hT).mpr hle
  have hp : g / T ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos_le1 : Real.cos (g / T) ≤ 1 := Real.cos_le_one _
  have hcos_nn : 0 ≤ Real.cos (g / T) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hp⟩
  have hsin : (g / T) / 2 ≤ Real.sin (g / T) := by
    have hcoef : (1 : ℝ) / 2 ≤ 2 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    exact (show (g / T) / 2 ≤ 2 / Real.pi * (g / T) by
      nlinarith [mul_le_mul_of_nonneg_right hcoef h0]).trans (Real.mul_le_sin h0 hp)
  have hden : 0 < (1 : ℝ) / 4 + g ^ 2 := by positivity
  refine ⟨div_nonneg (mul_nonneg (by linarith) (mul_nonneg hg.le (by linarith))) hden.le, ?_, ?_⟩
  · refine div_le_div_of_nonneg_right ?_ hden.le
    have h1g : 1 - g / T ≤ 1 := by linarith
    have h1g_nn : 0 ≤ 1 - g / T := by linarith
    nlinarith
  · intro hg1 hhalf
    apply (le_div_iff₀ hden).mpr
    calc
      1 / (8 * T) * (1 / 4 + g ^ 2) ≤ (1 / 2) * (g * ((g / T) / 2)) := by
        field_simp
        nlinarith [sq_nonneg (g - 1)]
      _ ≤ (1 - g / T) * (g * Real.sin (g / T)) := by
        apply mul_le_mul _ _ (by positivity) (by linarith)
        · have ht : g / T ≤ 1 / 2 := (div_le_iff₀ hT).mpr (by linarith)
          linarith
        · exact mul_le_mul_of_nonneg_left hsin hg.le


end SkewesH1Proof

theorem proof_H1 : OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R2.H1 := by
  classical
  intro B X
  by_contra hn
  let B0 : ℝ := max 1 B
  have hB0 : 1 ≤ B0 := le_max_left 1 B
  have hup : ∀ᶠ x : ℝ in Filter.atTop,
      SkewesH1Proof.piWeight x - Real.logIntegral x ≤ B0 * (Real.sqrt x / Real.log x) := by
    filter_upwards [Filter.eventually_ge_atTop (max 2 X)] with x hx
    have hle : SkewesH1Proof.piWeight x ≤ Real.logIntegral x + B * (Real.sqrt x / Real.log x) :=
      le_of_not_gt fun hgt => hn ⟨x, hx, hgt⟩
    have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left 2 X) hx
    have hfac_nn : 0 ≤ Real.sqrt x / Real.log x :=
      div_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg (by linarith))
    have hB_le : B * (Real.sqrt x / Real.log x) ≤ B0 * (Real.sqrt x / Real.log x) :=
      mul_le_mul_of_nonneg_right (le_max_right 1 B) hfac_nn
    linarith
  have hRH := SkewesH1Proof.landau_zero_free_upper hB0 hup
  obtain ⟨C0, hC0_nn, hC0⟩ := SkewesH1Proof.sum_inv_sq_zeros_bounded
  let M : ℝ := 8 * (C0 / 2 + B0 + 10)
  have hM_pos : 0 < M := by dsimp [M]; linarith
  obtain ⟨T, Z, hT, hZ, hmass⟩ := SkewesH1Proof.critical_line_zero_count_param M hM_pos hRH
  have hTpos : 0 < T := by linarith
  let w (g : ℝ) : ℝ :=
    ((analyticOrderAt SkewesH1Proof.zetaReg (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ)
  let C : Finset ℝ := Z.filter (fun g => 1 ≤ g ∧ g ≤ T / 2)
  let termPos (g : ℝ) : ℝ := (1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2)
  let termNeg (g : ℝ) : ℝ := (1 - g / T) * (Real.cos (g / T) / 2) / (1 / 4 + g ^ 2)
  have hpos_lower : C0 / 2 + B0 + 10 < ∑ g ∈ Z, w g * termPos g := by
    have hbound : (∑ g ∈ C, w g) / (8 * T) ≤ ∑ g ∈ C, w g * termPos g := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun g hg => ?_
      obtain ⟨hgZ, hg1, hg2⟩ := Finset.mem_filter.mp hg
      obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hgZ
      have hh := (SkewesH1Proof.trig_bounds_upper hg0 hTpos hgle).2.2 hg1 hg2
      simpa only [termPos, div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hh (show 0 ≤ w g by dsimp [w]; positivity)
    have hinc : ∑ g ∈ C, w g * termPos g ≤ ∑ g ∈ Z, w g * termPos g := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g hg _ => ?_
      obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hg
      exact mul_nonneg (by dsimp [w]; positivity)
        (SkewesH1Proof.trig_bounds_upper hg0 hTpos hgle).1
    have hlt : C0 / 2 + B0 + 10 < (∑ g ∈ C, w g) / (8 * T) :=
      (lt_div_iff₀ (by positivity)).mpr (by dsimp [M, C, w] at hmass ⊢; linarith)
    exact lt_of_lt_of_le hlt (hbound.trans hinc)
  have hneg_upper : ∑ g ∈ Z, w g * termNeg g ≤ C0 / 2 := by
    calc
      ∑ g ∈ Z, w g * termNeg g
          ≤ ∑ g ∈ Z, w g * ((1 / 2) / (1 / 4 + g ^ 2)) := by
            refine Finset.sum_le_sum fun g hg => ?_
            obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hg
            exact mul_le_mul_of_nonneg_left
              (SkewesH1Proof.trig_bounds_upper hg0 hTpos hgle).2.1
              (by dsimp [w]; positivity)
      _ = (1 / 2) * ∑ g ∈ Z, w g / (1 / 4 + g ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => by ring
      _ ≤ (1 / 2) * C0 := mul_le_mul_of_nonneg_left (hC0 T Z hT hZ) (by norm_num)
      _ = C0 / 2 := by ring
  let phase (z : ℝ → Circle) : ℝ :=
    ∑ g ∈ Z, let v := (z g : ℂ) * (Circle.exp (-g / T) : ℂ)
      w g * ((1 - g / T) * (-(v.re / 2 + g * v.im)) / (1 / 4 + g ^ 2))
  have hc : Continuous phase := by dsimp only [phase]; fun_prop
  have atOne : B0 + 1 < phase 1 := by
    have heq : phase 1 = (∑ g ∈ Z, w g * termPos g) - (∑ g ∈ Z, w g * termNeg g) := by
      dsimp only [phase, termPos, termNeg]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hr : (Circle.exp (-g / T) : ℂ).re = Real.cos (g / T) := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, neg_div, Real.cos_neg]
      have hi : (Circle.exp (-g / T) : ℂ).im = -Real.sin (g / T) := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, neg_div, Real.sin_neg]
      simp only [Pi.one_apply, Circle.coe_one, one_mul, hr, hi]
      ring
    rw [heq]
    linarith
  let a (g : ℝ) : Circle := Circle.exp g
  have hrec := mapClusterPt_one_atTop_pow a
  have hnear : {z : ℝ → Circle | B0 + 1 < phase z} ∈ nhds 1 :=
    hc.continuousAt.eventually (lt_mem_nhds atOne)
  have often := (mapClusterPt_iff_frequently.mp hrec) _ hnear
  have tail := SkewesH1Proof.fejer_explicit_formula_upper hB0 hup hRH T Z hT hZ
  obtain ⟨k, hlo, hhi⟩ := (often.and_eventually tail).exists
  exact (not_lt_of_ge hhi) hlo

/-
The certified critical-line zero in (14.13, 14.14) is adapted from
https://github.com/teal-sea/zeta-lab/tree/91848c0c0c387179a54784e3c3b7d4252414bb43/hunts/hardy_first_zero.
Its supporting modules are combined here for the challenge's single-file checker.
The final minimum-height argument follows the reduction in open-math-agents PR 2872.

MIT License

Copyright (c) 2026 Thomas Lince

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section








open Complex
open scoped ComplexConjugate

/--
Hardy's Z function.

Defined using the completed Riemann zeta function `Λ(s)` to avoid
needing a continuous branch of `log Γ` along the critical line.
Since `Λ(1/2 + it)` is real, we divide by the positive real factor
`π^(-1/4) * ‖Γ(1/4 + I*t/2)‖` to obtain `Z(t)`.

Note: The goal is to eventually type this as `ℝ → ℝ` if preferred by Mathlib,
but here we start with the definition over `ℂ` or returning `ℂ` for easier
algebra before extracting the real part or proving it's real.
-/
noncomputable def hardyZ (t : ℝ) : ℂ :=
  completedRiemannZeta (1/2 + t * I) /
    ( (Real.pi : ℂ) ^ (-(1/4 : ℝ) : ℂ) * ‖Gamma (1/4 + t / 2 * I)‖ )

lemma Gammaℝ_conj (s : ℂ) : conj (Gammaℝ s) = Gammaℝ (conj s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj]
  have hpi : (↑Real.pi : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  have h1 := (cpow_conj (↑Real.pi) (-s/2) hpi).symm
  rw [conj_ofReal] at h1
  rw [h1]
  congr 1
  · congr 1
    rw [map_div₀, map_neg]
    congr 2
    exact map_ofNat (starRingEnd ℂ) 2
  · congr 1
    rw [map_div₀]
    congr 1
    exact map_ofNat (starRingEnd ℂ) 2

lemma completedRiemannZeta_conj_half (t : ℝ) :
    conj (completedRiemannZeta (1/2 + t * I)) = completedRiemannZeta (1/2 - t * I) := by
  let s : ℂ := 1/2 + t * I
  have hs_re : 0 < s.re := by
    dsimp [s]; simp
  have hcs_re : 0 < (conj s).re := by
    rw [conj_re]; exact hs_re
  have H1 : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    have h_s_ne_zero : s ≠ 0 := by
      intro h
      have : s.re = 0 := by rw [h, zero_re]
      linarith
    rw [riemannZeta_def_of_ne_zero h_s_ne_zero]
    exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs_re)).symm
  have H2 : completedRiemannZeta (conj s) = riemannZeta (conj s) * Gammaℝ (conj s) := by
    have h_s_ne_zero : conj s ≠ 0 := by
      intro h
      have : (conj s).re = 0 := by rw [h, zero_re]
      linarith
    rw [riemannZeta_def_of_ne_zero h_s_ne_zero]
    exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hcs_re)).symm
  have h_conj_s : conj (1/2 + (t:ℂ) * I) = 1/2 - t * I := by
    apply Complex.ext <;> simp
  rw [← h_conj_s]
  change conj (completedRiemannZeta s) = completedRiemannZeta (conj s)
  rw [H1, H2, map_mul, ← riemannZeta_conj, Gammaℝ_conj]

/-- `Z t` is strictly real. -/
lemma hardyZ_is_real (t : ℝ) : ∃ (r : ℝ), hardyZ t = r := by
  use (hardyZ t).re
  symm
  apply conj_eq_iff_re.mp
  dsimp [hardyZ]
  rw [map_div₀, completedRiemannZeta_conj_half]
  congr 1
  · have h_symm : 1/2 - (t:ℂ) * I = 1 - (1/2 + (t:ℂ) * I) := by ring
    rw [h_symm, completedRiemannZeta_one_sub]
  · rw [map_mul]
    congr 1
    · have hpi : (↑Real.pi : ℂ).arg ≠ Real.pi := by
        rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne
      have h1 := (cpow_conj (↑Real.pi) (-(1/4:ℝ)) hpi).symm
      rw [conj_ofReal, map_neg, conj_ofReal] at h1
      exact h1
    · exact conj_ofReal _

/-- The absolute value of `Z t` is exactly the absolute value of `ζ(1/2 + it)`. -/
lemma abs_hardyZ_eq_abs_zeta (t : ℝ) : ‖hardyZ t‖ = ‖riemannZeta (1/2 + t * I)‖ := by
  dsimp [hardyZ]
  rw [norm_div]
  let s : ℂ := 1/2 + t * I
  have hs_re : 0 < s.re := by
    dsimp [s]
    norm_num
  have h_s_ne_zero : s ≠ 0 := by
    intro h
    have h_re : s.re = 0 := by rw [h, zero_re]
    dsimp [s] at h_re
    norm_num at h_re
  have H1 : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero h_s_ne_zero]
    exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs_re)).symm
  rw [H1, norm_mul]
  have H3 : ‖(↑Real.pi : ℂ) ^ (-(1/4 : ℝ) : ℂ) * (‖Gamma (1/4 + ↑t / 2 * I)‖ : ℂ)‖ = ‖Gammaℝ s‖ := by
    rw [Gammaℝ_def, norm_mul, norm_mul]
    congr 1
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      congr 1
      have H_re : (-(1/4 : ℝ) : ℂ).re = (-s/2).re := by
        dsimp [s]; simp; norm_num
      exact H_re
    · rw [Complex.norm_of_nonneg (norm_nonneg _)]
      congr 1
      have H_eq : 1/4 + (t:ℂ) / 2 * I = s / 2 := by
        dsimp [s]; apply Complex.ext <;> simp <;> ring
      rw [H_eq]
  rw [H3, mul_div_cancel_right₀]
  rw [norm_ne_zero_iff]
  exact Gammaℝ_ne_zero_of_re_pos hs_re

/-- `Z t` is an even function. -/
lemma hardyZ_even (t : ℝ) : hardyZ (-t) = hardyZ t := by
  unfold hardyZ
  push_cast
  have H_num : completedRiemannZeta (1/2 + -(t:ℂ) * I) = completedRiemannZeta (1/2 + t * I) := by
    have H : 1/2 + -(t:ℂ) * I = 1 - (1/2 + (t:ℂ) * I) := by ring
    rw [H, completedRiemannZeta_one_sub]
  rw [H_num]
  congr 1
  congr 1
  have H_den : 1/4 + -(t:ℂ) / 2 * I = conj (1/4 + (t:ℂ) / 2 * I) := by
    apply Complex.ext_iff.mpr
    constructor
    · rw [Complex.conj_re]
      simp
    · rw [Complex.conj_im]
      simp; ring
  rw [H_den, Gamma_conj, Complex.norm_conj]

/-- `Z t` is zero if and only if `ζ(1/2 + it)` is zero. -/
lemma hardyZ_zero_iff (t : ℝ) : hardyZ t = 0 ↔ riemannZeta (1/2 + t * I) = 0 := by
  have h1 : hardyZ t = 0 ↔ ‖hardyZ t‖ = 0 := norm_eq_zero.symm
  have h2 : riemannZeta (1/2 + (t:ℂ) * I) = 0 ↔ ‖riemannZeta (1/2 + (t:ℂ) * I)‖ = 0 := norm_eq_zero.symm
  rw [h1, h2, abs_hardyZ_eq_abs_zeta]

/-- `Z t` is continuous. -/
lemma continuous_hardyZ : Continuous hardyZ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold hardyZ
  apply ContinuousAt.div
  · let f (t : ℝ) : ℂ := 1/2 + (t : ℂ) * I
    have h1 : ContinuousAt f x := by
      have h_cont : Continuous f := by
        refine continuous_const.add ?_
        refine Continuous.mul continuous_ofReal continuous_const
      exact h_cont.continuousAt
    have hs0 : f x ≠ 0 := by
      intro h; have h_re : (f x).re = 0 := by rw [h, zero_re]
      dsimp [f] at h_re; norm_num at h_re
    have hs1 : f x ≠ 1 := by
      intro h; have h_re : (f x).re = 1 := by rw [h, one_re]
      dsimp [f] at h_re; norm_num at h_re
    exact (differentiableAt_completedZeta hs0 hs1).continuousAt.comp h1
  · have H_const : ContinuousAt (fun (t : ℝ) => (↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ)) x := continuousAt_const
    let f (t : ℝ) : ℂ := 1 / 4 + (t : ℂ) / 2 * I
    have H_arg : ContinuousAt f x := by
      have h_cont : Continuous f := by
        refine continuous_const.add ?_
        refine Continuous.mul ?_ continuous_const
        refine Continuous.div continuous_ofReal continuous_const ?_
        intro _; exact two_ne_zero
      exact h_cont.continuousAt
    have H_gamma : ContinuousAt (fun (t : ℝ) => (‖Gamma (f t)‖ : ℂ)) x := by
      have hc1 : ContinuousAt Gamma (f x) := by
        apply continuousAt_Gamma
        intro m h_eq
        have h_re : (f x).re = (-m : ℂ).re := by rw [h_eq]
        dsimp [f] at h_re; simp at h_re
        have hm : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
        linarith
      exact continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.comp (hc1.comp H_arg))
    exact H_const.mul H_gamma
  · intro h
    let f (t : ℝ) : ℂ := 1 / 4 + (t : ℂ) / 2 * I
    have h_mul : (↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ) * (‖Gamma (f x)‖ : ℂ) = 0 := h
    rw [mul_eq_zero] at h_mul
    cases h_mul with
    | inl h_pi =>
      have H_pi_ne : (↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ) ≠ 0 := by
        intro h_eq
        have h_norm : ‖(↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ)‖ = 0 := by rw [h_eq, norm_zero]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos] at h_norm
        have h_re : (-(1 / 4 : ℝ) : ℂ).re = -1 / 4 := by norm_num
        rw [h_re] at h_norm
        have h_pos : (Real.pi : ℝ) ^ (-1/4 : ℝ) > 0 := Real.rpow_pos_of_pos Real.pi_pos _
        linarith
      exact H_pi_ne h_pi
    | inr h_gamma =>
      have H_g_norm_zero : ‖Gamma (f x)‖ = 0 := by
        exact (Complex.ofReal_eq_zero).mp h_gamma
      rw [norm_eq_zero] at H_g_norm_zero
      have H_g_ne_zero : Gamma (f x) ≠ 0 := by
        apply Gamma_ne_zero
        intro m h_eq
        have h_re : (f x).re = (-m : ℂ).re := by rw [h_eq]
        dsimp [f] at h_re; simp at h_re
        have hm : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
        linarith
      exact H_g_ne_zero H_g_norm_zero

/-!
### The real-valued Z

`hardyZ_is_real` proves every value of `hardyZ` equals some real number, but
`hardyZ` itself is still typed `ℝ → ℂ`: the docstring at the top of this file
flagged that as provisional (“the goal is to eventually type this as
`ℝ → ℝ`”). This section meets that goal, purely additively: `hardyZReal` and
everything below are *derived* from the five lemmas above via the coercion
`ℝ → ℂ`, without editing a single one of them, so nothing already
kernel-checked is put at risk by this section existing.
-/

/-- Hardy's Z, retyped `ℝ → ℝ` now that `hardyZ_is_real` is proved. -/
noncomputable def hardyZReal (t : ℝ) : ℝ := (hardyZ t).re

/-- `hardyZReal` and `hardyZ` agree under the standard `ℝ → ℂ` coercion. -/
lemma hardyZReal_eq_hardyZ (t : ℝ) : (hardyZReal t : ℂ) = hardyZ t := by
  obtain ⟨r, hr⟩ := hardyZ_is_real t
  unfold hardyZReal
  rw [hr, Complex.ofReal_re]

/-- The real-valued Z has the same magnitude as `ζ(1/2 + it)`. -/
lemma abs_hardyZReal_eq_abs_zeta (t : ℝ) :
    |hardyZReal t| = ‖riemannZeta (1/2 + t * I)‖ := by
  rw [← abs_hardyZ_eq_abs_zeta t, ← hardyZReal_eq_hardyZ t, Complex.norm_real,
    Real.norm_eq_abs]

/-- `hardyZReal` is even. -/
lemma hardyZReal_even (t : ℝ) : hardyZReal (-t) = hardyZReal t := by
  have h : (hardyZReal (-t) : ℂ) = (hardyZReal t : ℂ) := by
    rw [hardyZReal_eq_hardyZ, hardyZReal_eq_hardyZ, hardyZ_even]
  exact_mod_cast h

/-- `hardyZReal t = 0` iff `ζ(1/2 + it) = 0`. -/
lemma hardyZReal_zero_iff (t : ℝ) :
    hardyZReal t = 0 ↔ riemannZeta (1/2 + t * I) = 0 := by
  rw [← hardyZ_zero_iff t, ← hardyZReal_eq_hardyZ t, Complex.ofReal_eq_zero]

/-- `hardyZReal` is continuous. -/
lemma continuous_hardyZReal : Continuous hardyZReal :=
  Complex.continuous_re.comp continuous_hardyZ

end

section






/-!
# The sign test behind the first zero (hunt `hardy_first_zero`)

The reduction this hunt's Lean plan rests on, kernel-checked: a zero of `ζ` on
the critical line between `a` and `b` follows from two inequalities, and neither
of them asks for the value of the Riemann-Siegel phase.

* `hX`: `Re (ζ(1/2 + ia) · conj ζ(1/2 + ib)) < 0`, a statement about two values
  of `ζ` that an Euler-Maclaurin enclosure can decide;
* `hG`: `0 < Re (Γℝ(1/2 + ia) · conj Γℝ(1/2 + ib))`, which says only that the
  phase of `Γℝ` turns by less than a quarter turn between `a` and `b`.

Why that suffices: `hardyZ t = Λ(1/2 + it) / d(t)` with `d(t) > 0`
(`ZetaLean/HardyZ.lean`), and `Λ = ζ · Γℝ` off the poles, so
`Z(a) Z(b) d(a) d(b) = X G` with `X` and `G` the two products above. The left
side is real, so multiplying by `conj X` and taking real parts gives
`Z(a) Z(b) d(a) d(b) Re X = ‖X‖² Re G > 0`, hence `Z(a) Z(b) < 0`, and the
intermediate value theorem on the continuous real `hardyZReal` finishes.

Nothing here is numerical. The two hypotheses are the open work: `hX` needs an
evaluation of `ζ` with a proved error bound, `hG` a crude bound on the phase
of `Γ` (`RESULTS.md`, routes E and P).
-/

open Complex
open scoped ComplexConjugate

namespace HardyFirstZero

/-- The critical-line point `1/2 + it`. -/
noncomputable abbrev sOf (t : ℝ) : ℂ := 1 / 2 + t * I

lemma sOf_re (t : ℝ) : (sOf t).re = 1 / 2 := by simp [sOf]

lemma sOf_ne_zero (t : ℝ) : sOf t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [sOf_re, Complex.zero_re] at this
  norm_num at this

/-- `Λ(1/2 + it) = ζ(1/2 + it) · Γℝ(1/2 + it)`. -/
lemma completed_eq (t : ℝ) :
    completedRiemannZeta (sOf t) = riemannZeta (sOf t) * Gammaℝ (sOf t) := by
  have hre : 0 < (sOf t).re := by rw [sOf_re]; norm_num
  rw [riemannZeta_def_of_ne_zero (sOf_ne_zero t)]
  exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hre)).symm

/-- The positive real denominator of `hardyZ`. -/
noncomputable def den (t : ℝ) : ℝ := Real.pi ^ (-(1 / 4 : ℝ)) * ‖Gamma (1 / 4 + t / 2 * I)‖

lemma den_pos (t : ℝ) : 0 < den t := by
  unfold den
  refine mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (norm_pos_iff.mpr ?_)
  apply Gamma_ne_zero_of_re_pos
  simp

lemma hardyZ_eq (t : ℝ) : hardyZ t = completedRiemannZeta (sOf t) / ((den t : ℝ) : ℂ) := by
  unfold hardyZ den sOf
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_neg]

/-- `Z(a) Z(b) d(a) d(b) = (ζ_a conj ζ_b) (Γℝ_a conj Γℝ_b)`, as complex numbers. -/
lemma hardyZReal_mul (a b : ℝ) :
    ((hardyZReal a * hardyZReal b : ℝ) : ℂ) * ((den a * den b : ℝ) : ℂ)
      = (riemannZeta (sOf a) * conj (riemannZeta (sOf b)))
        * (Gammaℝ (sOf a) * conj (Gammaℝ (sOf b))) := by
  have hb : ((hardyZReal b : ℝ) : ℂ) = conj (hardyZ b) := by
    rw [← hardyZReal_eq_hardyZ b, Complex.conj_ofReal]
  have hda : ((den a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (den_pos a).ne'
  have hdb : ((den b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (den_pos b).ne'
  rw [Complex.ofReal_mul, Complex.ofReal_mul, hb, hardyZReal_eq_hardyZ a, hardyZ_eq a,
    hardyZ_eq b, map_div₀, Complex.conj_ofReal, completed_eq a, completed_eq b, map_mul]
  field_simp

/-- The algebraic core: a real `P` with `P d = X G`, `d > 0`, `Re X < 0` and
`Re G > 0` is negative. -/
lemma neg_of_mul_eq {P d : ℝ} {X G : ℂ} (hd : 0 < d) (h : (P : ℂ) * (d : ℂ) = X * G)
    (hX : X.re < 0) (hG : 0 < G.re) : P < 0 := by
  have h2 : (P : ℂ) * (d : ℂ) * conj X = ((‖X‖ ^ 2 : ℝ) : ℂ) * G := by
    rw [h, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  have h3 := congrArg Complex.re h2
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, zero_mul, mul_zero, add_zero, sub_zero] at h3
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hX
    exact lt_irrefl 0 hX
  have hn : 0 < ‖X‖ ^ 2 := by positivity
  have hrhs : 0 < ‖X‖ ^ 2 * G.re := mul_pos hn hG
  -- `P d Re X > 0` with `d > 0` and `Re X < 0` forces `P < 0`
  by_contra hP
  replace hP := not_lt.mp hP
  have : P * d * X.re ≤ 0 := by
    have hPd : 0 ≤ P * d := mul_nonneg hP hd.le
    exact mul_nonpos_of_nonneg_of_nonpos hPd hX.le
  linarith

/-- **The sign test.** Two inequalities, one about `ζ` and one about `Γℝ`,
give a zero of `ζ` on the critical line strictly between `a` and `b`. -/
theorem exists_zero_of_sign_data {a b : ℝ} (hab : a < b)
    (hX : (riemannZeta (sOf a) * conj (riemannZeta (sOf b))).re < 0)
    (hG : 0 < (Gammaℝ (sOf a) * conj (Gammaℝ (sOf b))).re) :
    ∃ t ∈ Set.Ioo a b, riemannZeta (1 / 2 + t * I) = 0 := by
  have hP : hardyZReal a * hardyZReal b < 0 :=
    neg_of_mul_eq (mul_pos (den_pos a) (den_pos b)) (hardyZReal_mul a b) hX hG
  have hc : ContinuousOn hardyZReal (Set.Icc a b) := continuous_hardyZReal.continuousOn
  rcases mul_neg_iff.mp hP with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo' hab.le hc ⟨hb, ha⟩
    exact ⟨t, ht, (hardyZReal_zero_iff t).mp h0⟩
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo hab.le hc ⟨ha, hb⟩
    exact ⟨t, ht, (hardyZReal_zero_iff t).mp h0⟩

end HardyFirstZero

end

section









/-!
# The phase of `Γℝ` turns slowly (hunt `hardy_first_zero`, route P)

`Spine.lean` reduces the first zero to two inequalities. This file proves the one
about `Γ`, for any `0 < a < b` whose gap is small enough, with no evaluation of
`Γ` anywhere:

    0 < Re (Γℝ(1/2 + ia) · conj Γℝ(1/2 + ib)).

**The route.** Write `z = 1/4 + ia/2`, `w = 1/4 - ib/2`, `δ = (b - a)/2`,
`K = ab/4` and `c_j = j + 1/4`. Up to the positive factor `π^{-1/2}`, the
product is `V = π^{iδ} Γ(z) Γ(w)`, and Euler's limit (`Complex.GammaSeq_tendsto_Gamma`)
gives `V = lim V_n` with `V_n = π^{iδ} GammaSeq z n · GammaSeq w n`. Each `V_n` is
explicit: `(z + j)(w + j) = (c_j² + K) - i δ c_j`, so

    V_n = R_n · exp(i φ_n),   φ_n = δ log π - δ log n + Σ_{j ≤ n} arctan(δ c_j / (c_j² + K)),

with `R_n > 0`. Elementary bounds (`arctan x ≤ x`, `arctan x ≥ x - x³`, the
harmonic-number bounds of `Mathlib.NumberTheory.Harmonic.Bounds`, `Σ 1/j² ≤ 2`)
confine every `φ_n`, `n ≥ 1`, to `[-(δ(1 + 2K) + 66 δ³), δ(π + 4)]`, so
`Re V_n ≥ cos L · ‖V_n‖` with `L < π/2`, and the inequality survives the limit.

The window is crude on purpose: at `a = 14.13`, `b = 14.14` the true phase
increment is `-0.00405` while the window is `[-0.5045, 0.0357]`. Nothing here
needs the digamma function or Stirling's formula.
-/

open Complex Finset Filter
open scoped ComplexConjugate Topology

namespace HardyFirstZero

/-! ### One factor in polar form -/

/-- `A - iB = √(A² + B²) · exp(-i · arctan(B/A))` for `A > 0`. -/
lemma polar_of_re_pos {A B : ℝ} (hA : 0 < A) :
    ((A : ℂ) - (B : ℂ) * I)
      = ((Real.sqrt (A ^ 2 + B ^ 2) : ℝ) : ℂ) * exp (-(Real.arctan (B / A) : ℂ) * I) := by
  set θ := Real.arctan (B / A) with hθ
  have hsq : Real.sqrt (A ^ 2 + B ^ 2) = A * Real.sqrt (1 + (B / A) ^ 2) := by
    rw [show A ^ 2 + B ^ 2 = A ^ 2 * (1 + (B / A) ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le]
  have hs1 : 0 < Real.sqrt (1 + (B / A) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos θ = 1 / Real.sqrt (1 + (B / A) ^ 2) := Real.cos_arctan _
  have hsin : Real.sin θ = B / A / Real.sqrt (1 + (B / A) ^ 2) := Real.sin_arctan _
  have hexp : exp (-(θ : ℂ) * I) = ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * I := by
    rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp, hcos, hsin, hsq]
  apply Complex.ext <;> simp <;> field_simp

/-! ### The data of the partial products -/

/-- `δ = (b - a)/2`. -/
noncomputable def dl (a b : ℝ) : ℝ := (b - a) / 2

/-- `c_j = j + 1/4`. -/
noncomputable def cj (j : ℕ) : ℝ := j + 1 / 4

/-- `A_j = c_j² + ab/4`, the real part of `(z + j)(w + j)`. -/
noncomputable def Aj (a b : ℝ) (j : ℕ) : ℝ := cj j ^ 2 + a * b / 4

/-- The phase contributed by the `j`-th factor. -/
noncomputable def psi (a b : ℝ) (j : ℕ) : ℝ := Real.arctan (dl a b * cj j / Aj a b j)

/-- The modulus of the `j`-th factor. -/
noncomputable def rj (a b : ℝ) (j : ℕ) : ℝ := Real.sqrt (Aj a b j ^ 2 + (dl a b * cj j) ^ 2)

/-- The partial phase `φ_n = δ log π - δ log n + Σ_{j ≤ n} ψ_j`. -/
noncomputable def phi (a b : ℝ) (n : ℕ) : ℝ :=
  dl a b * Real.log Real.pi - dl a b * Real.log n + ∑ j ∈ range (n + 1), psi a b j

/-- `z = 1/4 + ia/2`, half of `1/2 + ia`. -/
noncomputable def zA (a : ℝ) : ℂ := 1 / 4 + ((a / 2 : ℝ) : ℂ) * I

/-- `w = 1/4 - ib/2`, the conjugate of half of `1/2 + ib`. -/
noncomputable def wB (b : ℝ) : ℂ := 1 / 4 - ((b / 2 : ℝ) : ℂ) * I

/-- The constant `π^{-1/2 + iδ}`, written as an exponential. -/
noncomputable def cpi (a b : ℝ) : ℂ :=
  exp ((Real.log Real.pi : ℂ) * (-(1 / 2) + (dl a b : ℂ) * I))

lemma cj_pos (j : ℕ) : 0 < cj j := by unfold cj; positivity

lemma Aj_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) : 0 < Aj a b j := by
  unfold Aj; have := cj_pos j; positivity

lemma zA_re (a : ℝ) : (zA a).re = 1 / 4 := by simp [zA]

lemma wB_re (b : ℝ) : (wB b).re = 1 / 4 := by simp [wB]

/-- `(z + j)(w + j) = A_j - i δ c_j`. -/
lemma factor_eq (a b : ℝ) (j : ℕ) :
    (zA a + j) * (wB b + j) = (Aj a b j : ℂ) - ((dl a b * cj j : ℝ) : ℂ) * I := by
  unfold zA wB Aj dl cj
  push_cast
  linear_combination (-(a : ℂ) * b / 4) * Complex.I_sq

/-- Each factor in polar form. -/
lemma factor_polar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    (zA a + j) * (wB b + j) = (rj a b j : ℂ) * exp (-(psi a b j : ℂ) * I) := by
  rw [factor_eq]
  exact polar_of_re_pos (Aj_pos ha hb j)

/-- The product of the factors in polar form. -/
lemma prod_polar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (∏ j ∈ range (n + 1), (zA a + j)) * (∏ j ∈ range (n + 1), (wB b + j))
      = ((∏ j ∈ range (n + 1), rj a b j : ℝ) : ℂ)
        * exp (-(((∑ j ∈ range (n + 1), psi a b j : ℝ)) : ℂ) * I) := by
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun j _ => factor_polar ha hb j),
    Finset.prod_mul_distrib, Complex.ofReal_prod]
  congr 1
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]

/-- `n^z n^w = exp(log n · (1/2 - iδ))` for `n ≥ 1`. -/
lemma cpow_pair {n : ℕ} (hn : n ≠ 0) (a b : ℝ) :
    (n : ℂ) ^ zA a * (n : ℂ) ^ wB b
      = exp ((Real.log n : ℂ) * (1 / 2 - (dl a b : ℂ) * I)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← cpow_add _ _ hn', cpow_def_of_ne_zero hn', ← Complex.natCast_log]
  congr 1
  unfold zA wB dl
  push_cast
  ring

/-- The partial product `V_n = π^{-1/2+iδ} GammaSeq z n · GammaSeq w n`. -/
noncomputable def Vn (a b : ℝ) (n : ℕ) : ℂ :=
  cpi a b * (GammaSeq (zA a) n * GammaSeq (wB b) n)

lemma factor_ne_zero_A (a : ℝ) (j : ℕ) : zA a + j ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [zA] at this
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma factor_ne_zero_B (b : ℝ) (j : ℕ) : wB b + j ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [wB] at this
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- **`V_n` in polar form**: a positive real times `exp(x + iφ_n)`. -/
lemma Vn_polar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : n ≠ 0) :
    Vn a b n = (((n.factorial : ℝ) ^ 2 / ∏ j ∈ range (n + 1), rj a b j : ℝ) : ℂ)
      * exp (((Real.log n - Real.log Real.pi) / 2 : ℝ) + (phi a b n : ℂ) * I) := by
  have hPA : (∏ j ∈ range (n + 1), (zA a + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne_zero_A a j
  have hPB : (∏ j ∈ range (n + 1), (wB b + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne_zero_B b j
  have hr : (((∏ j ∈ range (n + 1), rj a b j : ℝ)) : ℂ) ≠ 0 := by
    have hpp := prod_polar ha hb n
    intro h0
    rw [h0, zero_mul] at hpp
    exact mul_ne_zero hPA hPB hpp
  have hsplit : Vn a b n
      = cpi a b * ((n : ℂ) ^ zA a * (n : ℂ) ^ wB b) * ((n.factorial : ℂ) ^ 2)
        / ((∏ j ∈ range (n + 1), (zA a + j)) * (∏ j ∈ range (n + 1), (wB b + j))) := by
    unfold Vn GammaSeq
    field_simp
  rw [hsplit, cpow_pair hn, prod_polar ha hb n]
  have hE : ((((Real.log n - Real.log Real.pi) / 2 : ℝ) : ℂ) + (phi a b n : ℂ) * I)
      = (Real.log Real.pi : ℂ) * (-(1 / 2) + (dl a b : ℂ) * I)
        + ((Real.log n : ℂ) * (1 / 2 - (dl a b : ℂ) * I)
        + ((∑ j ∈ range (n + 1), psi a b j : ℝ) : ℂ) * I) := by
    unfold phi
    push_cast
    ring
  rw [hE, Complex.exp_add, Complex.exp_add, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  unfold cpi
  set X := exp ((Real.log Real.pi : ℂ) * (-(1 / 2) + (dl a b : ℂ) * I))
  set Y := exp ((Real.log n : ℂ) * (1 / 2 - (dl a b : ℂ) * I))
  set Θ : ℂ := ((∑ j ∈ range (n + 1), psi a b j : ℝ) : ℂ)
  set P : ℂ := ((∏ j ∈ range (n + 1), rj a b j : ℝ) : ℂ)
  have hinv : exp (Θ * I) = (exp (-Θ * I))⁻¹ := by
    rw [← Complex.exp_neg, neg_mul, neg_neg]
  have hne : exp (-Θ * I) ≠ 0 := Complex.exp_ne_zero _
  rw [hinv]
  field_simp

/-- `Re (R e^{x + iy}) = ‖R e^{x + iy}‖ cos y` for `R ≥ 0`. -/
lemma re_eq_norm_mul_cos {R : ℝ} (hR : 0 ≤ R) (x y : ℝ) :
    ((R : ℂ) * exp ((x : ℂ) + (y : ℂ) * I)).re
      = ‖(R : ℂ) * exp ((x : ℂ) + (y : ℂ) * I)‖ * Real.cos y := by
  rw [Complex.re_ofReal_mul, Complex.exp_re, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hR]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring

lemma Vn_re {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : n ≠ 0) :
    (Vn a b n).re = ‖Vn a b n‖ * Real.cos (phi a b n) := by
  have hR : 0 ≤ (n.factorial : ℝ) ^ 2 / ∏ j ∈ range (n + 1), rj a b j :=
    div_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)
  rw [Vn_polar ha hb hn]
  exact re_eq_norm_mul_cos hR _ _

/-! ### Elementary bounds on the partial phase -/

lemma arctan_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 ≤ Real.arctan x := by
  have h1 : Real.sin (Real.arctan x) ≤ Real.arctan x :=
    Real.sin_le (Real.arctan_nonneg.mpr hx)
  rw [Real.sin_arctan] at h1
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hs : Real.sqrt (1 + x ^ 2) ≤ 1 + x ^ 2 :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by nlinarith [sq_nonneg x]))
  have hspos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
  have h2 : x / (1 + x ^ 2) ≤ x / Real.sqrt (1 + x ^ 2) :=
    div_le_div_of_nonneg_left hx hspos hs
  have h3 : x - x ^ 3 ≤ x / (1 + x ^ 2) := by
    rw [le_div_iff₀ hpos]
    nlinarith [pow_nonneg hx 5, sq_nonneg x]
  linarith

/-- `x_j = δ c_j / A_j`, the argument of the `j`-th arctangent. -/
noncomputable def xj (a b : ℝ) (j : ℕ) : ℝ := dl a b * cj j / Aj a b j

lemma xj_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) : 0 ≤ xj a b j := by
  unfold xj dl
  have := Aj_pos ha (ha.trans hab) j
  have := cj_pos j
  have : 0 ≤ b - a := by linarith
  positivity

lemma xj_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) : xj a b j ≤ dl a b / cj j := by
  have hc := cj_pos j
  have hA := Aj_pos ha (ha.trans hab) j
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  unfold xj
  rw [div_le_div_iff₀ hA hc]
  have : cj j ^ 2 ≤ Aj a b j := by
    unfold Aj; have : 0 ≤ a * b := mul_nonneg ha (ha.trans hab); linarith
  nlinarith

/-- `x_j ≥ δ (1/c_j - K/c_j³)`. -/
lemma xj_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    dl a b * (1 / cj j - (a * b / 4) / cj j ^ 3) ≤ xj a b j := by
  have hc := cj_pos j
  have hA := Aj_pos ha (ha.trans hab) j
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have hK : 0 ≤ a * b / 4 := by have := mul_nonneg ha (ha.trans hab); linarith
  have hx : xj a b j = dl a b * (cj j / Aj a b j) := by unfold xj; ring
  rw [hx]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have hA' : Aj a b j = cj j ^ 2 + a * b / 4 := rfl
  have he : 1 / cj j - (a * b / 4) / cj j ^ 3 = (cj j ^ 2 - a * b / 4) / cj j ^ 3 := by
    field_simp
  rw [he, div_le_div_iff₀ (pow_pos hc 3) hA, hA']
  nlinarith [sq_nonneg (a * b / 4), pow_pos hc 4]

lemma psi_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) : psi a b j ≤ xj a b j :=
  by
    change Real.arctan (xj a b j) ≤ xj a b j
    simpa only [Real.tan_arctan] using Real.le_tan (Real.arctan_nonneg.mpr (xj_nonneg ha hab j)) (Real.arctan_lt_pi_div_two _)

lemma psi_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    xj a b j - xj a b j ^ 3 ≤ psi a b j :=
  arctan_ge_sub_cube (xj_nonneg ha hab j)

/-- `Σ_{j<n} 1/(j+1)² ≤ 2`, in the form the induction wants. -/
lemma sum_inv_sq_le_aux (n : ℕ) :
    ∑ j ∈ range (n + 1), 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2
        ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

lemma sum_inv_sq_le (n : ℕ) : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases n with _ | n
  · simp
  · have := sum_inv_sq_le_aux n
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- `Σ_{j ≤ n} 1/c_j ≤ 5 + log n`. -/
lemma sum_inv_cj_le (n : ℕ) : ∑ j ∈ range (n + 1), 1 / cj j ≤ 5 + Real.log n := by
  rw [Finset.sum_range_succ']
  have h0 : 1 / cj 0 = 4 := by unfold cj; norm_num
  have hterm : ∀ j ∈ range n, 1 / cj (j + 1) ≤ 1 / ((j : ℝ) + 1) := by
    intro j _
    unfold cj
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hH : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) = (harmonic n : ℝ) := by
    simp [harmonic]
  have := harmonic_le_one_add_log n
  have := Finset.sum_le_sum hterm
  rw [h0]
  linarith

/-- `Σ_{j ≤ n} 1/c_j³ ≤ 66`. -/
lemma sum_inv_cj_cube_le (n : ℕ) : ∑ j ∈ range (n + 1), 1 / cj j ^ 3 ≤ 66 := by
  rw [Finset.sum_range_succ']
  have h0 : 1 / cj 0 ^ 3 = 64 := by unfold cj; norm_num
  have hterm : ∀ j ∈ range n, 1 / cj (j + 1) ^ 3 ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
    intro j _
    unfold cj
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
    have h2 : (j : ℝ) + 1 ≤ (j : ℝ) + 1 + 1 / 4 := by linarith
    calc ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 1) ^ 3 := by
          nlinarith [pow_le_pow_right₀ h1 (show 2 ≤ 3 by norm_num)]
      _ ≤ ((j : ℝ) + 1 + 1 / 4) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
  have := Finset.sum_le_sum hterm
  have := sum_inv_sq_le n
  rw [h0]
  linarith

/-- `Σ_{j<n} 1/c_{j+1} ≥ log n - 1` for `n ≥ 1`. -/
lemma sum_inv_cj_succ_ge {n : ℕ} (hn : n ≠ 0) :
    Real.log n - 1 ≤ ∑ j ∈ range n, 1 / cj (j + 1) := by
  have hterm : ∀ j ∈ range n, 1 / ((j : ℝ) + 2) ≤ 1 / cj (j + 1) := by
    intro j _
    unfold cj
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hH : (harmonic (n + 1) : ℝ) = 1 + ∑ j ∈ range n, 1 / ((j : ℝ) + 2) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [Finset.sum_range_succ']
    push_cast
    rw [add_comm]
    congr 1
    · norm_num
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_div]
      ring_nf
  have hlog := log_add_one_le_harmonic (n + 1)
  have hmono : Real.log n ≤ Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have := Finset.sum_le_sum hterm
  push_cast at hlog hmono
  linarith

/-- **Upper end of the window**: `φ_n ≤ δ(log π + 5)`. -/
lemma phi_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    phi a b n ≤ dl a b * (Real.log Real.pi + 5) := by
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have h1 : ∑ j ∈ range (n + 1), psi a b j ≤ ∑ j ∈ range (n + 1), dl a b * (1 / cj j) :=
    Finset.sum_le_sum fun j _ =>
      (psi_le ha hab j).trans ((xj_le ha hab j).trans (by rw [mul_one_div]))
  rw [← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left (sum_inv_cj_le n) hd
  unfold phi
  nlinarith

/-- **Lower end of the window**: `φ_n ≥ δ(log π - 1 - 2K) - 66 δ³` for `n ≥ 1`. -/
lemma le_phi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ} (hn : n ≠ 0) :
    dl a b * (Real.log Real.pi - 1 - 2 * (a * b / 4)) - 66 * dl a b ^ 3 ≤ phi a b n := by
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have hK : 0 ≤ a * b / 4 := by have := mul_nonneg ha (ha.trans hab); linarith
  -- the arctangents against the linear terms, minus the cubes
  have h1 : ∑ j ∈ range (n + 1), (xj a b j - xj a b j ^ 3) ≤ ∑ j ∈ range (n + 1), psi a b j :=
    Finset.sum_le_sum fun j _ => psi_ge ha hab j
  rw [Finset.sum_sub_distrib] at h1
  -- the cubes
  have h2 : ∑ j ∈ range (n + 1), xj a b j ^ 3 ≤ dl a b ^ 3 * 66 := by
    have : ∀ j ∈ range (n + 1), xj a b j ^ 3 ≤ dl a b ^ 3 * (1 / cj j ^ 3) := by
      intro j _
      have hx := xj_le ha hab j
      have hx0 := xj_nonneg ha hab j
      calc xj a b j ^ 3 ≤ (dl a b / cj j) ^ 3 := pow_le_pow_left₀ hx0 hx 3
        _ = dl a b ^ 3 * (1 / cj j ^ 3) := by rw [div_pow]; ring
    calc ∑ j ∈ range (n + 1), xj a b j ^ 3
        ≤ ∑ j ∈ range (n + 1), dl a b ^ 3 * (1 / cj j ^ 3) := Finset.sum_le_sum this
      _ = dl a b ^ 3 * ∑ j ∈ range (n + 1), 1 / cj j ^ 3 := by rw [Finset.mul_sum]
      _ ≤ dl a b ^ 3 * 66 :=
          mul_le_mul_of_nonneg_left (sum_inv_cj_cube_le n) (pow_nonneg hd 3)
  -- the linear terms, dropping `j = 0`
  have h3 : ∑ j ∈ range n, xj a b (j + 1) ≤ ∑ j ∈ range (n + 1), xj a b j := by
    rw [Finset.sum_range_succ' (fun j => xj a b j)]
    linarith [xj_nonneg ha hab 0]
  have h4 : ∑ j ∈ range n, dl a b * (1 / cj (j + 1) - (a * b / 4) / cj (j + 1) ^ 3)
      ≤ ∑ j ∈ range n, xj a b (j + 1) :=
    Finset.sum_le_sum fun j _ => xj_ge ha hab (j + 1)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h4
  have h5 : ∑ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3 ≤ (a * b / 4) * 2 := by
    have : ∀ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3 ≤ (a * b / 4) * (1 / ((j : ℝ) + 1) ^ 2) := by
      intro j _
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ hK
      unfold cj
      push_cast
      apply one_div_le_one_div_of_le (by positivity)
      have h1' : (1 : ℝ) ≤ (j : ℝ) + 1 := by
        have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
      calc ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 1) ^ 3 := by
            nlinarith [pow_le_pow_right₀ h1' (show 2 ≤ 3 by norm_num)]
        _ ≤ ((j : ℝ) + 1 + 1 / 4) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc ∑ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3
        ≤ ∑ j ∈ range n, (a * b / 4) * (1 / ((j : ℝ) + 1) ^ 2) := Finset.sum_le_sum this
      _ = (a * b / 4) * ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (a * b / 4) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le n) hK
  have h6 := sum_inv_cj_succ_ge hn
  have h7 : dl a b * (Real.log n - 1 - (a * b / 4) * 2)
      ≤ dl a b * (∑ j ∈ range n, 1 / cj (j + 1) - ∑ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  unfold phi
  nlinarith

/-! ### From the partial products to `Γℝ` -/

lemma sOf_half (t : ℝ) : sOf t / 2 = zA t := by
  unfold sOf zA; push_cast; ring

lemma conj_sOf_half (t : ℝ) : conj (sOf t / 2) = wB t := by
  unfold sOf wB
  rw [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    map_div₀, map_one, map_ofNat]
  push_cast
  ring

/-- `Γℝ(1/2 + ia) · conj Γℝ(1/2 + ib) = π^{-1/2 + iδ} Γ(z) Γ(w)`. -/
lemma gammaR_prod (a b : ℝ) :
    Gammaℝ (sOf a) * conj (Gammaℝ (sOf b)) = cpi a b * (Gamma (zA a) * Gamma (wB b)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlog : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Complex.Gamma_conj, sOf_half, conj_sOf_half,
    cpow_def_of_ne_zero hpi, cpow_def_of_ne_zero hpi, hlog, ← Complex.exp_conj]
  have hc : exp ((Real.log Real.pi : ℂ) * (-sOf a / 2))
      * exp (conj ((Real.log Real.pi : ℂ) * (-sOf b / 2))) = cpi a b := by
    rw [← Complex.exp_add]
    unfold cpi
    congr 1
    rw [map_mul, Complex.conj_ofReal, map_div₀, map_neg, map_ofNat]
    unfold sOf dl
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
    push_cast
    ring
  rw [← hc]
  ring

lemma tendsto_Vn (a b : ℝ) :
    Tendsto (Vn a b) atTop (𝓝 (cpi a b * (Gamma (zA a) * Gamma (wB b)))) :=
  ((GammaSeq_tendsto_Gamma _).mul (GammaSeq_tendsto_Gamma _)).const_mul _

/-- **The phase lemma.** If the explicit window `[-L, L]` with `L < π/2` holds the
two ends of the partial-phase bounds, the product of the two `Γℝ` values has
positive real part. No value of `Γ` is used. -/
theorem gammaR_re_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {L : ℝ}
    (hL : L < Real.pi / 2)
    (hup : dl a b * (Real.log Real.pi + 5) ≤ L)
    (hlo : -L ≤ dl a b * (Real.log Real.pi - 1 - 2 * (a * b / 4)) - 66 * dl a b ^ 3) :
    0 < (Gammaℝ (sOf a) * conj (Gammaℝ (sOf b))).re := by
  rw [gammaR_prod]
  set V := cpi a b * (Gamma (zA a) * Gamma (wB b)) with hVdef
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hL0 : 0 ≤ L := le_trans (mul_nonneg hd (by linarith)) hup
  have hcosL : 0 < Real.cos L :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hL⟩
  have hev : ∀ᶠ n in atTop, Real.cos L * ‖Vn a b n‖ ≤ (Vn a b n).re := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : n ≠ 0 := by omega
    rw [Vn_re ha (ha.trans hab) hn0]
    have hphi : |phi a b n| ≤ L :=
      abs_le.mpr ⟨hlo.trans (le_phi ha hab hn0), (phi_le ha hab n).trans hup⟩
    have hcos : Real.cos L ≤ Real.cos (phi a b n) := by
      rw [← Real.cos_abs (phi a b n)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) hphi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hcos (norm_nonneg _)
  have hlim := tendsto_Vn a b
  have hre : Tendsto (fun n => (Vn a b n).re) atTop (𝓝 V.re) :=
    (Complex.continuous_re.tendsto _).comp hlim
  have hnorm : Tendsto (fun n => Real.cos L * ‖Vn a b n‖) atTop (𝓝 (Real.cos L * ‖V‖)) :=
    hlim.norm.const_mul _
  have hle : Real.cos L * ‖V‖ ≤ V.re := le_of_tendsto_of_tendsto hnorm hre hev
  have hV : V ≠ 0 := by
    refine mul_ne_zero (by unfold cpi; exact Complex.exp_ne_zero _) (mul_ne_zero ?_ ?_)
    · exact Gamma_ne_zero_of_re_pos (by rw [zA_re]; norm_num)
    · exact Gamma_ne_zero_of_re_pos (by rw [wB_re]; norm_num)
  have : 0 < Real.cos L * ‖V‖ := mul_pos hcosL (norm_pos_iff.mpr hV)
  linarith

/-- **The phase lemma at the planned endpoints** `a = 14.13`, `b = 14.14`, with
`L = 11/20`: the window is `[-0.5045, 0.0357]` against the true increment
`-0.00405` (`sizing.py`). -/
theorem gammaR_re_pos_first :
    0 < (Gammaℝ (sOf (1413 / 100)) * conj (Gammaℝ (sOf (707 / 50)))).re := by
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlogpi' : Real.log Real.pi ≤ Real.pi - 1 := Real.log_le_sub_one_of_pos Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  refine gammaR_re_pos (L := 11 / 20) (by norm_num) (by norm_num) (by linarith) ?_ ?_
  · unfold dl; nlinarith
  · unfold dl; nlinarith

/-- **The target, conditional on one inequality.** A zero of `ζ` on the critical line
with ordinate strictly between `14.13` and `14.14`, given only that
`ζ(1/2 + 14.13i) · conj ζ(1/2 + 14.14i)` has negative real part. That hypothesis is
the open work of the hunt (`RESULTS.md`, section 5); this theorem is not the target
until it is discharged. -/
theorem first_zero_on_line_of_zeta_product
    (hX : (riemannZeta (sOf (1413 / 100)) * conj (riemannZeta (sOf (707 / 50)))).re < 0) :
    ∃ t ∈ Set.Ioo (1413 / 100 : ℝ) (707 / 50), riemannZeta (1 / 2 + t * I) = 0 :=
  exists_zero_of_sign_data (by norm_num) hX gammaR_re_pos_first

end HardyFirstZero

end

section









/-!
# The corrected trapezoid rule with a fourth-derivative remainder (hunt `hardy_first_zero`)

Item 1 of `RESULTS.md` section 5, the domain-independent half of the order-4
Euler-Maclaurin representation the plan uses for `ζ` on the critical line:

    ∫_a^{a+1} g = (g(a) + g(a+1))/2 - (g'(a+1) - g'(a))/12 + ∫_a^{a+1} k g'''',
    0 ≤ k,  ∫_a^{a+1} k = 1/720,

with the quartic kernel `k(t) = (t-a)²(a+1-t)²/24`. One fundamental-theorem step
does all four integrations by parts at once: since `k'''' = 1`, the function
`k g''' - k' g'' + k'' g' - k''' g` has derivative `k g'''' - g`, and at both ends
`k = k' = 0`, `k'' = 1/12`, `k''' = ∓1/2`.

The lab's `ZetaLean/DHTailBound2.lean` proves the order-2 version
(`norm_trapezoid_sub_integral_le`); at `t = 14.13` the order-2 remainder needs 471
terms of the zeta partial sum where this one needs 15 (`sizing.py`).
-/

open intervalIntegral MeasureTheory Complex

namespace HardyFirstZero

/-- The quartic kernel on `[a, a+1]` and its first three derivatives. -/
noncomputable def kq (a t : ℝ) : ℝ := (t - a) ^ 2 * (a + 1 - t) ^ 2 / 24
noncomputable def kq1 (a t : ℝ) : ℝ := (t - a) * (a + 1 - t) * (2 * a + 1 - 2 * t) / 12
noncomputable def kq2 (a t : ℝ) : ℝ := (1 - 6 * (t - a) + 6 * (t - a) ^ 2) / 12
noncomputable def kq3 (a t : ℝ) : ℝ := (t - a) - 1 / 2

lemma hasDerivAt_kq (a t : ℝ) : HasDerivAt (kq a) (kq1 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h2 : HasDerivAt (fun x : ℝ => a + 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (a + 1)
  have h := ((h1.fun_pow 2).fun_mul (h2.fun_pow 2)).div_const 24
  unfold kq kq1
  convert h using 1 <;> first | rfl | (push_cast; ring)

lemma hasDerivAt_kq1 (a t : ℝ) : HasDerivAt (kq1 a) (kq2 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h2 : HasDerivAt (fun x : ℝ => a + 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (a + 1)
  have h3 : HasDerivAt (fun x : ℝ => 2 * a + 1 - 2 * x) (-(2 * 1)) t :=
    ((hasDerivAt_id' t).const_mul 2).const_sub (2 * a + 1)
  have h := ((h1.fun_mul h2).fun_mul h3).div_const 12
  unfold kq1 kq2
  convert h using 1 <;> first | rfl | ring

lemma hasDerivAt_kq2 (a t : ℝ) : HasDerivAt (kq2 a) (kq3 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h := (((h1.const_mul 6).const_sub 1).fun_add ((h1.fun_pow 2).const_mul 6)).div_const 12
  unfold kq2 kq3
  convert h using 1 <;> first | rfl | (push_cast; ring)

lemma hasDerivAt_kq3 (a t : ℝ) : HasDerivAt (kq3 a) 1 t :=
  ((hasDerivAt_id' t).sub_const a).sub_const (1 / 2 : ℝ)

lemma kq_nonneg (a t : ℝ) : 0 ≤ kq a t := by unfold kq; positivity

lemma integral_kq (a : ℝ) : ∫ t in a..a + 1, kq a t = 1 / 720 := by
  have hQ : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
      (fun t => ((t - a) ^ 3 / 3 - (t - a) ^ 4 / 2 + (t - a) ^ 5 / 5) / 24) (kq a t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
    have h := ((((h1.fun_pow 3).div_const 3).sub ((h1.fun_pow 4).div_const 2)).add
      ((h1.fun_pow 5).div_const 5)).div_const 24
    convert h using 1 <;> first | rfl | (dsimp [kq]; ring)
  rw [integral_eq_sub_of_hasDerivAt hQ
    ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kq a t).continuousAt).intervalIntegrable _ _)]
  norm_num

/-- **The corrected trapezoid rule.** For a `C⁴` function on `[a, a+1]` whose fourth
derivative is bounded by `M`, the endpoint average corrected by the first
Bernoulli term misses the integral by at most `M/720`. -/
theorem corrected_trapezoid {g g1 g2 g3 g4 : ℝ → ℂ} {a M : ℝ}
    (h0 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g (g1 t) t)
    (h1 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g1 (g2 t) t)
    (h2 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g2 (g3 t) t)
    (h3 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g3 (g4 t) t)
    (hc : ContinuousOn g4 (Set.uIcc a (a + 1)))
    (hM : ∀ t ∈ Set.Icc a (a + 1), ‖g4 t‖ ≤ M) :
    ‖(∫ t in a..a + 1, g t) - ((g a + g (a + 1)) / 2 - (g1 (a + 1) - g1 a) / 12)‖
      ≤ M / 720 := by
  have hab : a ≤ a + 1 := by linarith
  have hcg : ContinuousOn g (Set.uIcc a (a + 1)) := fun t ht =>
    (h0 t ht).continuousAt.continuousWithinAt
  have hck : Continuous fun t => ((kq a t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kq a t).continuousAt)
  -- the one fundamental-theorem step
  have hF : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
      (fun t => ((kq a t : ℝ) : ℂ) * g3 t - ((kq1 a t : ℝ) : ℂ) * g2 t
        + ((kq2 a t : ℝ) : ℂ) * g1 t - ((kq3 a t : ℝ) : ℂ) * g t)
      (((kq a t : ℝ) : ℂ) * g4 t - g t) t := by
    intro t ht
    have e0 := (hasDerivAt_kq a t).ofReal_comp.mul (h3 t ht)
    have e1 := (hasDerivAt_kq1 a t).ofReal_comp.mul (h2 t ht)
    have e2 := (hasDerivAt_kq2 a t).ofReal_comp.mul (h1 t ht)
    have e3 := (hasDerivAt_kq3 a t).ofReal_comp.mul (h0 t ht)
    convert ((e0.sub e1).add e2).sub e3 using 1 <;> first | rfl | (push_cast; ring)
  have hint : IntervalIntegrable (fun t => ((kq a t : ℝ) : ℂ) * g4 t - g t) volume a (a + 1) :=
    ((hck.continuousOn.mul hc).sub hcg).intervalIntegrable
  have hftc := integral_eq_sub_of_hasDerivAt hF hint
  have hkg : IntervalIntegrable (fun t => ((kq a t : ℝ) : ℂ) * g4 t) volume a (a + 1) :=
    (hck.continuousOn.mul hc).intervalIntegrable
  rw [integral_sub hkg hcg.intervalIntegrable] at hftc
  have hend : ((kq a (a + 1) : ℝ) : ℂ) = 0 ∧ ((kq1 a (a + 1) : ℝ) : ℂ) = 0
      ∧ ((kq2 a (a + 1) : ℝ) : ℂ) = 1 / 12 ∧ ((kq3 a (a + 1) : ℝ) : ℂ) = 1 / 2
      ∧ ((kq a a : ℝ) : ℂ) = 0 ∧ ((kq1 a a : ℝ) : ℂ) = 0
      ∧ ((kq2 a a : ℝ) : ℂ) = 1 / 12 ∧ ((kq3 a a : ℝ) : ℂ) = -1 / 2 := by
    simp only [kq, kq1, kq2, kq3]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hend
  simp only [e1, e2, e3, e4, e5, e6, e7, e8] at hftc
  have hkey : (∫ t in a..a + 1, g t) - ((g a + g (a + 1)) / 2 - (g1 (a + 1) - g1 a) / 12)
      = ∫ t in a..a + 1, ((kq a t : ℝ) : ℂ) * g4 t := by
    linear_combination (-1 : ℂ) * hftc
  rw [hkey]
  calc ‖∫ t in a..a + 1, ((kq a t : ℝ) : ℂ) * g4 t‖
      ≤ ∫ t in a..a + 1, ‖((kq a t : ℝ) : ℂ) * g4 t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..a + 1, kq a t * M := by
        refine intervalIntegral.integral_mono_on hab hkg.norm ?_ fun t ht => ?_
        · exact ((continuous_iff_continuousAt.mpr fun t =>
            (hasDerivAt_kq a t).continuousAt).mul continuous_const).intervalIntegrable _ _
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kq_nonneg a t)]
          exact mul_le_mul_of_nonneg_left (hM t ht) (kq_nonneg a t)
    _ = M / 720 := by
        rw [intervalIntegral.integral_mul_const, integral_kq]
        ring

/-! ### The zeta block -/

/-- The order-4 block on `[x, x+1]`: the integral of `t^{-s}` minus its corrected
trapezoid, in closed form. -/
noncomputable def eBlock (s : ℂ) (x : ℝ) : ℂ :=
  (((x + 1 : ℝ) : ℂ) ^ (1 - s) - ((x : ℝ) : ℂ) ^ (1 - s)) / (1 - s)
    - (((x : ℝ) : ℂ) ^ (-s) + ((x + 1 : ℝ) : ℂ) ^ (-s)) / 2
    - s / 12 * (((x + 1 : ℝ) : ℂ) ^ (-s - 1) - ((x : ℝ) : ℂ) ^ (-s - 1))

/-- `P(s) = s(s+1)(s+2)(s+3)`, the constant of the fourth derivative of `t^{-s}`. -/
noncomputable def P4 (s : ℂ) : ℂ := s * (s + 1) * (s + 2) * (s + 3)

private lemma ne_zero_of_re_neg {r : ℂ} (h : r.re < 0) : r ≠ 0 := by
  rintro rfl; simp at h

/-- **The block bound**: `‖e(s, x)‖ ≤ ‖P(s)‖ x^{-σ-4} / 720` for `x ≥ 1`, `Re s > 0`, `s ≠ 1`. -/
theorem norm_eBlock_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖eBlock s x‖ ≤ ‖P4 s‖ * x ^ (-s.re - 4) / 720 := by
  have hx0 : 0 < x := by linarith
  have hpos : ∀ t ∈ Set.uIcc x (x + 1), 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    linarith [ht.1]
  have r0 : (-s : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r1 : (-s - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r2 : (-s - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r3 : (-s - 1 - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  set g1 : ℝ → ℂ := fun t => -s * (t : ℂ) ^ (-s - 1)
  set g2 : ℝ → ℂ := fun t => -s * (-s - 1) * (t : ℂ) ^ (-s - 1 - 1)
  set g3 : ℝ → ℂ := fun t => -s * (-s - 1) * (-s - 1 - 1) * (t : ℂ) ^ (-s - 1 - 1 - 1)
  set g4 : ℝ → ℂ := fun t =>
    -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) * (t : ℂ) ^ (-s - 1 - 1 - 1 - 1)
  have d0 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g (g1 t) t := fun t ht =>
    hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r0
  have d1 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g1 (g2 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r1).const_mul (-s)
    convert this using 1 <;> first | rfl | (dsimp [g2]; ring)
  have d2 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g2 (g3 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r2).const_mul (-s * (-s - 1))
    convert this using 1 <;> first | rfl | (dsimp [g3]; ring)
  have d3 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g3 (g4 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r3).const_mul
      (-s * (-s - 1) * (-s - 1 - 1))
    convert this using 1 <;> first | rfl | (dsimp [g4]; ring)
  have r4 : (-s - 1 - 1 - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have hc4 : ContinuousOn g4 (Set.uIcc x (x + 1)) := fun t ht =>
    ((hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r4).continuousAt.const_mul
      _).continuousWithinAt
  have hM : ∀ t ∈ Set.Icc x (x + 1), ‖g4 t‖ ≤ ‖P4 s‖ * x ^ (-s.re - 4) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [g4]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hP : ‖-s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1)‖ = ‖P4 s‖ := by
      rw [show -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) = P4 s by unfold P4; ring]
    rw [hP]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hre : (-s - 1 - 1 - 1 - 1).re = -s.re - 4 := by simp; ring
    rw [hre]
    exact Real.rpow_le_rpow_of_nonpos hx0 ht.1 (by linarith)
  have hT := corrected_trapezoid d0 d1 d2 d3 hc4 hM
  -- the integral in closed form
  have h0 : (0 : ℝ) ∉ Set.uIcc x (x + 1) := fun h => (lt_irrefl 0) (hpos 0 h)
  have hI : ∫ t in x..x + 1, g t
      = ((((x + 1 : ℝ) : ℂ) ^ (-s + 1) - ((x : ℝ) : ℂ) ^ (-s + 1)) / (-s + 1)) := by
    simp only [g]
    rw [integral_cpow (Or.inr ⟨fun h => hs1 (by linear_combination -h), h0⟩)]
  have hE : eBlock s x
      = (∫ t in x..x + 1, g t) - ((g x + g (x + 1)) / 2 - (g1 (x + 1) - g1 x) / 12) := by
    rw [hI]
    simp only [eBlock, g, g1]
    rw [show (-s + 1 : ℂ) = 1 - s by ring]
    push_cast
    ring
  rw [hE]
  calc _ ≤ ‖P4 s‖ * x ^ (-s.re - 4) / 720 := hT
    _ = _ := rfl

/-! ### The representation where everything converges: `Re s > 2` -/

/-- The block at a natural point, written with natural-number casts. -/
lemma eBlock_nat (s : ℂ) (n : ℕ) :
    eBlock s (n : ℝ)
      = (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s)
        - ((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) / 2
        - s / 12 * (((n + 1 : ℕ) : ℂ) ^ (-s - 1) - (n : ℂ) ^ (-s - 1)) := by
  simp only [eBlock]
  push_cast
  ring

/-- The shifted Dirichlet series `Σ_k (k + N)^{-w}`, for `Re w > 1`. -/
lemma hasSum_shift {w : ℂ} (hw : 1 < w.re) (N : ℕ) :
    HasSum (fun k : ℕ => ((k + N : ℕ) : ℂ) ^ (-w))
      (riemannZeta w - ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w)) := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ w) := Complex.summable_one_div_nat_cpow.mpr hw
  have h : HasSum (fun n : ℕ => (n : ℂ) ^ (-w)) (riemannZeta w) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hw]
    convert hsum.hasSum using 1
    funext n; rw [Complex.cpow_neg, one_div]
  exact (hasSum_nat_add_iff' N).mpr h

/-- The same series with one more shift. -/
lemma hasSum_shift_succ {w : ℂ} (hw : 1 < w.re) (N : ℕ) :
    HasSum (fun k : ℕ => ((k + 1 + N : ℕ) : ℂ) ^ (-w))
      (riemannZeta w - ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w) - (N : ℂ) ^ (-w)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_shift hw N)
  simpa [Finset.sum_range_one, add_comm, add_left_comm, add_assoc] using h

/-- **The order-4 representation on `Re s > 2`**, by absolute convergence. -/
theorem zeta_em4_of_two_lt {s : ℂ} (hs : 2 < s.re) (N : ℕ) :
    riemannZeta s
      = ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
        - ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ) := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hA := hasSum_shift (w := s) (by linarith) N
  have hA1 := hasSum_shift_succ (w := s) (by linarith) N
  have hC := hasSum_shift (w := s - 1) (by simp; linarith) N
  have hC1 := hasSum_shift_succ (w := s - 1) (by simp; linarith) N
  have hD := hasSum_shift (w := s + 1) (by simp; linarith) N
  have hD1 := hasSum_shift_succ (w := s + 1) (by simp; linarith) N
  have hE := (((hC1.sub hC).div_const (1 - s)).sub ((hA.add hA1).div_const 2)).sub
    ((hD1.sub hD).mul_left (s / 12))
  have hfun : (fun k : ℕ => eBlock s ((k + N : ℕ) : ℝ))
      = fun k : ℕ =>
        (((k + 1 + N : ℕ) : ℂ) ^ (-(s - 1)) - ((k + N : ℕ) : ℂ) ^ (-(s - 1))) / (1 - s)
        - (((k + N : ℕ) : ℂ) ^ (-s) + ((k + 1 + N : ℕ) : ℂ) ^ (-s)) / 2
        - s / 12 * (((k + 1 + N : ℕ) : ℂ) ^ (-(s + 1)) - ((k + N : ℕ) : ℂ) ^ (-(s + 1))) := by
    funext k
    rw [eBlock_nat]
    have e1 : (k + N + 1 : ℕ) = k + 1 + N := by omega
    rw [e1, show (-(s - 1) : ℂ) = 1 - s by ring, show (-(s + 1) : ℂ) = -s - 1 by ring]
  rw [← hfun] at hE
  rw [hE.tsum_eq]
  rw [show (-(s - 1) : ℂ) = 1 - s by ring, show (-(s + 1) : ℂ) = -s - 1 by ring]
  field_simp
  ring

/-! ### Continuation to the quarter plane `Re s > 0, Im s > 0` -/

/-- The right side of the representation, as a function of `s`. -/
noncomputable def emRHS (N : ℕ) (s : ℂ) : ℂ :=
  ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
    + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
    - ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)

/-- The open quarter plane; it contains the critical line above the axis and
avoids the pole at `1`. -/
def QP : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}

lemma isOpen_QP : IsOpen QP :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

lemma convex_QP : Convex ℝ QP := by
  have hre : IsLinearMap ℝ (fun z : ℂ => z.re) :=
    ⟨fun x y => Complex.add_re x y, fun c x => by simp [Complex.real_smul, Complex.mul_re]⟩
  have him : IsLinearMap ℝ (fun z : ℂ => z.im) :=
    ⟨fun x y => Complex.add_im x y, fun c x => by simp [Complex.real_smul, Complex.mul_im]⟩
  exact (convex_halfSpace_gt hre 0).inter (convex_halfSpace_gt him 0)

lemma ne_one_of_QP {z : ℂ} (hz : z ∈ QP) : z ≠ 1 := by
  rintro rfl; simp [QP] at hz

lemma differentiableAt_eBlock {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w => eBlock w x) s := by
  have hb0 : ((x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hb1 : ((x + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hl : DifferentiableAt ℂ (fun w : ℂ => 1 - w) s :=
    (differentiableAt_const _).sub differentiableAt_id
  have hn : DifferentiableAt ℂ (fun w : ℂ => -w) s := differentiableAt_id.neg
  have hn1 : DifferentiableAt ℂ (fun w : ℂ => -w - 1) s := hn.sub (differentiableAt_const _)
  unfold eBlock
  refine (((hl.const_cpow (Or.inl hb1)).sub (hl.const_cpow (Or.inl hb0))).div hl
    (sub_ne_zero.mpr (Ne.symm hs))).sub
    (((hn.const_cpow (Or.inl hb0)).add (hn.const_cpow (Or.inl hb1))).div_const 2) |>.sub
    ((differentiableAt_id.div_const 12).mul
      ((hn1.const_cpow (Or.inl hb1)).sub (hn1.const_cpow (Or.inl hb0))))

private lemma summable_shift_rpow {p : ℝ} (hp : 1 < p) (N : ℕ) :
    Summable (fun k : ℕ => (((k + N : ℕ) : ℝ)) ^ (-p)) := by
  have hbase : Summable (fun k : ℕ => ((k : ℝ)) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ)) ^ (-p)) N).mpr hbase |>.congr
    fun k => by push_cast; ring_nf

lemma differentiableOn_tail {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (fun s => ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)) QP := by
  intro s₀ hs₀
  obtain ⟨hre0, him0⟩ := hs₀
  set δ : ℝ := min s₀.re s₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδre : δ ≤ s₀.re / 2 := by rw [hδ]; linarith [min_le_left s₀.re s₀.im]
  have hδim : δ ≤ s₀.im / 2 := by rw [hδ]; linarith [min_le_right s₀.re s₀.im]
  have hball : ∀ w ∈ Metric.ball s₀ δ, s₀.re / 2 ≤ w.re ∧ 0 < w.im ∧ ‖w‖ ≤ ‖s₀‖ + δ := by
    intro w hw
    have hd : ‖w - s₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - s₀)
    have h2 := Complex.abs_im_le_norm (w - s₀)
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    refine ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).1], ?_⟩
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + δ := by linarith
  set R : ℝ := ‖s₀‖ + δ + 3 with hR
  have hsub : Metric.ball s₀ δ ⊆ QP := fun w hw => by
    obtain ⟨h1, h2, -⟩ := hball w hw
    exact ⟨by linarith, h2⟩
  have hu : Summable (fun k : ℕ => R ^ 4 * (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) / 720) :=
    ((summable_shift_rpow (p := s₀.re / 2 + 4) (by linarith) N).mul_left (R ^ 4)).div_const 720
  have hF_le : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball s₀ δ →
      ‖eBlock w ((k + N : ℕ) : ℝ)‖ ≤ R ^ 4 * (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) / 720 := by
    intro k w hw
    obtain ⟨h1, h2, h3⟩ := hball w hw
    have hx1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by
      have : 1 ≤ k + N := by omega
      exact_mod_cast this
    refine (norm_eBlock_le (by linarith) (ne_one_of_QP (hsub hw)) hx1).trans ?_
    have hP : ‖P4 w‖ ≤ R ^ 4 := by
      unfold P4
      have e1 : ‖w + 1‖ ≤ R := by
        calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e2 : ‖w + 2‖ ≤ R := by
        calc ‖w + 2‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e3 : ‖w + 3‖ ≤ R := by
        calc ‖w + 3‖ ≤ ‖w‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e0 : ‖w‖ ≤ R := by linarith
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖w‖ * ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ ≤ R * R * R * R := by gcongr
        _ = R ^ 4 := by ring
    have hpow : (((k + N : ℕ) : ℝ)) ^ (-w.re - 4) ≤ (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hnn : 0 ≤ (((k + N : ℕ) : ℝ)) ^ (-w.re - 4) := Real.rpow_nonneg (by linarith) _
    have := mul_le_mul hP hpow hnn (by positivity)
    linarith
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (fun w => eBlock w ((k + N : ℕ) : ℝ)) (Metric.ball s₀ δ) :=
    fun k w hw => (differentiableAt_eBlock (by
      have : 1 ≤ k + N := by omega
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this))
      (ne_one_of_QP (hsub hw))).differentiableWithinAt
  have hD := differentiableOn_tsum_of_summable_norm hu hdiff Metric.isOpen_ball hF_le
  exact (hD.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0))).differentiableWithinAt

lemma differentiableOn_emRHS {N : ℕ} (hN : 1 ≤ N) : DifferentiableOn ℂ (emRHS N) QP := by
  intro s hs
  have hs0 : s ≠ 0 := by rintro rfl; simp [QP] at hs
  have hs1 := ne_one_of_QP hs
  have hn : DifferentiableAt ℂ (fun w : ℂ => -w) s := differentiableAt_id.neg
  have hsum : DifferentiableAt ℂ (fun w => ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w)) s :=
    DifferentiableAt.fun_sum fun i _ => hn.const_cpow (Or.inr (neg_ne_zero.mpr hs0))
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (1 - w) / (w - 1)) s :=
    (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hNne)).div
      (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hs1)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (-w) / 2) s :=
    (hn.const_cpow (Or.inl hNne)).div_const 2
  have h4 : DifferentiableAt ℂ (fun w : ℂ => w / 12 * (N : ℂ) ^ (-w - 1)) s :=
    (differentiableAt_id.div_const 12).mul
      ((hn.sub (differentiableAt_const _)).const_cpow (Or.inl hNne))
  have h5 : DifferentiableAt ℂ (fun s => ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)) s :=
    (differentiableOn_tail hN).differentiableAt (isOpen_QP.mem_nhds hs)
  exact ((((hsum.add h2).add h3).add h4).sub h5).differentiableWithinAt

/-- **The order-4 representation on the quarter plane**, by the identity theorem. -/
theorem zeta_em4 {s : ℂ} (hs : s ∈ QP) {N : ℕ} (hN : 1 ≤ N) : riemannZeta s = emRHS N s := by
  have hzd : DifferentiableOn ℂ riemannZeta QP := fun z hz =>
    (differentiableAt_riemannZeta (ne_one_of_QP hz)).differentiableWithinAt
  have hz : AnalyticOnNhd ℂ riemannZeta QP := hzd.analyticOnNhd isOpen_QP
  have he : AnalyticOnNhd ℂ (emRHS N) QP := (differentiableOn_emRHS hN).analyticOnNhd isOpen_QP
  have hmem : (3 + I : ℂ) ∈ QP := by simp [QP]
  have hev : riemannZeta =ᶠ[nhds (3 + I : ℂ)] emRHS N := by
    have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (by simp; norm_num)) fun z hz => ?_
    exact zeta_em4_of_two_lt hz N
  exact hz.eqOn_of_preconnected_of_eventuallyEq he convex_QP.isPreconnected hmem hev hs

/-! ### The tail, by the integral test -/

theorem norm_tail_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 2 ≤ N) :
    ‖∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
  set p : ℝ := s.re + 4 with hp
  have hsumb : Summable (fun k : ℕ => (((k + N : ℕ) : ℝ)) ^ (-p)) :=
    summable_shift_rpow (by linarith) N
  have hb : ∀ k : ℕ, ‖eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720 := by
    intro k
    have hx1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N)
    have := norm_eBlock_le hs hs1 hx1
    rwa [show -s.re - 4 = -p by rw [hp]; ring] at this
  have hg : Summable (fun k : ℕ => ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720) :=
    (hsumb.mul_left _).div_const _
  have hnorm : Summable (fun k : ℕ => ‖eBlock s ((k + N : ℕ) : ℝ)‖) :=
    hg.of_nonneg_of_le (fun k => norm_nonneg _) hb
  have hKR : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-p)) (Set.Ici ((N - 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hKR hx) hxy (by linarith)
  have hintg : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-p)) (Set.Ioi ((N - 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hKR
  have hnonneg : ∀ t ∈ Set.Ioi ((N - 1 : ℕ) : ℝ), 0 ≤ (fun t : ℝ => t ^ (-p)) t := fun t ht =>
    Real.rpow_nonneg (le_of_lt (lt_of_le_of_lt hKR.le ht)) _
  have htail := AntitoneOn.tsum_comp_add_le_integral (N - 1) hanti hintg hnonneg
  have hidx : ∀ n : ℕ, n + (N - 1) + 1 = n + N := fun n => by omega
  simp only [hidx] at htail
  have hint : ∫ t in Set.Ioi ((N - 1 : ℕ) : ℝ), t ^ (-p)
      = ((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hKR, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
      show -p + 1 = -(s.re + 3) by rw [hp]; ring, neg_div_neg_eq]
    congr 1
    ring_nf
  rw [hint] at htail
  calc ‖∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ∑' k : ℕ, ‖eBlock s ((k + N : ℕ) : ℝ)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720 := hnorm.tsum_le_tsum hb hg
    _ = ‖P4 s‖ * (∑' k : ℕ, (((k + N : ℕ) : ℝ)) ^ (-p)) / 720 := by
        rw [tsum_div_const, tsum_mul_left]
    _ ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
        gcongr

/-- **The order-4 Euler-Maclaurin remainder for zeta**, on the quarter plane:
for `Re s > 0`, `Im s > 0` and `N ≥ 2`,

    ‖ζ(s) - (Σ_{n<N} n^{-s} + N^{1-s}/(s-1) + N^{-s}/2 + s N^{-s-1}/12)‖
      ≤ ‖s(s+1)(s+2)(s+3)‖ (N-1)^{-σ-3} / (720 (σ+3)). -/
theorem zeta_em4_error {s : ℂ} (hs : s ∈ QP) {N : ℕ} (hN : 2 ≤ N) :
    ‖riemannZeta s - (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1))‖
      ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
  rw [zeta_em4 hs (N := N) (by omega)]
  have h : emRHS N s - (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1))
      = -∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ) := by
    unfold emRHS; ring
  rw [h, norm_neg]
  exact norm_tail_le hs.1 (ne_one_of_QP hs) hN

end HardyFirstZero

end

section






/-!
# Certified Interval Evaluation

Exact rational interval arithmetic with kernel-checked soundness. This is the
Lean analogue of `zeta/rigor.py`'s ball arithmetic: every operation returns an
interval **together with a proved containment lemma**, so a chain of
operations carries its enclosure by construction and nothing is ever silently
upgraded to a certificate.

Two layers:

* `Interval`: closed rational intervals `[lo, hi]` regarded as sets of reals
  via `Interval.contains`, with sound `exact` / `add` / `neg` / `sub` / `mul`.
* `ComplexInterval`: axis-aligned rational rectangles in `ℂ`, componentwise
  on `re` / `im`, with the complex product routed through the real layer via
  `Complex.mul_re` / `Complex.mul_im`.

The only genuinely mathematical step is interval multiplication: the product
of `a ∈ [xl, xu]` and `b ∈ [yl, yu]` is bounded by the four corner products,
in every sign configuration. That is `mul_corners_le` / `le_mul_corners`
below, proved once over `ℝ` and reused by both layers.

Supports Rung 3 Phase B (rigorous evaluation of Dirichlet partial sums for
the Davenport–Heilbronn certificate, `ZetaLean/DirichletEval.lean`).
-/

namespace ZetaLean

/-- Lower corner bound: if `a ∈ [xl, xu]` and `b ∈ [yl, yu]` then `a * b` is
at least the smallest of the four corner products. -/
theorem mul_corners_le {a b xl xu yl yu : ℝ}
    (hx1 : xl ≤ a) (hx2 : a ≤ xu) (hy1 : yl ≤ b) (hy2 : b ≤ yu) :
    min (min (xl * yl) (xl * yu)) (min (xu * yl) (xu * yu)) ≤ a * b := by
  rcases le_total 0 b with hb | hb
  · -- 0 ≤ b: a * b ≥ xl * b, and xl * b is over a corner of the xl row
    refine le_trans (le_trans (min_le_left _ _) ?_)
      (mul_le_mul_of_nonneg_right hx1 hb)
    rcases le_total 0 xl with h | h
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 h)
  · -- b ≤ 0: a * b ≥ xu * b, and xu * b is over a corner of the xu row
    refine le_trans (le_trans (min_le_right _ _) ?_)
      (mul_le_mul_of_nonpos_right hx2 hb)
    rcases le_total 0 xu with h | h
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 h)

/-- Upper corner bound: if `a ∈ [xl, xu]` and `b ∈ [yl, yu]` then `a * b` is
at most the largest of the four corner products. -/
theorem le_mul_corners {a b xl xu yl yu : ℝ}
    (hx1 : xl ≤ a) (hx2 : a ≤ xu) (hy1 : yl ≤ b) (hy2 : b ≤ yu) :
    a * b ≤ max (max (xl * yl) (xl * yu)) (max (xu * yl) (xu * yu)) := by
  rcases le_total 0 b with hb | hb
  · -- 0 ≤ b: a * b ≤ xu * b, bounded by a corner of the xu row
    refine le_trans (mul_le_mul_of_nonneg_right hx2 hb)
      (le_trans ?_ (le_max_right _ _))
    rcases le_total 0 xu with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 h) (le_max_left _ _)
  · -- b ≤ 0: a * b ≤ xl * b, bounded by a corner of the xl row
    refine le_trans (mul_le_mul_of_nonpos_right hx1 hb)
      (le_trans ?_ (le_max_left _ _))
    rcases le_total 0 xl with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 h) (le_max_left _ _)

/-- A closed rational interval `[lo, hi]`, the certified enclosure primitive. -/
structure Interval where
  lo : ℚ
  hi : ℚ
  le : lo ≤ hi
  deriving Repr, DecidableEq

namespace Interval

/-- The set of reals an interval encloses. -/
def contains (x : Interval) (r : ℝ) : Prop :=
  (x.lo : ℝ) ≤ r ∧ r ≤ (x.hi : ℝ)

/-- The degenerate interval `[q, q]`. -/
def exact (q : ℚ) : Interval :=
  { lo := q, hi := q, le := le_refl q }

theorem contains_exact (q : ℚ) : (exact q).contains (q : ℝ) :=
  ⟨le_refl _, le_refl _⟩

def add (x y : Interval) : Interval :=
  { lo := x.lo + y.lo,
    hi := x.hi + y.hi,
    le := add_le_add x.le y.le }

theorem contains_add {x y : Interval} {a b : ℝ}
    (hx : x.contains a) (hy : y.contains b) : (x.add y).contains (a + b) := by
  refine ⟨?_, ?_⟩ <;> simp only [add] <;> push_cast
  · exact add_le_add hx.1 hy.1
  · exact add_le_add hx.2 hy.2

def neg (x : Interval) : Interval :=
  { lo := -x.hi,
    hi := -x.lo,
    le := neg_le_neg x.le }

theorem contains_neg {x : Interval} {a : ℝ}
    (hx : x.contains a) : x.neg.contains (-a) := by
  refine ⟨?_, ?_⟩ <;> simp only [neg] <;> push_cast
  · exact neg_le_neg hx.2
  · exact neg_le_neg hx.1

def sub (x y : Interval) : Interval :=
  x.add y.neg

theorem contains_sub {x y : Interval} {a b : ℝ}
    (hx : x.contains a) (hy : y.contains b) : (x.sub y).contains (a - b) :=
  sub_eq_add_neg a b ▸ contains_add hx (contains_neg hy)

/-- Interval product: the enclosure is the min/max of the four corner
products, which is sound in every sign configuration (`mul_corners_le`,
`le_mul_corners`). -/
def mul (x y : Interval) : Interval :=
  { lo := min (min (x.lo * y.lo) (x.lo * y.hi)) (min (x.hi * y.lo) (x.hi * y.hi)),
    hi := max (max (x.lo * y.lo) (x.lo * y.hi)) (max (x.hi * y.lo) (x.hi * y.hi)),
    le := le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)) }

theorem contains_mul {x y : Interval} {a b : ℝ}
    (hx : x.contains a) (hy : y.contains b) : (x.mul y).contains (a * b) := by
  refine ⟨?_, ?_⟩ <;> simp only [mul] <;> push_cast
  · exact mul_corners_le hx.1 hx.2 hy.1 hy.2
  · exact le_mul_corners hx.1 hx.2 hy.1 hy.2

end Interval

/-- An axis-aligned rational rectangle in `ℂ`: certified enclosures for the
real and imaginary parts. -/
structure ComplexInterval where
  re : Interval
  im : Interval
  deriving Repr, DecidableEq

namespace ComplexInterval

/-- The set of complex numbers a rectangle encloses. -/
def contains (x : ComplexInterval) (z : ℂ) : Prop :=
  x.re.contains z.re ∧ x.im.contains z.im

/-- The degenerate rectangle `{q + r*I}`. -/
def exact (q r : ℚ) : ComplexInterval :=
  { re := Interval.exact q, im := Interval.exact r }

theorem contains_exact (q r : ℚ) :
    (exact q r).contains ⟨(q : ℝ), (r : ℝ)⟩ :=
  ⟨Interval.contains_exact q, Interval.contains_exact r⟩

theorem contains_zero : (exact 0 0).contains 0 := by
  constructor <;> simp [exact, Interval.contains, Interval.exact]

def add (x y : ComplexInterval) : ComplexInterval :=
  { re := x.re.add y.re, im := x.im.add y.im }

theorem contains_add {x y : ComplexInterval} {z w : ℂ}
    (hx : x.contains z) (hy : y.contains w) : (x.add y).contains (z + w) :=
  ⟨Interval.contains_add hx.1 hy.1, Interval.contains_add hx.2 hy.2⟩

def neg (x : ComplexInterval) : ComplexInterval :=
  { re := x.re.neg, im := x.im.neg }

theorem contains_neg {x : ComplexInterval} {z : ℂ}
    (hx : x.contains z) : x.neg.contains (-z) :=
  ⟨Interval.contains_neg hx.1, Interval.contains_neg hx.2⟩

def sub (x y : ComplexInterval) : ComplexInterval :=
  { re := x.re.sub y.re, im := x.im.sub y.im }

theorem contains_sub {x y : ComplexInterval} {z w : ℂ}
    (hx : x.contains z) (hy : y.contains w) : (x.sub y).contains (z - w) :=
  ⟨Interval.contains_sub hx.1 hy.1, Interval.contains_sub hx.2 hy.2⟩

/-- Complex product, routed through the real layer:
`(z*w).re = z.re*w.re − z.im*w.im` and `(z*w).im = z.re*w.im + z.im*w.re`. -/
def mul (x y : ComplexInterval) : ComplexInterval :=
  { re := (x.re.mul y.re).sub (x.im.mul y.im),
    im := (x.re.mul y.im).add (x.im.mul y.re) }

theorem contains_mul {x y : ComplexInterval} {z w : ℂ}
    (hx : x.contains z) (hy : y.contains w) : (x.mul y).contains (z * w) := by
  refine ⟨?_, ?_⟩
  · have h := Interval.contains_sub
      (Interval.contains_mul hx.1 hy.1) (Interval.contains_mul hx.2 hy.2)
    simpa [mul, Complex.mul_re] using h
  · have h := Interval.contains_add
      (Interval.contains_mul hx.1 hy.2) (Interval.contains_mul hx.2 hy.1)
    simpa [mul, Complex.mul_im] using h

end ComplexInterval

end ZetaLean

end

section







/-!
# Certified interval `exp` and `log`

The first stone of rung 3's numeric half.  `ZetaLean/DHZeroCriterion.lean`
reduced the Davenport-Heilbronn theorem to two interval inequalities about
`DH`; discharging them inside the kernel requires evaluating terms
`n^{-s} = exp(-s·log n)` with certified enclosures.  This file supplies the
real elementary functions that evaluation is made of, on the `Interval`
layer of `ZetaLean/Rigor.lean`:

* `Interval.exp1`, certified `exp` on intervals inside `[-1, 1]`: Taylor
  partial sums at the rational endpoints, inflated by the Lagrange remainder
  of Mathlib's `Real.exp_bound`, tightened by monotonicity (endpoints
  suffice; no interval Taylor needed).
* `Interval.expI`: `exp` on intervals inside `[-2^k, 2^k]`, by `k`
  halvings and certified squarings (`exp t = exp(t/2)²`).
* `Interval.log1`: certified `log` on intervals inside `(0, 2)`, from the
  alternating series bound `Real.abs_log_sub_add_sum_range_le`, again
  tightened by monotonicity.
* `Interval.log2I`: an enclosure of `log 2 = -log(1/2)`, the anchor for
  extending `log1` to all positive rationals by binary reduction
  (`log q = k·log 2 + log(q/2^k)`, future work).

Every operation returns an interval together with a containment theorem; the
smoke tests at the bottom (`exp_one_gt`, …) kernel-check concrete digits of
`e` and `log 2` end-to-end, which is the point: the same pipeline, pointed
at `DH`, is what will eventually discharge the two hypotheses of
`davenport_heilbronn_of_certified_disk`.
-/

namespace ZetaLean.Interval

open Finset

/-! ### Certified `exp` on `[-1, 1]` -/

/-- Rational Taylor partial sum of `exp`. -/
def expSum (n : ℕ) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, q ^ i / i.factorial

/-- Rational Lagrange remainder bound, matching `Real.exp_bound`. -/
def expRem (n : ℕ) (q : ℚ) : ℚ :=
  |q| ^ n * ((n + 1) / (n.factorial * n))

private lemma expSum_cast (n : ℕ) (q : ℚ) :
    ((expSum n q : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (q : ℝ) ^ i / i.factorial := by
  unfold expSum
  push_cast
  rfl

private lemma expRem_cast (n : ℕ) (q : ℚ) :
    ((expRem n q : ℚ) : ℝ) = |(q : ℝ)| ^ n * ((n + 1) / (n.factorial * n)) := by
  unfold expRem
  push_cast
  rfl

/-- Taylor lower bound for `exp` at a rational point. -/
theorem exp_lower {n : ℕ} (hn : 0 < n) {q : ℚ} (hq : |q| ≤ 1) :
    ((expSum n q - expRem n q : ℚ) : ℝ) ≤ Real.exp q := by
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.exp_bound hq' hn
  have h1 := (abs_sub_le_iff.mp h).1
  have h2 := (abs_sub_le_iff.mp h).2
  push_cast
  rw [expSum_cast, expRem_cast]
  have hsucc : (n.succ : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hsucc] at h1 h2
  linarith

/-- Taylor upper bound for `exp` at a rational point. -/
theorem exp_upper {n : ℕ} (hn : 0 < n) {q : ℚ} (hq : |q| ≤ 1) :
    Real.exp q ≤ ((expSum n q + expRem n q : ℚ) : ℝ) := by
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.exp_bound hq' hn
  have h1 := (abs_sub_le_iff.mp h).1
  have h2 := (abs_sub_le_iff.mp h).2
  push_cast
  rw [expSum_cast, expRem_cast]
  have hsucc : (n.succ : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hsucc] at h1 h2
  linarith

/-- Certified `exp` on an interval inside `[-1, 1]`: Taylor at the two
endpoints plus monotonicity.  The `max` in `hi` only discharges the
`lo ≤ hi` obligation; soundness never routes through it. -/
def exp1 (n : ℕ) (x : Interval) : Interval :=
  { lo := expSum n x.lo - expRem n x.lo,
    hi := max (expSum n x.hi + expRem n x.hi) (expSum n x.lo - expRem n x.lo),
    le := le_max_right _ _ }

theorem contains_exp1 {n : ℕ} (hn : 0 < n) {x : Interval} {t : ℝ}
    (hx : x.contains t) (hlo : -1 ≤ x.lo) (hhi : x.hi ≤ 1) :
    (exp1 n x).contains (Real.exp t) := by
  have hqlo : |x.lo| ≤ 1 := abs_le.mpr ⟨hlo, x.le.trans hhi⟩
  have hqhi : |x.hi| ≤ 1 := abs_le.mpr ⟨hlo.trans x.le, hhi⟩
  refine ⟨?_, ?_⟩
  · exact (exp_lower hn hqlo).trans (Real.exp_le_exp.mpr hx.1)
  · have h2 : Real.exp t ≤ ((expSum n x.hi + expRem n x.hi : ℚ) : ℝ) :=
      (Real.exp_le_exp.mpr hx.2).trans (exp_upper hn hqhi)
    refine h2.trans ?_
    change ((expSum n x.hi + expRem n x.hi : ℚ) : ℝ) ≤ ((exp1 n x).hi : ℝ)
    rw [exp1, Rat.cast_max]
    exact le_max_left _ _

/-! ### Range extension by halving and squaring -/

/-- Exact halving (tighter than routing through `mul`). -/
def halve (x : Interval) : Interval :=
  { lo := x.lo / 2, hi := x.hi / 2,
    le := by have := x.le; linarith }

theorem contains_halve {x : Interval} {t : ℝ} (hx : x.contains t) :
    x.halve.contains (t / 2) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩ <;> simp only [halve] <;> push_cast <;> linarith

/-- Certified `exp` on an interval inside `[-2^k, 2^k]`: halve `k` times
into `[-1, 1]`, take `exp1`, square back up (`exp t = exp(t/2)²`). -/
def expI (n : ℕ) : ℕ → Interval → Interval
  | 0, x => exp1 n x
  | k + 1, x =>
    let y := expI n k x.halve
    y.mul y

theorem contains_expI (n : ℕ) (hn : 0 < n) :
    ∀ (k : ℕ) (x : Interval) (t : ℝ), x.contains t →
      -(2 ^ k : ℚ) ≤ x.lo → x.hi ≤ (2 ^ k : ℚ) →
      (expI n k x).contains (Real.exp t)
  | 0, x, t, hx, hlo, hhi => by
    refine contains_exp1 hn hx ?_ ?_
    · simpa using hlo
    · simpa using hhi
  | k + 1, x, t, hx, hlo, hhi => by
    rw [pow_succ] at hlo hhi
    have hy : (expI n k x.halve).contains (Real.exp (t / 2)) := by
      refine contains_expI n hn k x.halve (t / 2) (contains_halve hx) ?_ ?_
      · simp only [halve]; linarith
      · simp only [halve]; linarith
    have hmul := Interval.contains_mul hy hy
    rw [show Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t by
      rw [← Real.exp_add]; ring_nf] at hmul
    exact hmul

/-! ### Certified `log` on `(0, 2)` -/

/-- Rational partial sum of the series for `-log(1-q)`. -/
def logSum (n : ℕ) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, q ^ (i + 1) / (i + 1)

/-- Rational tail bound, matching `Real.abs_log_sub_add_sum_range_le`. -/
def logRem (n : ℕ) (q : ℚ) : ℚ :=
  |q| ^ (n + 1) / (1 - |q|)

private lemma logSum_cast (n : ℕ) (q : ℚ) :
    ((logSum n q : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (q : ℝ) ^ (i + 1) / (i + 1) := by
  unfold logSum
  push_cast
  rfl

private lemma logRem_cast (n : ℕ) (q : ℚ) :
    ((logRem n q : ℚ) : ℝ) = |(q : ℝ)| ^ (n + 1) / (1 - |(q : ℝ)|) := by
  unfold logRem
  push_cast
  rfl

/-- Series lower bound for `log (1 - q)` at a rational point. -/
theorem log_one_sub_lower {n : ℕ} {q : ℚ} (hq : |q| < 1) :
    ((-logSum n q - logRem n q : ℚ) : ℝ) ≤ Real.log (1 - q) := by
  have hq' : |(q : ℝ)| < 1 := by exact_mod_cast hq
  have h := Real.abs_log_sub_add_sum_range_le hq' n
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  push_cast
  rw [logSum_cast, logRem_cast]
  linarith

/-- Series upper bound for `log (1 - q)` at a rational point. -/
theorem log_one_sub_upper {n : ℕ} {q : ℚ} (hq : |q| < 1) :
    Real.log (1 - q) ≤ ((-logSum n q + logRem n q : ℚ) : ℝ) := by
  have hq' : |(q : ℝ)| < 1 := by exact_mod_cast hq
  have h := Real.abs_log_sub_add_sum_range_le hq' n
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  push_cast
  rw [logSum_cast, logRem_cast]
  linarith

/-- Certified `log` on an interval inside `(0, 2)`: the series for
`log(1-x)` at the endpoints `x = 1 - lo`, `x = 1 - hi`, plus monotonicity. -/
def log1 (n : ℕ) (x : Interval) : Interval :=
  { lo := -logSum n (1 - x.lo) - logRem n (1 - x.lo),
    hi := max (-logSum n (1 - x.hi) + logRem n (1 - x.hi))
      (-logSum n (1 - x.lo) - logRem n (1 - x.lo)),
    le := le_max_right _ _ }

theorem contains_log1 {n : ℕ} {x : Interval} {t : ℝ}
    (hx : x.contains t) (hlo : 0 < x.lo) (hhi : x.hi < 2) :
    (log1 n x).contains (Real.log t) := by
  have hlo2 : x.lo < 2 := lt_of_le_of_lt x.le hhi
  have hhi0 : 0 < x.hi := lt_of_lt_of_le hlo x.le
  have hq1 : |(1 - x.lo : ℚ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hq2 : |(1 - x.hi : ℚ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by exact_mod_cast hlo) hx.1
  have hxlo : (0 : ℝ) < (x.lo : ℝ) := by exact_mod_cast hlo
  have hxhi : (0 : ℝ) < (x.hi : ℝ) := by exact_mod_cast hhi0
  have hcast_lo : (1 : ℝ) - ((1 - x.lo : ℚ) : ℝ) = (x.lo : ℝ) := by push_cast; ring
  have hcast_hi : (1 : ℝ) - ((1 - x.hi : ℚ) : ℝ) = (x.hi : ℝ) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · have h1 := log_one_sub_lower (n := n) hq1
    rw [hcast_lo] at h1
    exact h1.trans ((Real.log_le_log_iff hxlo ht0).mpr hx.1)
  · have h2 := log_one_sub_upper (n := n) hq2
    rw [hcast_hi] at h2
    have h3 : Real.log t ≤ ((-logSum n (1 - x.hi) + logRem n (1 - x.hi) : ℚ) : ℝ) :=
      ((Real.log_le_log_iff ht0 hxhi).mpr hx.2).trans h2
    refine h3.trans ?_
    change _ ≤ (((log1 n x).hi : ℚ) : ℝ)
    rw [log1, Rat.cast_max]
    exact le_max_left _ _

/-- An enclosure of `log 2 = -log(1/2)`. -/
def log2I (n : ℕ) : Interval :=
  (log1 n (Interval.exact (1 / 2))).neg

theorem contains_log2I (n : ℕ) : (log2I n).contains (Real.log 2) := by
  have h := contains_log1 (n := n) (Interval.contains_exact (1 / 2))
    (by norm_num [Interval.exact]) (by norm_num [Interval.exact])
  have h2 := Interval.contains_neg h
  rw [show -Real.log ((1 / 2 : ℚ) : ℝ) = Real.log 2 by
    rw [← Real.log_inv]; norm_num] at h2
  exact h2

/-! ### `log` of any positive rational -/

/-- Certified `log q` for a positive rational, by the binary reduction the
module docstring promised: `log q = k·log 2 + log (q / 2^k)`, with the second
summand landed in the domain of `log1`.  The caller picks `k`;
`contains_logQ` demands exactly the side conditions that make the choice
correct, and both are `norm_num`-decidable at any concrete call site. -/
def logQ (n k : ℕ) (q : ℚ) : Interval :=
  ((Interval.exact (k : ℚ)).mul (log2I n)).add (log1 n (Interval.exact (q / 2 ^ k)))

theorem contains_logQ {n k : ℕ} {q : ℚ} (h0 : 0 < q / 2 ^ k) (h2 : q / 2 ^ k < 2) :
    (logQ n k q).contains (Real.log q) := by
  have h2k : (0 : ℚ) < 2 ^ k := by positivity
  have hq0 : (0 : ℚ) < q := by
    have := mul_pos h0 h2k
    rwa [div_mul_cancel₀ _ h2k.ne'] at this
  have hid : Real.log q = (k : ℝ) * Real.log 2 + Real.log ((q : ℝ) / 2 ^ k) := by
    rw [Real.log_div (by exact_mod_cast hq0.ne') (by positivity), Real.log_pow]
    ring
  have hA := Interval.contains_mul (Interval.contains_exact (k : ℚ)) (contains_log2I n)
  have hB := contains_log1 (n := n) (Interval.contains_exact (q / 2 ^ k)) h0 h2
  have hC := Interval.contains_add hA hB
  have hcast : ((q / 2 ^ k : ℚ) : ℝ) = (q : ℝ) / 2 ^ k := by push_cast; ring
  rw [hcast] at hC
  rw [hid, show ((k : ℝ)) = (((k : ℚ) : ℝ)) by push_cast; rfl]
  exact hC

/-! ### Smoke tests: kernel-checked digits of `e` and `log 2`

These are the end-to-end proof that the pipeline computes: the same
machinery, pointed at `DH`'s Dirichlet terms, is what will discharge the
hypotheses of `davenport_heilbronn_of_certified_disk`. -/

theorem exp_one_gt : (2.71828 : ℝ) < Real.exp 1 := by
  obtain ⟨h1, -⟩ := contains_exp1 (n := 10) (by norm_num) (x := Interval.exact 1)
    (Interval.contains_exact 1) (by norm_num [Interval.exact]) (by norm_num [Interval.exact])
  push_cast at h1
  refine lt_of_lt_of_le ?_ h1
  norm_num [exp1, Interval.exact, expSum, expRem, Finset.sum_range_succ, Nat.factorial]

theorem exp_one_lt : Real.exp 1 < (2.71829 : ℝ) := by
  obtain ⟨-, h2⟩ := contains_exp1 (n := 10) (by norm_num) (x := Interval.exact 1)
    (Interval.contains_exact 1) (by norm_num [Interval.exact]) (by norm_num [Interval.exact])
  push_cast at h2
  refine lt_of_le_of_lt h2 ?_
  norm_num [exp1, Interval.exact, expSum, expRem, Finset.sum_range_succ, Nat.factorial]

theorem exp_four_lt : Real.exp 4 < (54.6 : ℝ) := by
  have h := contains_expI 8 (by norm_num) 2 (Interval.exact 4) ((4 : ℚ) : ℝ)
    (Interval.contains_exact 4) (by norm_num [Interval.exact]) (by norm_num [Interval.exact])
  obtain ⟨-, h2⟩ := h
  push_cast at h2
  refine lt_of_le_of_lt h2 ?_
  norm_num [expI, exp1, halve, Interval.exact, Interval.mul, expSum, expRem,
    Finset.sum_range_succ, Nat.factorial]

theorem log_two_gt : (0.6931 : ℝ) < Real.log 2 := by
  obtain ⟨h1, -⟩ := contains_log2I 20
  refine lt_of_lt_of_le ?_ h1
  norm_num [log2I, log1, Interval.exact, Interval.neg, logSum, logRem,
    Finset.sum_range_succ]

theorem log_two_lt : Real.log 2 < (0.6932 : ℝ) := by
  obtain ⟨-, h2⟩ := contains_log2I 20
  refine lt_of_le_of_lt h2 ?_
  norm_num [log2I, log1, Interval.exact, Interval.neg, logSum, logRem,
    Finset.sum_range_succ]

theorem log_ten_gt : (2.30257 : ℝ) < Real.log 10 := by
  obtain ⟨h1, -⟩ := contains_logQ (n := 20) (k := 3) (q := 10)
    (by norm_num) (by norm_num)
  refine lt_of_lt_of_le ?_ h1
  norm_num [logQ, log2I, log1, Interval.exact, Interval.neg, Interval.mul,
    Interval.add, logSum, logRem, Finset.sum_range_succ]

theorem log_ten_lt : Real.log 10 < (2.30259 : ℝ) := by
  obtain ⟨-, h2⟩ := contains_logQ (n := 20) (k := 3) (q := 10)
    (by norm_num) (by norm_num)
  refine lt_of_le_of_lt h2 ?_
  norm_num [logQ, log2I, log1, Interval.exact, Interval.neg, Interval.mul,
    Interval.add, logSum, logRem, Finset.sum_range_succ]

end ZetaLean.Interval

end

section


/-
Copyright (c) 2026 Thomas Lince. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Thomas Lince
-/






/-!
# Certified complex `exp`, and the Dirichlet term `n^{-s}`

The second and third stones of rung 3's numeric half.  `IntervalExp.lean`
certified the real elementary functions; this file lifts `exp` to `ℂ` on the
`ComplexInterval` layer of `ZetaLean/Rigor.lean` and then ties the Dirichlet
term `n^{-s} = exp(-s · log n)` to a kernel-checked enclosure, the gap
`ZetaLean/OracleDH.lean` names as “nothing here is kernel-checked about
`n^{-s}` itself”.

* `ComplexInterval.expSumC`: the Taylor partial sum `∑_{i<n} z^i/i!` as
  rectangle arithmetic, sound by induction from `Rigor.lean`.
* `ComplexInterval.expSmall`, `exp` on a box with `normBound ≤ 1`: the
  Taylor sum inflated by the Lagrange-style remainder of Mathlib's
  `Complex.exp_bound`.  Since `exp(it)` has real part `cos t` and imaginary
  part `sin t`, this is simultaneously certified sin/cos, no separate
  trigonometric development is needed.
* `ComplexInterval.expC`: `exp` on a box with `normBound ≤ 2^k`, by `k`
  halvings and certified squarings (`exp z = exp(z/2)²`), mirroring
  `Interval.expI`.
* `ComplexInterval.dirichletTerm`: the enclosure of `m^{-s}` for natural
  `m ≥ 1` and rational `s`, composed from `Interval.logQ` and `expC` through
  Mathlib's `cpow_def_of_ne_zero` bridge.  `contains_dirichletTerm` is the
  theorem the oracle could not fake: the box is computed by kernel-reducible
  rational arithmetic and provably contains `(m : ℂ) ^ (-s)`.

What remains open of rung 3 Phase B after this file: the tail bound for the
analytic continuation (the series does not converge absolutely at
`Re s ≈ 0.808`; see the note at the bottom of `OracleDH.lean`), and the
assembly of the two disk inequalities of
`davenport_heilbronn_of_certified_disk` from term enclosures.

The smoke tests kernel-check digits of `cos 1`, `sin 1` and `cos 2`
end-to-end through the complex pipeline.
-/

namespace ZetaLean

/-- `|t| ≤ max |lo| |hi|` for `t ∈ [lo, hi]`: the endpoint bound that turns
interval containment into a norm bound. -/
private theorem abs_le_max_abs_endpoints {lo t hi : ℝ} (h1 : lo ≤ t) (h2 : t ≤ hi) :
    |t| ≤ max |lo| |hi| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc -(max |lo| |hi|) ≤ -|lo| := neg_le_neg (le_max_left _ _)
      _ ≤ lo := neg_abs_le lo
      _ ≤ t := h1
  · calc t ≤ hi := h2
      _ ≤ |hi| := le_abs_self hi
      _ ≤ max |lo| |hi| := le_max_right _ _

namespace ComplexInterval

open Finset

/-! ### Powers, rational scaling, Taylor partial sums -/

/-- Interval power by iterated corner multiplication. -/
def powI (x : ComplexInterval) : ℕ → ComplexInterval
  | 0 => exact 1 0
  | m + 1 => (powI x m).mul x

theorem contains_powI {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    ∀ m, (powI x m).contains (z ^ m)
  | 0 => by
    rw [pow_zero]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [powI, exact, Interval.exact, Interval.contains]
  | m + 1 => by
    rw [pow_succ]
    exact contains_mul (contains_powI hx m) hx

/-- Scale a box by a rational scalar (viewed in `ℂ` through `ℝ`). -/
def smulQ (q : ℚ) (x : ComplexInterval) : ComplexInterval :=
  (exact q 0).mul x

theorem contains_smulQ {q : ℚ} {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    (smulQ q x).contains ((((q : ℚ) : ℝ) : ℂ) * z) := by
  have hq : (exact q 0).contains (((q : ℝ) : ℂ)) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [exact, Interval.exact, Interval.contains]
  exact contains_mul hq hx

/-- The Taylor partial sum `∑_{i<m} z^i / i!` as rectangle arithmetic. -/
def expSumC (x : ComplexInterval) : ℕ → ComplexInterval
  | 0 => exact 0 0
  | m + 1 => (expSumC x m).add (smulQ (1 / m.factorial) (powI x m))

theorem contains_expSumC {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    ∀ m, (expSumC x m).contains (∑ i ∈ range m, z ^ i / i.factorial)
  | 0 => by simpa [expSumC] using contains_zero
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have h := contains_smulQ (q := 1 / m.factorial) (contains_powI hx m)
    rw [show ((((1 / m.factorial : ℚ) : ℝ)) : ℂ) * z ^ m = z ^ m / m.factorial by
      push_cast; ring] at h
    exact contains_add (contains_expSumC hx m) h

/-! ### Norm bound and remainder inflation -/

/-- A rational bound on `‖z‖` valid for every `z` in the box: endpoint bounds
per component, combined by the triangle inequality `‖z‖ ≤ |re z| + |im z|`. -/
def normBound (x : ComplexInterval) : ℚ :=
  max |x.re.lo| |x.re.hi| + max |x.im.lo| |x.im.hi|

theorem norm_le_normBound {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    ‖z‖ ≤ (normBound x : ℝ) := by
  have hre : |z.re| ≤ ((max |x.re.lo| |x.re.hi| : ℚ) : ℝ) := by
    push_cast
    exact abs_le_max_abs_endpoints hx.1.1 hx.1.2
  have him : |z.im| ≤ ((max |x.im.lo| |x.im.hi| : ℚ) : ℝ) := by
    push_cast
    exact abs_le_max_abs_endpoints hx.2.1 hx.2.2
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ _ := add_le_add hre him
    _ = ((normBound x : ℚ) : ℝ) := by rw [normBound]; push_cast; ring

/-- Widen a box by `|r|` in every direction. -/
def inflate (x : ComplexInterval) (r : ℚ) : ComplexInterval :=
  { re := { lo := x.re.lo - |r|, hi := x.re.hi + |r|,
            le := by have h1 := x.re.le; have h2 := abs_nonneg r; linarith },
    im := { lo := x.im.lo - |r|, hi := x.im.hi + |r|,
            le := by have h1 := x.im.le; have h2 := abs_nonneg r; linarith } }

/-- Soundness of `inflate`: if the box contains `z` and `‖w - z‖ ≤ r`, the
inflated box contains `w`. -/
theorem contains_inflate {x : ComplexInterval} {z w : ℂ} {r : ℚ}
    (hx : x.contains z) (hw : ‖w - z‖ ≤ (r : ℝ)) : (x.inflate r).contains w := by
  have hre : |w.re - z.re| ≤ |(r : ℝ)| :=
    calc |w.re - z.re| = |(w - z).re| := by rw [Complex.sub_re]
      _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
      _ ≤ (r : ℝ) := hw
      _ ≤ |(r : ℝ)| := le_abs_self _
  have him : |w.im - z.im| ≤ |(r : ℝ)| :=
    calc |w.im - z.im| = |(w - z).im| := by rw [Complex.sub_im]
      _ ≤ ‖w - z‖ := Complex.abs_im_le_norm _
      _ ≤ (r : ℝ) := hw
      _ ≤ |(r : ℝ)| := le_abs_self _
  obtain ⟨hre1, hre2⟩ := abs_le.mp hre
  obtain ⟨him1, him2⟩ := abs_le.mp him
  obtain ⟨⟨ha, hb⟩, hc, hd⟩ := hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [inflate] <;> push_cast <;> linarith

/-! ### `exp` on a small box, then on any box by halving and squaring -/

/-- Certified `exp` on a box with `normBound ≤ 1`: Taylor sum plus the
remainder of `Complex.exp_bound`, which is monotone in `‖z‖` and therefore
bounded by the same expression in `normBound`. -/
def expSmall (n : ℕ) (x : ComplexInterval) : ComplexInterval :=
  (expSumC x n).inflate (normBound x ^ n * ((n + 1) / (n.factorial * n)))

theorem contains_expSmall {n : ℕ} (hn : 0 < n) {x : ComplexInterval} {z : ℂ}
    (hx : x.contains z) (hb : normBound x ≤ 1) :
    (expSmall n x).contains (Complex.exp z) := by
  have hzb : ‖z‖ ≤ (normBound x : ℝ) := norm_le_normBound hx
  have hz1 : ‖z‖ ≤ 1 := hzb.trans (by exact_mod_cast hb)
  have h := Complex.exp_bound hz1 hn
  refine contains_inflate (contains_expSumC hx n) (h.trans ?_)
  have h1 : ‖z‖ ^ n ≤ (normBound x : ℝ) ^ n :=
    pow_le_pow_left₀ (norm_nonneg z) hzb n
  have h2 : (0 : ℝ) ≤ (n.succ : ℝ) * ((n.factorial * n : ℝ))⁻¹ := by positivity
  calc ‖z‖ ^ n * ((n.succ : ℝ) * ((n.factorial * n : ℝ))⁻¹)
      ≤ (normBound x : ℝ) ^ n * ((n.succ : ℝ) * ((n.factorial * n : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = ((normBound x ^ n * ((n + 1) / (n.factorial * n)) : ℚ) : ℝ) := by
        push_cast [Nat.succ_eq_add_one]
        ring

/-- Componentwise exact halving. -/
def halveC (x : ComplexInterval) : ComplexInterval :=
  { re := x.re.halve, im := x.im.halve }

theorem contains_halveC {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    (halveC x).contains (z / 2) := by
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  constructor
  · rw [show (z / 2).re = z.re / 2 by rw [h2, Complex.div_ofReal_re]]
    exact Interval.contains_halve hx.1
  · rw [show (z / 2).im = z.im / 2 by rw [h2, Complex.div_ofReal_im]]
    exact Interval.contains_halve hx.2

theorem normBound_halveC (x : ComplexInterval) :
    normBound (halveC x) = normBound x / 2 := by
  simp only [normBound, halveC, Interval.halve, abs_div, abs_two]
  rw [max_div_div_right (by norm_num : (0 : ℚ) ≤ 2),
    max_div_div_right (by norm_num : (0 : ℚ) ≤ 2)]
  ring

/-- Certified `exp` on a box with `normBound ≤ 2^k`: halve `k` times into
the domain of `expSmall`, square back up (`exp z = exp(z/2)²`). -/
def expC (n : ℕ) : ℕ → ComplexInterval → ComplexInterval
  | 0, x => expSmall n x
  | k + 1, x =>
    let y := expC n k (halveC x)
    y.mul y

theorem contains_expC (n : ℕ) (hn : 0 < n) :
    ∀ (k : ℕ) (x : ComplexInterval) (z : ℂ), x.contains z →
      normBound x ≤ 2 ^ k → (expC n k x).contains (Complex.exp z)
  | 0, x, z, hx, hb => by
    exact contains_expSmall hn hx (by simpa using hb)
  | k + 1, x, z, hx, hb => by
    have hy : (expC n k (halveC x)).contains (Complex.exp (z / 2)) := by
      refine contains_expC n hn k (halveC x) (z / 2) (contains_halveC hx) ?_
      rw [normBound_halveC]
      rw [pow_succ] at hb
      linarith
    have h := contains_mul hy hy
    rwa [show Complex.exp (z / 2) * Complex.exp (z / 2) = Complex.exp z by
      rw [← Complex.exp_add]; ring_nf] at h

/-! ### The Dirichlet term `m^{-s}` -/

/-- The enclosure of `m^{-s}`: `logQ` for `log m`, a corner product with the
exact rectangle for `-s`, and `expC` on the result.  `kL` steers the log
reduction (`m / 2^kL ∈ (0, 2)`), `kE` the exp range reduction
(`normBound ≤ 2^kE`); both side conditions are hypotheses of the containment
theorem, decidable by `norm_num` at any concrete call site. -/
def dirichletTerm (n kL kE : ℕ) (m : ℕ) (sre sim : ℚ) : ComplexInterval :=
  expC n kE ((exact (-sre) (-sim)).mul
    { re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 })

/-- **The oracle gap, closed for individual terms**: the box computed by
`dirichletTerm` provably contains `(m : ℂ) ^ (-s)`.  Every arithmetic step
is kernel-reducible rational interval arithmetic; the analytic inputs are
Mathlib's `Complex.exp_bound`, the `log` series bound, and the `cpow`
definition, no step is an oracle claim. -/
theorem contains_dirichletTerm {n kL kE : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m)
    {sre sim : ℚ}
    (h0 : 0 < (m : ℚ) / 2 ^ kL) (h2 : (m : ℚ) / 2 ^ kL < 2)
    (hb : normBound ((exact (-sre) (-sim)).mul
      { re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 }) ≤ 2 ^ kE) :
    (dirichletTerm n kL kE m sre sim).contains
      ((m : ℂ) ^ (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ))) := by
  -- the log box contains `log m`, viewed in `ℂ`
  have hlogQ := Interval.contains_logQ (n := n) (k := kL) (q := (m : ℚ)) h0 h2
  rw [show (((m : ℚ) : ℝ)) = ((m : ℕ) : ℝ) by push_cast; rfl] at hlogQ
  have hL : ({ re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 } :
      ComplexInterval).contains ((Real.log m : ℝ) : ℂ) := by
    constructor
    · rw [Complex.ofReal_re]; exact hlogQ
    · rw [Complex.ofReal_im]; norm_num [Interval.contains, Interval.exact]
  -- the exact rectangle contains `-s`
  have hs : (exact (-sre) (-sim)).contains (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ)) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [exact, Interval.exact, Interval.contains, Complex.neg_re, Complex.neg_im]
  -- multiply and exponentiate
  have hexp := contains_expC n hn kE _ _ (contains_mul hs hL) hb
  -- bridge to `cpow`
  have hm0 : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show ((m : ℂ) ^ (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ))) =
      Complex.exp (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ) * ((Real.log m : ℝ) : ℂ)) by
    rw [Complex.cpow_def_of_ne_zero hm0,
      show Complex.log ((m : ℕ) : ℂ) = ((Real.log m : ℝ) : ℂ) by
        rw [show ((m : ℕ) : ℂ) = (((m : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((m : ℕ) : ℝ))]
    , mul_comm]]
  exact hexp

/-! ### Outward rounding

Exact rational interval arithmetic doubles digit counts at every squaring:
one Dirichlet term at the oracle point, evaluated without rounding, has
560000-bit endpoints.  `coarsen` is the primitive Arb has and the exact
layer lacked: round the endpoints outward to `p` dyadic bits.  Containment
is preserved, the box only grows, by at most `2^{-p}` per side. -/

/-- Round an interval's endpoints outward to `p` dyadic bits. -/
def _root_.ZetaLean.Interval.coarsen (p : ℕ) (x : Interval) : Interval :=
  { lo := (⌊x.lo * 2 ^ p⌋ : ℤ) / 2 ^ p,
    hi := (⌈x.hi * 2 ^ p⌉ : ℤ) / 2 ^ p,
    le := by
      have h2 : (0 : ℚ) < 2 ^ p := by positivity
      rw [div_le_div_iff_of_pos_right h2]
      calc ((⌊x.lo * 2 ^ p⌋ : ℤ) : ℚ) ≤ x.lo * 2 ^ p := Int.floor_le _
        _ ≤ x.hi * 2 ^ p := by nlinarith [x.le]
        _ ≤ ((⌈x.hi * 2 ^ p⌉ : ℤ) : ℚ) := Int.le_ceil _ }

theorem _root_.ZetaLean.Interval.contains_coarsen (p : ℕ) {x : Interval} {t : ℝ}
    (hx : x.contains t) : (x.coarsen p).contains t := by
  obtain ⟨h1, h2⟩ := hx
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · show (((⌊x.lo * 2 ^ p⌋ : ℤ) / 2 ^ p : ℚ) : ℝ) ≤ t
    rw [show (((⌊x.lo * 2 ^ p⌋ : ℤ) / 2 ^ p : ℚ) : ℝ)
        = ((⌊x.lo * 2 ^ p⌋ : ℤ) : ℝ) / 2 ^ p by push_cast; ring,
      div_le_iff₀ h2p]
    calc ((⌊x.lo * 2 ^ p⌋ : ℤ) : ℝ) ≤ ((x.lo * 2 ^ p : ℚ) : ℝ) := by
          exact_mod_cast Int.floor_le _
      _ = (x.lo : ℝ) * 2 ^ p := by push_cast; ring
      _ ≤ t * 2 ^ p := by nlinarith
  · show t ≤ (((⌈x.hi * 2 ^ p⌉ : ℤ) / 2 ^ p : ℚ) : ℝ)
    rw [show (((⌈x.hi * 2 ^ p⌉ : ℤ) / 2 ^ p : ℚ) : ℝ)
        = ((⌈x.hi * 2 ^ p⌉ : ℤ) : ℝ) / 2 ^ p by push_cast; ring,
      le_div_iff₀ h2p]
    calc t * 2 ^ p ≤ (x.hi : ℝ) * 2 ^ p := by nlinarith
      _ = ((x.hi * 2 ^ p : ℚ) : ℝ) := by push_cast; ring
      _ ≤ ((⌈x.hi * 2 ^ p⌉ : ℤ) : ℝ) := by exact_mod_cast Int.le_ceil _

/-- Componentwise outward rounding of a rectangle. -/
def coarsen (p : ℕ) (x : ComplexInterval) : ComplexInterval :=
  { re := x.re.coarsen p, im := x.im.coarsen p }

theorem contains_coarsen (p : ℕ) {x : ComplexInterval} {z : ℂ}
    (hx : x.contains z) : (x.coarsen p).contains z :=
  ⟨Interval.contains_coarsen p hx.1, Interval.contains_coarsen p hx.2⟩

/-- `expC` with outward rounding to `p` bits after every squaring, the
digit-growth-free evaluator.  Identical enclosure semantics, boxes wider by
at most `2^{-p}` per level. -/
def expCr (n p : ℕ) : ℕ → ComplexInterval → ComplexInterval
  | 0, x => (expSmall n x).coarsen p
  | k + 1, x =>
    let y := expCr n p k (halveC x)
    (y.mul y).coarsen p

theorem contains_expCr (n p : ℕ) (hn : 0 < n) :
    ∀ (k : ℕ) (x : ComplexInterval) (z : ℂ), x.contains z →
      normBound x ≤ 2 ^ k → (expCr n p k x).contains (Complex.exp z)
  | 0, x, z, hx, hb =>
    contains_coarsen p (contains_expSmall hn hx (by simpa using hb))
  | k + 1, x, z, hx, hb => by
    have hy : (expCr n p k (halveC x)).contains (Complex.exp (z / 2)) := by
      refine contains_expCr n p hn k (halveC x) (z / 2) (contains_halveC hx) ?_
      rw [normBound_halveC]
      rw [pow_succ] at hb
      linarith
    have h := contains_mul hy hy
    rw [show Complex.exp (z / 2) * Complex.exp (z / 2) = Complex.exp z by
      rw [← Complex.exp_add]; ring_nf] at h
    exact contains_coarsen p h

/-! ### The boxed-`s` Dirichlet term

The square-contour boundary segments range over sets of `s`, so the
enclosure must accept a rectangle for `s`, not only an exact point.  Same
pipeline; only the `-s` factor changes from an exact rectangle to `S.neg`. -/

/-- The enclosure of `m^{-s}` for every `s` in the box `S`, computed with
outward rounding to `p` bits (`expCr`) so endpoints stay `p`-bit dyadics
instead of doubling digits at every squaring. -/
def dirichletTermBox (n p kL kE : ℕ) (m : ℕ) (S : ComplexInterval) : ComplexInterval :=
  expCr n p kE (S.neg.mul { re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 })

theorem contains_dirichletTermBox {n p kL kE : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m)
    {S : ComplexInterval} {s : ℂ} (hS : S.contains s)
    (h0 : 0 < (m : ℚ) / 2 ^ kL) (h2 : (m : ℚ) / 2 ^ kL < 2)
    (hb : normBound (S.neg.mul
      { re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 }) ≤ 2 ^ kE) :
    (dirichletTermBox n p kL kE m S).contains ((m : ℂ) ^ (-s)) := by
  have hlogQ := Interval.contains_logQ (n := n) (k := kL) (q := (m : ℚ)) h0 h2
  rw [show (((m : ℚ) : ℝ)) = ((m : ℕ) : ℝ) by push_cast; rfl] at hlogQ
  have hL : ({ re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 } :
      ComplexInterval).contains ((Real.log m : ℝ) : ℂ) := by
    constructor
    · rw [Complex.ofReal_re]; exact hlogQ
    · rw [Complex.ofReal_im]; norm_num [Interval.contains, Interval.exact]
  have hexp := contains_expCr n p hn kE _ _ (contains_mul (contains_neg hS) hL) hb
  have hm0 : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show ((m : ℂ) ^ (-s)) = Complex.exp (-s * ((Real.log m : ℝ) : ℂ)) by
    rw [Complex.cpow_def_of_ne_zero hm0,
      show Complex.log ((m : ℕ) : ℂ) = ((Real.log m : ℝ) : ℂ) by
        rw [show ((m : ℕ) : ℂ) = (((m : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((m : ℕ) : ℝ))]
    , mul_comm]]
  exact hexp

/-! ### Separating the two Taylor orders

`dirichletTermBox` uses one order `n` for both series it runs: the logarithm
`Interval.logQ n kL m` and the exponential `expCr n p kE`.  Measured on plan v2's
worst grid site, that coupling is what makes the plan infeasible, and the two
orders want opposite things:

* The **width** is set almost entirely by the log.  `logRem n q ≈ q^{n+1}/(1-q)`
  with `q ≤ 1/2`, so at `n = 20` the log carries width `7.6e-6`, which `|s| ≈ 86`
  amplifies to `6.6e-4` and the squaring tower to `3.0e-3`.  Multiplied over the
  `5K` terms of one site that is a box width of `1.5` against a `β` of `0.038`,
  infeasible by a factor of 30, before any Lean is generated.  Raising `kE` or
  the coarsening precision does not touch it: at `kE = 18` and `p = 128` the
  final width is still `3.0e-3`.  Raising the log order does: `n = 28` gives
  `3.0e-8` and `n = 32` gives `1.9e-9`.
* The **literal size** is set almost entirely by the exponential.  `expSmall`
  forms `powI x i` up to `i = n`, so `n` multiplies the endpoint bit-width by
  `n`; that is where the “multi-thousand-bit rationals” that defeated one-shot
  `norm_num` evaluation come from.  The log's own endpoints are small and stay
  small, order 20 to 32 takes them from 91 to 158 bits.

So the orders are split.  `nLog` is raised until the width fits; `nExp` stays
small so the generated literals stay evaluable.  Nothing else changes: the two
series are independent and the containment proof is the same argument. -/

/-- `dirichletTermBox` with the logarithm's Taylor order separated from the
exponential's.  `dirichletTermBox n p kL kE m S` is the `nLog = nExp = n` case. -/
def dirichletTermBox2 (nLog nExp p kL kE : ℕ) (m : ℕ) (S : ComplexInterval) :
    ComplexInterval :=
  expCr nExp p kE (S.neg.mul { re := Interval.logQ nLog kL (m : ℚ), im := Interval.exact 0 })

theorem contains_dirichletTermBox2 {nLog nExp p kL kE : ℕ} (hnL : 0 < nLog)
    (hnE : 0 < nExp) {m : ℕ} (hm : 0 < m) {S : ComplexInterval} {s : ℂ}
    (hS : S.contains s) (h0 : 0 < (m : ℚ) / 2 ^ kL) (h2 : (m : ℚ) / 2 ^ kL < 2)
    (hb : normBound (S.neg.mul
      { re := Interval.logQ nLog kL (m : ℚ), im := Interval.exact 0 }) ≤ 2 ^ kE) :
    (dirichletTermBox2 nLog nExp p kL kE m S).contains ((m : ℂ) ^ (-s)) := by
  have hlogQ := Interval.contains_logQ (n := nLog) (k := kL) (q := (m : ℚ)) h0 h2
  rw [show (((m : ℚ) : ℝ)) = ((m : ℕ) : ℝ) by push_cast; rfl] at hlogQ
  have hL : ({ re := Interval.logQ nLog kL (m : ℚ), im := Interval.exact 0 } :
      ComplexInterval).contains ((Real.log m : ℝ) : ℂ) := by
    constructor
    · rw [Complex.ofReal_re]; exact hlogQ
    · rw [Complex.ofReal_im]; norm_num [Interval.contains, Interval.exact]
  have hexp := contains_expCr nExp p hnE kE _ _ (contains_mul (contains_neg hS) hL) hb
  have hm0 : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show ((m : ℂ) ^ (-s)) = Complex.exp (-s * ((Real.log m : ℝ) : ℂ)) by
    rw [Complex.cpow_def_of_ne_zero hm0,
      show Complex.log ((m : ℕ) : ℂ) = ((Real.log m : ℝ) : ℂ) by
        rw [show ((m : ℕ) : ℂ) = (((m : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((m : ℕ) : ℝ))]
    , mul_comm]]
  exact hexp

theorem dirichletTermBox2_self (n p kL kE m : ℕ) (S : ComplexInterval) :
    dirichletTermBox2 n n p kL kE m S = dirichletTermBox n p kL kE m S := rfl

/-! ### Reading a norm lower bound off a computed box -/

/-- The distance from `0` to an interval, `0` when the interval straddles
the origin, otherwise the nearer endpoint's magnitude. -/
def _root_.ZetaLean.Interval.distToZero (x : Interval) : ℚ :=
  max 0 (max x.lo (-x.hi))

theorem _root_.ZetaLean.Interval.distToZero_le_abs {x : Interval} {t : ℝ}
    (hx : x.contains t) : ((x.distToZero : ℚ) : ℝ) ≤ |t| := by
  obtain ⟨h1, h2⟩ := hx
  have ha : t ≤ |t| := le_abs_self t
  have hb : -t ≤ |t| := neg_le_abs t
  rw [Interval.distToZero]
  push_cast
  refine max_le (abs_nonneg t) (max_le ?_ ?_) <;> linarith

/-- The rational lower bound on `‖v‖` a rectangle certifies: the larger of
the two componentwise distances from zero. -/
def normLower (B : ComplexInterval) : ℚ :=
  max B.re.distToZero B.im.distToZero

/-- Reading the bound off the box: if `B` contains `v`, then
`normLower B ≤ ‖v‖`.  Together with `contains_dirichletTermBox` and the
tail bound this is how a boundary segment certifies `ε ≤ ‖DH z‖`. -/
theorem normLower_le_norm {B : ComplexInterval} {v : ℂ} (hB : B.contains v) :
    ((normLower B : ℚ) : ℝ) ≤ ‖v‖ := by
  have hre : ((B.re.distToZero : ℚ) : ℝ) ≤ ‖v‖ :=
    (Interval.distToZero_le_abs hB.1).trans (Complex.abs_re_le_norm v)
  have him : ((B.im.distToZero : ℚ) : ℝ) ≤ ‖v‖ :=
    (Interval.distToZero_le_abs hB.2).trans (Complex.abs_im_le_norm v)
  rw [normLower]
  push_cast
  exact max_le hre him

/-! ### Smoke tests: kernel-checked digits of `cos 1`, `sin 1`, `cos 2`

`exp(it)` has real part `cos t` and imaginary part `sin t`, so the complex
pipeline certifies trigonometric digits with no trigonometric code.  `cos 2`
routes through one halving-and-squaring step, exercising `expC`'s recursion
end-to-end. -/

private lemma exact01_contains_I : (exact 0 1).contains Complex.I := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    norm_num [exact, Interval.exact, Interval.contains, Complex.I_re, Complex.I_im]

theorem cos_one_gt : (0.5402 : ℝ) < Real.cos 1 := by
  obtain ⟨⟨h1, -⟩, -⟩ := contains_expSmall (n := 8) (by norm_num)
    exact01_contains_I (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp Complex.I).re = Real.cos 1 by
    rw [Complex.exp_re]; norm_num [Complex.I_re, Complex.I_im]] at h1
  refine lt_of_lt_of_le ?_ h1
  norm_num [expSmall, expSumC, smulQ, powI, inflate, normBound, mul, add, exact,
    Interval.exact, Interval.mul, Interval.add, Interval.neg, Interval.sub,
    Nat.factorial]

theorem cos_one_lt : Real.cos 1 < (0.5404 : ℝ) := by
  obtain ⟨⟨-, h2⟩, -⟩ := contains_expSmall (n := 8) (by norm_num)
    exact01_contains_I (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp Complex.I).re = Real.cos 1 by
    rw [Complex.exp_re]; norm_num [Complex.I_re, Complex.I_im]] at h2
  refine lt_of_le_of_lt h2 ?_
  norm_num [expSmall, expSumC, smulQ, powI, inflate, normBound, mul, add, exact,
    Interval.exact, Interval.mul, Interval.add, Interval.neg, Interval.sub,
    Nat.factorial]

theorem sin_one_gt : (0.8414 : ℝ) < Real.sin 1 := by
  obtain ⟨-, h1, -⟩ := contains_expSmall (n := 8) (by norm_num)
    exact01_contains_I (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp Complex.I).im = Real.sin 1 by
    rw [Complex.exp_im]; norm_num [Complex.I_re, Complex.I_im]] at h1
  refine lt_of_lt_of_le ?_ h1
  norm_num [expSmall, expSumC, smulQ, powI, inflate, normBound, mul, add, exact,
    Interval.exact, Interval.mul, Interval.add, Interval.neg, Interval.sub,
    Nat.factorial]

theorem sin_one_lt : Real.sin 1 < (0.8415 : ℝ) := by
  obtain ⟨-, -, h2⟩ := contains_expSmall (n := 8) (by norm_num)
    exact01_contains_I (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp Complex.I).im = Real.sin 1 by
    rw [Complex.exp_im]; norm_num [Complex.I_re, Complex.I_im]] at h2
  refine lt_of_le_of_lt h2 ?_
  norm_num [expSmall, expSumC, smulQ, powI, inflate, normBound, mul, add, exact,
    Interval.exact, Interval.mul, Interval.add, Interval.neg, Interval.sub,
    Nat.factorial]

private lemma exact02_contains_2I : (exact 0 2).contains ((2 : ℂ) * Complex.I) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    norm_num [exact, Interval.exact, Interval.contains, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]

theorem cos_two_gt : (-0.4163 : ℝ) < Real.cos 2 := by
  obtain ⟨⟨h1, -⟩, -⟩ := contains_expC 8 (by norm_num) 1 (exact 0 2)
    ((2 : ℂ) * Complex.I) exact02_contains_2I
    (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp ((2 : ℂ) * Complex.I)).re = Real.cos 2 by
    rw [Complex.exp_re]
    norm_num [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]] at h1
  refine lt_of_lt_of_le ?_ h1
  norm_num [expC, expSmall, expSumC, smulQ, powI, inflate, normBound, halveC, mul,
    add, exact, Interval.exact, Interval.mul, Interval.add, Interval.neg,
    Interval.sub, Interval.halve, Nat.factorial]

theorem cos_two_lt : Real.cos 2 < (-0.4159 : ℝ) := by
  obtain ⟨⟨-, h2⟩, -⟩ := contains_expC 8 (by norm_num) 1 (exact 0 2)
    ((2 : ℂ) * Complex.I) exact02_contains_2I
    (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp ((2 : ℂ) * Complex.I)).re = Real.cos 2 by
    rw [Complex.exp_re]
    norm_num [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]] at h2
  refine lt_of_le_of_lt h2 ?_
  norm_num [expC, expSmall, expSumC, smulQ, powI, inflate, normBound, halveC, mul,
    add, exact, Interval.exact, Interval.mul, Interval.add, Interval.neg,
    Interval.sub, Interval.halve, Nat.factorial]

/-- `1^{-s} = 1` runs the whole `dirichletTerm` pipeline and lands on the
exact value, so the enclosure must contain `1`. -/
example : (dirichletTerm 8 0 1 1 (1 / 2) 1).contains 1 := by
  have h := contains_dirichletTerm (n := 8) (kL := 0) (kE := 1)
    (by norm_num) (by norm_num : 0 < 1) (sre := 1 / 2) (sim := 1)
    (by norm_num) (by norm_num)
    (by norm_num [normBound, mul, exact, Interval.logQ, Interval.log2I,
      Interval.log1, Interval.exact, Interval.mul, Interval.add, Interval.neg,
      Interval.sub, Interval.logSum, Interval.logRem, Finset.sum_range_succ])
  rwa [show ((1 : ℕ) : ℂ) ^ (-(⟨((1 / 2 : ℚ) : ℝ), ((1 : ℚ) : ℝ)⟩ : ℂ)) = 1 by
    rw [Nat.cast_one, Complex.one_cpow]] at h

end ComplexInterval

end ZetaLean

end

section







/-!
# Support for the two term-box tables (hunt `hardy_first_zero`)

Generic pieces between `EulerMaclaurin.lean` (the remainder) and the generated
`Boxes.lean` (the term boxes at the two endpoints):

* `lit`, `sumBoxes`, `contains_sumBoxes`: literal rectangles and their running sum;
* `ptBox`, `ptBox_contains`: the exact rectangle of `1/2 + it`;
* `main_eq`: the order-4 main term as `Σ_{i<N} i^{-s} + N^{-s} · c_N(s)` with
  `c_N(s) = N/(s-1) + 1/2 + s/(12N)`, so that it needs `N` term boxes and one
  exact product;
* `em30_bound`: the remainder at `N = 30` on the critical line, bounded by an
  explicit rational function of the height.
-/

open Complex Finset ZetaLean ZetaLean.ComplexInterval
open scoped ComplexConjugate

namespace HardyFirstZero

/-- A literal rectangle. -/
def lit (a b c d : ℚ) (h1 : a ≤ b) (h2 : c ≤ d) : ComplexInterval := ⟨⟨a, b, h1⟩, ⟨c, d, h2⟩⟩

/-- The running sum `B 0 + ⋯ + B (n-1)` of rectangles. -/
def sumBoxes (B : ℕ → ComplexInterval) : ℕ → ComplexInterval
  | 0 => ComplexInterval.exact 0 0
  | n + 1 => (sumBoxes B n).add (B n)

theorem contains_sumBoxes {B : ℕ → ComplexInterval} {f : ℕ → ℂ} :
    ∀ {N : ℕ}, (∀ m < N, (B m).contains (f m)) →
      (sumBoxes B N).contains (∑ m ∈ range N, f m)
  | 0, _ => by simpa [sumBoxes] using contains_zero
  | n + 1, h => by
    rw [Finset.sum_range_succ]
    exact contains_add (contains_sumBoxes fun m hm => h m (by omega)) (h n (by omega))

/-- The exact rectangle of `1/2 + it`. -/
def ptBox (t : ℚ) : ComplexInterval := ComplexInterval.exact (1 / 2) t

theorem ptBox_contains (t : ℚ) : (ptBox t).contains (sOf (t : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [ptBox, ComplexInterval.exact, Interval.exact, sOf]

/-- The order-4 main term, regrouped around the single power `N^{-s}`. -/
theorem main_eq (s : ℂ) {N : ℕ} (hN : N ≠ 0) :
    ∑ i ∈ range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
      = ∑ i ∈ range N, (i : ℂ) ^ (-s)
        + (N : ℂ) ^ (-s) * ((N : ℂ) / (s - 1) + 1 / 2 + s / (12 * N)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : (N : ℂ) ^ (1 - s) = N * (N : ℂ) ^ (-s) := by
    rw [show (1 - s) = 1 + (-s) by ring, cpow_add _ _ hN', cpow_one]
  have h2 : (N : ℂ) ^ (-s - 1) = (N : ℂ) ^ (-s) * (N : ℂ)⁻¹ := by
    rw [show (-s - 1) = -s + (-1) by ring, cpow_add _ _ hN', cpow_neg_one]
  rw [h1, h2]
  ring

/-- `‖z + j‖ ≤ (1/2 + j) + t` on the critical line. -/
private lemma norm_add_le_of_sOf {t : ℝ} (ht : 0 ≤ t) (j : ℝ) (hj : 0 ≤ j) :
    ‖sOf t + j‖ ≤ 1 / 2 + j + t := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  have hre : (sOf t + j).re = 1 / 2 + j := by simp [sOf]
  have him : (sOf t + j).im = t := by simp [sOf]
  rw [hre, him, abs_of_nonneg (by linarith), abs_of_nonneg ht]

/-- **The remainder at `N = 30` on the critical line**, for `0 < t ≤ T`:
`‖ζ(1/2+it) - M_30‖ ≤ (1/2+T)(3/2+T)(5/2+T)(7/2+T) / (24389 · 5 · (7/2) · 720)`,
from `zeta_em4_error`, `‖z‖ ≤ |Re z| + |Im z|` and `29^{-7/2} ≤ 1/(29³ · 5)`. -/
theorem em30_bound {t T : ℝ} (ht : 0 < t) (hT : t ≤ T) :
    ‖riemannZeta (sOf t) - (∑ i ∈ range 30, (i : ℂ) ^ (-sOf t) + ((30 : ℕ) : ℂ) ^ (1 - sOf t)
        / (sOf t - 1) + ((30 : ℕ) : ℂ) ^ (-sOf t) / 2
        + sOf t / 12 * ((30 : ℕ) : ℂ) ^ (-sOf t - 1))‖
      ≤ (1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T) / (24389 * 5 * (7 / 2) * 720) := by
  have hQP : sOf t ∈ QP := ⟨by simp [sOf], by simp [sOf, ht]⟩
  have h := zeta_em4_error hQP (N := 30) (by norm_num)
  refine h.trans ?_
  have hre : (sOf t).re = 1 / 2 := sOf_re t
  rw [hre]
  -- the four norms
  have e0 : ‖sOf t‖ ≤ 1 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 0 le_rfl; simp at this; linarith
  have e1 : ‖sOf t + 1‖ ≤ 3 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 1 zero_le_one; push_cast at this; linarith
  have e2 : ‖sOf t + 2‖ ≤ 5 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 2 zero_le_two; push_cast at this; linarith
  have e3 : ‖sOf t + 3‖ ≤ 7 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 3 (by norm_num); push_cast at this; linarith
  have hT0 : 0 ≤ T := by linarith
  have hP : ‖P4 (sOf t)‖ ≤ (1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T) := by
    unfold P4
    rw [norm_mul, norm_mul, norm_mul]
    have a1 := mul_le_mul e0 e1 (norm_nonneg _) (by linarith)
    have a2 := mul_le_mul a1 e2 (norm_nonneg _) (mul_nonneg (by linarith) (by linarith))
    exact mul_le_mul a2 e3 (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  -- the power of 29
  have h29 : ((30 : ℕ) : ℝ) - 1 = 29 := by norm_num
  rw [h29]
  have hpow : (29 : ℝ) ^ (-(1 / 2 : ℝ) - 3) ≤ 1 / (24389 * 5) := by
    rw [show (-(1 / 2 : ℝ) - 3) = -(1 / 2) + (-3 : ℝ) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hs : (5 : ℝ) ≤ Real.sqrt 29 := Real.le_sqrt_of_sq_le (by norm_num)
    have hs0 : 0 < Real.sqrt 29 := by positivity
    rw [show (1 : ℝ) / (24389 * 5) = (5 : ℝ)⁻¹ * ((29 : ℝ) ^ 3)⁻¹ by norm_num]
    gcongr
  have hnn : 0 ≤ (29 : ℝ) ^ (-(1 / 2 : ℝ) - 3) := Real.rpow_nonneg (by norm_num) _
  have hQ0 : 0 ≤ (1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  calc ‖P4 (sOf t)‖ * ((29 : ℝ) ^ (-(1 / 2 : ℝ) - 3) / (1 / 2 + 3)) / 720
      ≤ ((1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T))
          * ((1 / (24389 * 5)) / (1 / 2 + 3)) / 720 :=
        div_le_div_of_nonneg_right (mul_le_mul hP
          (div_le_div_of_nonneg_right hpow (by norm_num)) (by positivity) hQ0) (by norm_num)
    _ = _ := by ring

end HardyFirstZero

end

section






/-!
# The term-box tables at `t = 1413/100` and `t = 707/50` (generated)

Generated by `hunts/hardy_first_zero/gen_boxes.py` from the lab's bit-exact rational
mirror of the interval layer; do not edit by hand. Every literal is checked by the
kernel against `dirichletTermBox2` itself (`decide +kernel`), so the mirror is not
trusted. Parameters: `nLog = 40`, `nExp = 24`, `p = 96`, `kE = 8`, `kL` the bit
length of `m`.
-/

open Complex ZetaLean ZetaLean.ComplexInterval

namespace HardyFirstZero



/- Term boxes `m^(-s)` at `s = 1/2 + i · 1413/100`, `1 ≤ m ≤ 30`. -/
set_option maxRecDepth 100000 in
def tA : ℕ → ComplexInterval
  | 1 => lit (79228162514192279999479885307 / 79228162514264337593543950336 : ℚ) (79228162514336395187608080645 / 79228162514264337593543950336 : ℚ)
      (-127271725469605983 / 4951760157141521099596496896 : ℚ) (127271725469605983 / 4951760157141521099596496896 : ℚ) (by norm_num) (by norm_num)
  | 2 => lit (-3265242190802629529759108251 / 4951760157141521099596496896 : ℚ) (-52243875041974136066060479175 / 79228162514264337593543950336 : ℚ)
      (20226922343841466287171781983 / 79228162514264337593543950336 : ℚ) (10113461177369513466105374921 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-2810341521717817063327738697 / 4951760157141521099596496896 : ℚ) (-44965464340557772098093879997 / 79228162514264337593543950336 : ℚ)
      (-8394894967397569280129677265 / 79228162514264337593543950336 : ℚ) (-2098723740118738348761116551 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (29286228761137521261720263453 / 79228162514264337593543950336 : ℚ) (14643114387228614781478272717 / 39614081257132168796771975168 : ℚ)
      (-3334460785594491179487753267 / 9903520314283042199192993792 : ℚ) (-13337843135710095928822016273 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (-6480020957272638570240429575 / 19807040628566084398385987584 : ℚ) (-6480020954998386017633865585 / 19807040628566084398385987584 : ℚ)
      (1509824080949385872639306687 / 4951760157141521099596496896 : ℚ) (24157185304296327605610911977 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (31793908997839001620103519953 / 79228162514264337593543950336 : ℚ) (7948477250464484688790543947 / 19807040628566084398385987584 : ℚ)
      (-2971993148452365699435427995 / 39614081257132168796771975168 : ℚ) (-371499143305010589856994501 / 4951760157141521099596496896 : ℚ) (by norm_num) (by norm_num)
  | 7 => lit (-21317581505885999169984919827 / 79228162514264337593543950336 : ℚ) (-333087210897608084135300649 / 1237940039285380274899124224 : ℚ)
      (-5257670220961567324690999233 / 19807040628566084398385987584 : ℚ) (-657208777356658089723942751 / 2475880078570760549798248448 : ℚ) (by norm_num) (by norm_num)
  | 8 => lit (-12501350663933768525959970973 / 79228162514264337593543950336 : ℚ) (-12501350647367668182453120639 / 79228162514264337593543950336 : ℚ)
      (25066989214751116014483957939 / 79228162514264337593543950336 : ℚ) (6266747307830664909171501735 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 9 => lit (12315183515039557416621989055 / 39614081257132168796771975168 : ℚ) (24630367039491270932123861487 / 79228162514264337593543950336 : ℚ)
      (9528943698987775562627519059 / 79228162514264337593543950336 : ℚ) (4764471854197783622467201843 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 10 => lit (10924652059946820146233864017 / 79228162514264337593543950336 : ℚ) (10924652072445832441435057193 / 79228162514264337593543950336 : ℚ)
      (-11273443917600810623206292611 / 39614081257132168796771975168 : ℚ) (-5636721955674829751448827293 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 11 => lit (-9322904587353814025539704965 / 39614081257132168796771975168 : ℚ) (-18645809162329602899033380971 / 79228162514264337593543950336 : ℚ)
      (-14932495201536062751724150377 / 79228162514264337593543950336 : ℚ) (-14932495189161650508252836507 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 12 => lit (-19447736907777523150173768459 / 79228162514264337593543950336 : ℚ) (-9723868448343488631356348513 / 39614081257132168796771975168 : ℚ)
      (6018250171982964569207058761 / 39614081257132168796771975168 : ℚ) (12036500355059750506597104363 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 13 => lit (2508751648508056559818294835 / 79228162514264337593543950336 : ℚ) (1254375829488090205946553427 / 39614081257132168796771975168 : ℚ)
      (10915128773364434099717926463 / 39614081257132168796771975168 : ℚ) (21830257557196204194094237117 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 14 => lit (303533760181170284091189521 / 1237940039285380274899124224 : ℚ) (9713080329056459277575744473 / 39614081257132168796771975168 : ℚ)
      (4212739364933333364627369355 / 39614081257132168796771975168 : ℚ) (8425478736381005853857128251 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 15 => lit (17270445186724315440204817955 / 79228162514264337593543950336 : ℚ) (2158805649206432200755960931 / 9903520314283042199192993792 : ℚ)
      (-10963811929913875974417200499 / 79228162514264337593543950336 : ℚ) (-2740952980745706466260405277 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 16 => lit (460981776653402268759530055 / 19807040628566084398385987584 : ℚ) (1843927120890014507609315521 / 79228162514264337593543950336 : ℚ)
      (-19721024099737660944201543731 / 79228162514264337593543950336 : ℚ) (-9860512042730227019971535763 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 17 => lit (-6642651859712205702896121405 / 39614081257132168796771975168 : ℚ) (-13285303707094064112453783269 / 79228162514264337593543950336 : ℚ)
      (-54231072982957590408883785 / 309485009821345068724781056 : ℚ) (-6941577335655042407421185873 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 18 => lit (-18674256420050032289326115507 / 79228162514264337593543950336 : ℚ) (-18674256410499862777271236395 / 79228162514264337593543950336 : ℚ)
      (2319736238216033248945605 / 39614081257132168796771975168 : ℚ) (2319741013301743663507873 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 19 => lit (-13121816715496002643082806605 / 79228162514264337593543950336 : ℚ) (-13121816703390005058668785595 / 79228162514264337593543950336 : ℚ)
      (12577428260108975104425183219 / 79228162514264337593543950336 : ℚ) (6288714136108893541659383513 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 20 => lit (-1447616668037912346476196885 / 79228162514264337593543950336 : ℚ) (-90476040986804564216737939 / 4951760157141521099596496896 : ℚ)
      (2207089049210356163794241097 / 9903520314283042199192993792 : ℚ) (17656712405932312486718751443 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 21 => lit (9870285624193137767395758969 / 79228162514264337593543950336 : ℚ) (9870285634634353209000411841 / 79228162514264337593543950336 : ℚ)
      (3548653511303924721552786975 / 19807040628566084398385987584 : ℚ) (14194614055654229392317933695 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 22 => lit (16107501478739551929958114721 / 79228162514264337593543950336 : ℚ) (16107501486288473893584337673 / 79228162514264337593543950336 : ℚ)
      (5086374161069364823645784621 / 79228162514264337593543950336 : ℚ) (5086374168616145798856530437 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 23 => lit (15669912468359363001750571505 / 79228162514264337593543950336 : ℚ) (15669912475649190390106859315 / 79228162514264337593543950336 : ℚ)
      (-1307939933489089836100573967 / 19807040628566084398385987584 : ℚ) (-5231759726664343546124252063 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 24 => lit (9751125784989309219083929427 / 79228162514264337593543950336 : ℚ) (9751125794029572229485176201 / 79228162514264337593543950336 : ℚ)
      (-12901994093742868224954652983 / 79228162514264337593543950336 : ℚ) (-12901994084699931033190401339 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 25 => lit (278566171037384316234909885 / 19807040628566084398385987584 : ℚ) (34820771683436132663244451 / 2475880078570760549798248448 : ℚ)
      (-7903203207750177628913217811 / 39614081257132168796771975168 : ℚ) (-15806406405779592180519663477 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 26 => lit (-7227554123299420357640871811 / 79228162514264337593543950336 : ℚ) (-1806888528491260054164433191 / 19807040628566084398385987584 : ℚ)
      (-13754615640329481701036763897 / 79228162514264337593543950336 : ℚ) (-3438653907749275415353056349 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 27 => lit (-1621142938454124551316786593 / 9903520314283042199192993792 : ℚ) (-12969143499546487233193728831 / 79228162514264337593543950336 : ℚ)
      (-8017890390053030419124342669 / 79228162514264337593543950336 : ℚ) (-1002236297746113818463152431 / 9903520314283042199192993792 : ℚ) (by norm_num) (by norm_num)
  | 28 => lit (-14960834337526044813516483213 / 79228162514264337593543950336 : ℚ) (-14960834331241806210629187449 / 79228162514264337593543950336 : ℚ)
      (-149089079523256750184705957 / 19807040628566084398385987584 : ℚ) (-298178155904524742948074475 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 29 => lit (-6604506116562973888698852869 / 39614081257132168796771975168 : ℚ) (-3302253056575471610305984323 / 19807040628566084398385987584 : ℚ)
      (6478717454088944482358833461 / 79228162514264337593543950336 : ℚ) (1619679365228822316810575425 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 30 => lit (-4294626978079917572585867539 / 39614081257132168796771975168 : ℚ) (-8589253949239917517701433811 / 79228162514264337593543950336 : ℚ)
      (2909697589187446226696481233 / 19807040628566084398385987584 : ℚ) (11638790363672308667189496331 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

def klog (m : ℕ) : ℕ := if m < 2 then 1 else if m < 4 then 2 else if m < 8 then 3 else if m < 16 then 4 else 5

theorem tmem {m : ℕ} {q : ℚ} {T : ComplexInterval} (hm : 0 < m)
    (h : dirichletTermBox2 40 24 96 (klog m) 8 m (ptBox q) = T)
    (h0 : 0 < (m : ℚ) / 2 ^ klog m) (h2 : (m : ℚ) / 2 ^ klog m < 2)
    (hb : normBound ((ptBox q).neg.mul
      { re := Interval.logQ 40 (klog m) (m : ℚ), im := Interval.exact 0 }) ≤ 2 ^ 8) :
    T.contains ((m : ℂ) ^ (-sOf (q : ℝ))) := by
  rw [← h]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) hm (ptBox_contains _) h0 h2 hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tA_mem : ∀ m < 31,
    (tA m).contains ((m : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (sOf_ne_zero _))]
    exact contains_zero
  all_goals refine tmem ?_ ?_ ?_ ?_ ?_
  all_goals first | decide +kernel | norm_num [klog]

/- `c_30(s)` at `s = 1/2 + i · 1413/100`, exactly. -/
set_option maxRecDepth 100000 in
def cA : ComplexInterval := ComplexInterval.exact (613663909 / 1439329680 : ℚ) (-16642146167 / 7996276000 : ℚ)

/- The remainder bound at `t = 1413/100`, rounded up. -/
set_option maxRecDepth 100000 in
def epsA : ℚ := (1091 / 5000000 : ℚ)

/- Term boxes `m^(-s)` at `s = 1/2 + i · 707/50`, `1 ≤ m ≤ 30`. -/
set_option maxRecDepth 100000 in
def tB : ℕ → ComplexInterval
  | 1 => lit (19807040628548069999869962033 / 19807040628566084398385987584 : ℚ) (19807040628584098796902029455 / 19807040628566084398385987584 : ℚ)
      (-509447189848613879 / 19807040628566084398385987584 : ℚ) (509447189848613879 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 2 => lit (-52102418802217544929411817195 / 79228162514264337593543950336 : ℚ) (-52102418791318782370261627953 / 79228162514264337593543950336 : ℚ)
      (20588560488644666406399026943 / 79228162514264337593543950336 : ℚ) (20588560499573437056816994415 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-45054976316221652535070984349 / 79228162514264337593543950336 : ℚ) (-11263744077328714113993511753 / 19807040628566084398385987584 : ℚ)
      (-3950201091065087846429853093 / 39614081257132168796771975168 : ℚ) (-7900402175227813652542631255 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (28913622984895495417012846499 / 79228162514264337593543950336 : ℚ) (28913622998293848857028606879 / 79228162514264337593543950336 : ℚ)
      (-3384887922142683280078172095 / 9903520314283042199192993792 : ℚ) (-13539551681863565463661458901 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (-12763974380104333091560810239 / 39614081257132168796771975168 : ℚ) (-6381987187773543870169723837 / 19807040628566084398385987584 : ℚ)
      (24571206302948865428536800967 / 79228162514264337593543950336 : ℚ) (24571206312072504565518433227 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (31682309334085611673573318869 / 79228162514264337593543950336 : ℚ) (31682309338167890308350463209 / 79228162514264337593543950336 : ℚ)
      (-3256336043819667195975183165 / 39614081257132168796771975168 : ℚ) (-6512672083551005607389813323 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 7 => lit (-21722757938796638947908139315 / 79228162514264337593543950336 : ℚ) (-21722757930357543254267192679 / 79228162514264337593543950336 : ℚ)
      (-20611904502752908545577289797 / 79228162514264337593543950336 : ℚ) (-5152976123579920220465894481 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 8 => lit (-5988716049416538909879488001 / 39614081257132168796771975168 : ℚ) (-2924177754446455226733853 / 19342813113834066795298816 : ℚ)
      (25321509374824247487262381591 / 79228162514264337593543950336 : ℚ) (25321509391449899420848355207 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 9 => lit (12416888598394929724876455061 / 39614081257132168796771975168 : ℚ) (12416888603051538850186663183 / 39614081257132168796771975168 : ℚ)
      (4492751334138960756849434427 / 39614081257132168796771975168 : ℚ) (2246375669396735794218237111 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 10 => lit (10402640714621139047655451441 / 79228162514264337593543950336 : ℚ) (10402640727204111561923502501 / 79228162514264337593543950336 : ℚ)
      (-22792438216592829794968686439 / 79228162514264337593543950336 : ℚ) (-11396219102003354625558699801 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 11 => lit (-18998480136355880535815718399 / 79228162514264337593543950336 : ℚ) (-9499240062017313842229928017 / 39614081257132168796771975168 : ℚ)
      (-14481138257363592472740285749 / 79228162514264337593543950336 : ℚ) (-14481138245045928646571634397 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 12 => lit (-9571333971274056651496445741 / 39614081257132168796771975168 : ℚ) (-19142667931397086712552232971 / 79228162514264337593543950336 : ℚ)
      (12515992785131429803592227529 / 79228162514264337593543950336 : ℚ) (12515992796285793165851276487 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 13 => lit (1533900050281223339636314663 / 39614081257132168796771975168 : ℚ) (3067800110978245456195779985 / 79228162514264337593543950336 : ℚ)
      (21758735761288913011656695103 / 79228162514264337593543950336 : ℚ) (10879367885851872993230130895 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 14 => lit (9820861827136840558059829643 / 39614081257132168796771975168 : ℚ) (9820861830342796529043916381 / 39614081257132168796771975168 : ℚ)
      (7909936876045922188969444617 / 79228162514264337593543950336 : ℚ) (7909936882454279382381029425 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 15 => lit (8483621829692995201277964159 / 39614081257132168796771975168 : ℚ) (8483621833212180685937140323 / 39614081257132168796771975168 : ℚ)
      (-5713713582029962601006094325 / 39614081257132168796771975168 : ℚ) (-5713713578508806450375522777 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 16 => lit (648252788682980629325666073 / 39614081257132168796771975168 : ℚ) (648252795867362252736296913 / 39614081257132168796771975168 : ℚ)
      (-19764562530320137554833580861 / 79228162514264337593543950336 : ℚ) (-19764562515950812746370049819 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 17 => lit (-13673258724548789256947949009 / 79228162514264337593543950336 : ℚ) (-6836629356122336767097860843 / 39614081257132168796771975168 : ℚ)
      (-6750616170729548768231733105 / 39614081257132168796771975168 : ℚ) (-13501232329158283138096275001 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 18 => lit (-18666322414396136147158896733 / 79228162514264337593543950336 : ℚ) (-18666322404692843922810124981 / 79228162514264337593543950336 : ℚ)
      (272158908471728063839736421 / 39614081257132168796771975168 : ℚ) (544317826646968826909719155 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 19 => lit (-1593230976365015409721345515 / 9903520314283042199192993792 : ℚ) (-12745847798742496691553992307 / 79228162514264337593543950336 : ℚ)
      (6479142287466424986139725927 / 39614081257132168796771975168 : ℚ) (6479142293556639294200055881 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 20 => lit (-918098422434097187552906877 / 79228162514264337593543950336 : ℚ) (-918098410206275360187514415 / 79228162514264337593543950336 : ℚ)
      (17692150289068233650254562001 / 79228162514264337593543950336 : ℚ) (17692150301296325500845800765 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 21 => lit (10297802986743819629813747129 / 79228162514264337593543950336 : ℚ) (10297802997088473325891984835 / 79228162514264337593543950336 : ℚ)
      (13887579337057855464873473665 / 79228162514264337593543950336 : ℚ) (6943789673699870444561206687 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 22 => lit (16257004049898416571997203825 / 79228162514264337593543950336 : ℚ) (8128502028654862829492606717 / 39614081257132168796771975168 : ℚ)
      (2293067013907989318897706029 / 39614081257132168796771975168 : ℚ) (4586134035225301759076074693 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 23 => lit (7749097827035240068581143253 / 39614081257132168796771975168 : ℚ) (15498195661485835396075869609 / 79228162514264337593543950336 : ℚ)
      (-5720436884682049260137957953 / 79228162514264337593543950336 : ℚ) (-2860218438632182881705038353 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 24 => lit (1167029821197964808984575009 / 9903520314283042199192993792 : ℚ) (9336238578705569731967353105 / 79228162514264337593543950336 : ℚ)
      (-13205322981596661566291477101 / 79228162514264337593543950336 : ℚ) (-13205322972472211215672897773 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 25 => lit (302493370775299921552278135 / 39614081257132168796771975168 : ℚ) (604986751294126187280806715 / 79228162514264337593543950336 : ℚ)
      (-15834079089307039768670138943 / 79228162514264337593543950336 : ℚ) (-15834079079563326575189763961 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 26 => lit (-3835888871954840377443492203 / 39614081257132168796771975168 : ℚ) (-7671777734611668975038908757 / 79228162514264337593543950336 : ℚ)
      (-13511876859547694243148558887 / 79228162514264337593543950336 : ℚ) (-211123075785184027314799233 / 1237940039285380274899124224 : ℚ) (by norm_num) (by norm_num)
  | 27 => lit (-13226309000949170124124903827 / 79228162514264337593543950336 : ℚ) (-13226308992948677144182405039 / 79228162514264337593543950336 : ℚ)
      (-7586171619248705895802188555 / 79228162514264337593543950336 : ℚ) (-7586171611250544906760376943 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 28 => lit (-14972397294536110035786693863 / 79228162514264337593543950336 : ℚ) (-14972397288371110704899637901 / 79228162514264337593543950336 : ℚ)
      (-97591919425428102254212389 / 79228162514264337593543950336 : ℚ) (-97591913260472389261558607 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 29 => lit (-6491703971822442552708985645 / 39614081257132168796771975168 : ℚ) (-6491703968390205539153607123 / 39614081257132168796771975168 : ℚ)
      (1729936815850884553976292307 / 19807040628566084398385987584 : ℚ) (216242102195949910003092943 / 2475880078570760549798248448 : ℚ) (by norm_num) (by norm_num)
  | 30 => lit (-8188504433911391641142113715 / 79228162514264337593543950336 : ℚ) (-1023563053374373511520145439 / 9903520314283042199192993792 : ℚ)
      (5962070102381763385956261599 / 39614081257132168796771975168 : ℚ) (5962070105841239484579370171 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tB_mem : ∀ m < 31,
    (tB m).contains ((m : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (sOf_ne_zero _))]
    exact contains_zero
  all_goals refine tmem ?_ ?_ ?_ ?_ ?_
  all_goals first | decide +kernel | norm_num [klog]

/- `c_30(s)` at `s = 1/2 + i · 707/50`, exactly. -/
set_option maxRecDepth 100000 in
def cB : ComplexInterval := ComplexInterval.exact (76835557 / 180170640 : ℚ) (-9367582441 / 4504266000 : ℚ)

/- The remainder bound at `t = 707/50`, rounded up. -/
set_option maxRecDepth 100000 in
def epsB : ℚ := (547 / 2500000 : ℚ)

end HardyFirstZero

end

section






/-!
# A zero of zeta on the critical line between 14.13 and 14.14 (hunt `hardy_first_zero`)

The assembly. `Boxes.lean` encloses every term `m^{-s}`, `1 ≤ m ≤ 30`, at the two
endpoints in a kernel-checked rational rectangle; `main_eq` regroups the order-4
main term around `30^{-s}`; `em30_bound` bounds the remainder; the rectangles,
inflated by that bound, contain `ζ(1/2 + 14.13i)` and `ζ(1/2 + 14.14i)`; one interval
product shows `Re(ζ_a · conj ζ_b) < 0`; and `first_zero_on_line_of_zeta_product`
(`Phase.lean`, which also carries the phase lemma) turns that into the zero.
-/

open Complex Finset ZetaLean ZetaLean.ComplexInterval
open scoped ComplexConjugate

namespace HardyFirstZero



/- The rectangle for the order-4 main term at `t = 1413/100`. -/
set_option maxRecDepth 100000 in
def MA : ComplexInterval := (sumBoxes tA 30).add ((tA 30).mul cA)

/- The rectangle for the order-4 main term at `t = 707/50`. -/
set_option maxRecDepth 100000 in
def MB : ComplexInterval := (sumBoxes tB 30).add ((tB 30).mul cB)

set_option maxRecDepth 100000 in
lemma cA_mem : cA.contains (((30 : ℕ) : ℂ) / (sOf ((1413 / 100 : ℚ) : ℝ) - 1) + 1 / 2
    + sOf ((1413 / 100 : ℚ) : ℝ) / (12 * ((30 : ℕ) : ℂ))) := by
  have h := contains_exact (613663909 / 1439329680 : ℚ) (-16642146167 / 7996276000 : ℚ)
  unfold cA
  convert h using 1
  apply Complex.ext <;>
    simp [sOf, Complex.div_re, Complex.div_im, Complex.normSq] <;> norm_num

set_option maxRecDepth 100000 in
lemma cB_mem : cB.contains (((30 : ℕ) : ℂ) / (sOf ((707 / 50 : ℚ) : ℝ) - 1) + 1 / 2
    + sOf ((707 / 50 : ℚ) : ℝ) / (12 * ((30 : ℕ) : ℂ))) := by
  have h := contains_exact (76835557 / 180170640 : ℚ) (-9367582441 / 4504266000 : ℚ)
  unfold cB
  convert h using 1
  apply Complex.ext <;>
    simp [sOf, Complex.div_re, Complex.div_im, Complex.normSq] <;> norm_num

/- `ζ(1/2 + 14.13i)` lies in `MA` inflated by `epsA`. -/
set_option maxRecDepth 100000 in
theorem zetaA_mem : (MA.inflate epsA).contains (riemannZeta (sOf ((1413 / 100 : ℚ) : ℝ))) := by
  set s := sOf ((1413 / 100 : ℚ) : ℝ)
  have hM : MA.contains (∑ i ∈ range 30, (i : ℂ) ^ (-s) + ((30 : ℕ) : ℂ) ^ (1 - s) / (s - 1)
      + ((30 : ℕ) : ℂ) ^ (-s) / 2 + s / 12 * ((30 : ℕ) : ℂ) ^ (-s - 1)) := by
    rw [main_eq s (by norm_num)]
    exact contains_add (contains_sumBoxes fun m hm => tA_mem m (by omega))
      (contains_mul (tA_mem 30 (by norm_num)) cA_mem)
  refine contains_inflate hM ((em30_bound (T := 1413 / 100) (by norm_num) (by norm_num)).trans ?_)
  simp only [epsA]
  norm_num

/- `ζ(1/2 + 14.14i)` lies in `MB` inflated by `epsB`. -/
set_option maxRecDepth 100000 in
theorem zetaB_mem : (MB.inflate epsB).contains (riemannZeta (sOf ((707 / 50 : ℚ) : ℝ))) := by
  set s := sOf ((707 / 50 : ℚ) : ℝ)
  have hM : MB.contains (∑ i ∈ range 30, (i : ℂ) ^ (-s) + ((30 : ℕ) : ℂ) ^ (1 - s) / (s - 1)
      + ((30 : ℕ) : ℂ) ^ (-s) / 2 + s / 12 * ((30 : ℕ) : ℂ) ^ (-s - 1)) := by
    rw [main_eq s (by norm_num)]
    exact contains_add (contains_sumBoxes fun m hm => tB_mem m (by omega))
      (contains_mul (tB_mem 30 (by norm_num)) cB_mem)
  refine contains_inflate hM ((em30_bound (T := 707 / 50) (by norm_num) (by norm_num)).trans ?_)
  simp only [epsB]
  norm_num

/- The interval product decides the sign: its upper end is negative. -/
set_option maxRecDepth 100000 in
theorem product_hi_neg :
    (((MA.inflate epsA).re.mul (MB.inflate epsB).re).add
      ((MA.inflate epsA).im.mul (MB.inflate epsB).im)).hi < 0 := by
  decide +kernel

/- **`hX` at the planned endpoints**: `Re(ζ(1/2 + 14.13i) · conj ζ(1/2 + 14.14i)) < 0`. -/
set_option maxRecDepth 100000 in
theorem zeta_product_re_neg :
    (riemannZeta (sOf (1413 / 100)) * conj (riemannZeta (sOf (707 / 50)))).re < 0 := by
  have ha : ((1413 / 100 : ℚ) : ℝ) = 1413 / 100 := by norm_num
  have hb : ((707 / 50 : ℚ) : ℝ) = 707 / 50 := by norm_num
  have hA := zetaA_mem
  have hB := zetaB_mem
  rw [ha] at hA
  rw [hb] at hB
  set z := riemannZeta (sOf (1413 / 100))
  set w := riemannZeta (sOf (707 / 50))
  have hre : (z * conj w).re = z.re * w.re + z.im * w.im := by
    simp [Complex.mul_re]
  have hc := Interval.contains_add (Interval.contains_mul hA.1 hB.1)
    (Interval.contains_mul hA.2 hB.2)
  rw [hre]
  have hneg : ((((MA.inflate epsA).re.mul (MB.inflate epsB).re).add
      ((MA.inflate epsA).im.mul (MB.inflate epsB).im)).hi : ℝ) < 0 := by
    exact_mod_cast product_hi_neg
  exact lt_of_le_of_lt hc.2 hneg

/- `ζ` has a zero `1/2 + it` with `14.13 < t < 14.14`. No minimality is asserted. -/
set_option maxRecDepth 100000 in
theorem first_zero_on_line :
    ∃ t ∈ Set.Ioo (1413 / 100 : ℝ) (707 / 50), riemannZeta (1 / 2 + t * I) = 0 :=
  first_zero_on_line_of_zeta_product zeta_product_re_neg

end HardyFirstZero



/-!
Landau oscillation proof of `SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes.R2.H2`.
Adapts the holomorphic logarithm and Landau ball/Tonelli engine from the merged
`ChebyshevBias.littlewood_mod_four_sign_changes.R1.H2` proof in this repository, and uses the
MIT-licensed critical-line zeta zero `HardyFirstZero.first_zero_on_line` by Thomas Lince (@teal-sea).
-/

namespace SkewesH2Proof

open Complex Filter MeasureTheory Set Topology ArithmeticFunction
open scoped BigOperators Nat

/-! ### Section 1: Regularized zeta `(s - 1) * ζ(s)` and real-axis nonvanishing -/

noncomputable def zetaReg (s : ℂ) : ℂ :=
  Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1 s

lemma zetaReg_one : zetaReg 1 = 1 := by
  simp [zetaReg]

lemma zetaReg_of_ne_one {s : ℂ} (hs : s ≠ 1) : zetaReg s = (s - 1) * riemannZeta s := by
  simp [zetaReg, hs]

lemma zetaReg_differentiable : Differentiable ℂ zetaReg := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · have h1 : DifferentiableAt ℂ (fun z : ℂ => (z - 1) * riemannZeta z) s :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact zetaReg_of_ne_one hz
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ 1 := hz
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) z :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz')
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz')
        fun w hw => zetaReg_of_ne_one hw)
    · change ContinuousAt (Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1) 1
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one

lemma zetaReg_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaReg s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hne
  · simp [zetaReg]
  · rw [zetaReg_of_ne_one hne]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_le_re hs)

noncomputable def etaTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)

lemma etaTerm_eq_integral (k : ℕ) (s : ℂ) :
    etaTerm k s = s * ∫ t in ((2 * k + 1 : ℕ) : ℝ)..((2 * k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1)) := by
  have ha : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hab : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hderiv : ∀ t ∈ Set.uIcc ((2 * k + 1 : ℕ) : ℝ) ((2 * k + 2 : ℕ) : ℝ),
      HasDerivAt (fun u : ℝ => -((u : ℂ) ^ (-s))) (s * (t : ℂ) ^ (-(s + 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1) * 1) t :=
      ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [htpos]))).comp_ofReal
    have h3 := h2.neg
    refine h3.congr_deriv ?_
    have hexp : -s - 1 = -(s + 1) := by ring
    rw [hexp]; ring
  have hcont : ContinuousOn (fun t : ℝ => s * (t : ℂ) ^ (-(s + 1)))
      (Set.uIcc ((2 * k + 1 : ℕ) : ℝ) ((2 * k + 2 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.mul fun t ht => ?_
    exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]; unfold etaTerm; simp only [Complex.ofReal_natCast]; ring

lemma norm_etaTerm_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖etaTerm k s‖ ≤ ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  rw [etaTerm_eq_integral, norm_mul]
  have ha : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hab : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hlen : |((2 * k + 2 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ)| = 1 := by
    have : ((2 * k + 2 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [this, abs_one]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)))
    (a := ((2 * k + 1 : ℕ) : ℝ)) (b := ((2 * k + 2 : ℕ) : ℝ))
    (f := fun t : ℝ => (t : ℂ) ^ (-(s + 1))) fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      have htpos : 0 < t := lt_trans ha ht.1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
      exact Real.rpow_le_rpow_of_nonpos ha ht.1.le (by linarith)
  rw [hlen, mul_one] at hbd
  exact hbd

lemma summable_etaTerm_bound {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-(δ + 1)))) := by
    have := Real.summable_nat_rpow_inv.mpr (show 1 < δ + 1 by linarith)
    refine this.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  exact h1.comp_injective (fun a b h => by omega)

lemma etaSum_differentiableOn :
    DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, etaTerm k s) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hre0 : 0 < s₀.re := hs₀
  set δ := s₀.re / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  let U : Set ℂ := Metric.ball s₀ δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_mem : s₀ ∈ U := Metric.mem_ball_self hδ
  have hM : Summable (fun k : ℕ => (‖s₀‖ + δ) * ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1))) :=
    (summable_etaTerm_bound hδ).mul_left (‖s₀‖ + δ)
  have hdiff_k : ∀ k : ℕ, DifferentiableOn ℂ (etaTerm k) U := by
    intro k z _
    have h1 : 0 < (((2 * k + 1 : ℕ) : ℂ)).re := by simp; positivity
    have h2 : 0 < (((2 * k + 2 : ℕ) : ℂ)).re := by simp; positivity
    exact (((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).sub
      ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2))).differentiableWithinAt
  have hbd : ∀ k : ℕ, ∀ z ∈ U, ‖etaTerm k z‖ ≤ (‖s₀‖ + δ) * ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) := by
    intro k z hz
    have hdist : ‖z - s₀‖ < δ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
    have hzre : δ < z.re := by
      have h1 := Complex.abs_re_le_norm (z - s₀)
      simp only [Complex.sub_re] at h1
      have hlt := (abs_lt.mp (lt_of_le_of_lt h1 hdist)).1
      linarith [hδ_def]
    have hznorm : ‖z‖ ≤ ‖s₀‖ + δ := by
      calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ ‖s₀‖ + δ := by linarith
    have hpow : ((2 * k + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)) (by linarith)
    exact (norm_etaTerm_le k (lt_trans hδ hzre)).trans
      (mul_le_mul hznorm hpow (Real.rpow_nonneg (by positivity) _) (by positivity))
  have hhol : DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, etaTerm k s) U :=
    differentiableOn_tsum_of_summable_norm hM hdiff_k hU_open hbd
  exact (hhol.differentiableAt (hU_open.mem_nhds hU_mem)).differentiableWithinAt

lemma eta_eq_tsum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = ∑' k : ℕ, etaTerm k s := by
  have hζ : riemannZeta s = ∑' n : ℕ, (n : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    refine tsum_congr fun n => ?_
    rw [one_div, Complex.cpow_neg]
  have hsum_all : Summable (fun n : ℕ => (n : ℂ) ^ (-s)) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-s.re))) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hs
    refine Summable.of_norm_bounded h1 fun n => ?_
    rcases n with _ | n
    · rw [Nat.cast_zero, Nat.cast_zero, Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this; linarith),
        norm_zero]; exact Real.rpow_nonneg (le_refl 0) _
    · rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  have hsum_odd : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) :=
    hsum_all.comp_injective (fun a b h => by omega)
  have hsum_even : Summable (fun k : ℕ => ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) :=
    hsum_all.comp_injective (fun a b h => by omega)
  have h0 : ((0 : ℕ) : ℂ) ^ (-s) = 0 := by
    rw [Nat.cast_zero]
    exact Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this; linarith)
  have hsplit : ∑' n : ℕ, (n : ℂ) ^ (-s) =
      (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) + (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) := by
    rw [hsum_all.tsum_eq_zero_add, h0, zero_add]
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
      hsum_all.comp_injective Nat.succ_injective
    have heven_odd := tsum_even_add_odd
      (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s))
      (hshift.comp_injective (fun a b h => by omega))
      (hshift.comp_injective (fun a b h => by omega))
    rw [← heven_odd]
  have heven_eq : ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s) =
      (2 : ℂ) ^ (-s) * ∑' n : ℕ, (n : ℂ) ^ (-s) := by
    rw [hsum_all.tsum_eq_zero_add, h0, zero_add, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have h2 : ((2 * k + 2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) * (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have htsum_sub : ∑' k : ℕ, etaTerm k s =
      (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) - (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) :=
    hsum_odd.tsum_sub hsum_even
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [hζ, htsum_sub, h2pow]
  have hodd_eq : (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) =
      (∑' n : ℕ, (n : ℂ) ^ (-s)) - (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) := by
    rw [hsplit]; ring
  rw [hodd_eq, heven_eq]; ring

lemma zetaReg_real_ne_zero {σ : ℝ} (hσ : 0 < σ) : zetaReg (σ : ℂ) ≠ 0 := by
  by_cases h1 : 1 ≤ σ
  · exact zetaReg_ne_zero_of_one_le_re (by simp [h1])
  · push Not at h1
    let lhs : ℂ → ℂ := Function.update (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 1 (Real.log 2 : ℂ)
    have hlhs_diff : DifferentiableOn ℂ lhs {s : ℂ | 0 < s.re} := by
      intro s _
      rcases ne_or_eq s 1 with hs | rfl
      · have h1' : DifferentiableAt ℂ (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) s :=
          ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
            ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp)))).mul
            (differentiableAt_riemannZeta hs)
        exact (h1'.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hs)
          fun z hz => Function.update_of_ne (show z ≠ 1 from hz) _ _)).differentiableWithinAt
      · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt.differentiableWithinAt
        · filter_upwards [self_mem_nhdsWithin] with z hz
          have hz' : z ≠ 1 := hz
          have h1' : DifferentiableAt ℂ (fun w : ℂ => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w) z :=
            ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
              ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp)))).mul
              (differentiableAt_riemannZeta hz')
          exact h1'.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz')
            fun w hw => Function.update_of_ne (show w ≠ 1 from hw) _ _)
        · change ContinuousAt (Function.update (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 1 (Real.log 2 : ℂ)) 1
          rw [continuousAt_update_same]
          have hd : HasDerivAt (fun z : ℂ => -(2 : ℂ) ^ (1 - z)) (Real.log 2 : ℂ) 1 := by
            have hsub : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) 1 :=
              ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))).congr_deriv (by ring)
            have hc := (hsub.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).neg
            refine hc.congr_deriv ?_
            rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]; simp
          have hslope : Tendsto (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) / (z - 1)) (𝓝[≠] 1) (𝓝 (Real.log 2 : ℂ)) := by
            have h2' := hasDerivAt_iff_tendsto_slope.mp hd
            refine h2'.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with z hz
            simp only [slope_def_field, sub_self, Complex.cpow_zero, sub_neg_eq_add]
            ring
          have hprod := hslope.mul riemannZeta_residue_one
          rw [mul_one] at hprod
          refine hprod.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hz0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
          field_simp [hz0]
    have heq_all : ∀ s : ℂ, 0 < s.re → lhs s = ∑' k : ℕ, etaTerm k s := by
      have hopen : IsOpen {s : ℂ | 0 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
      have hconn : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
      have han1 : AnalyticOnNhd ℂ lhs {s : ℂ | 0 < s.re} := hlhs_diff.analyticOnNhd hopen
      have han2 : AnalyticOnNhd ℂ (fun s => ∑' k : ℕ, etaTerm k s) {s : ℂ | 0 < s.re} :=
        etaSum_differentiableOn.analyticOnNhd hopen
      have hev : lhs =ᶠ[𝓝 (2 : ℂ)] (fun s => ∑' k : ℕ, etaTerm k s) := by
        filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
        have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
        simp only [lhs, Function.update_of_ne hz1]
        exact eta_eq_tsum_of_one_lt_re hz
      exact fun s hs => han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn (by simp : (2 : ℂ) ∈ {s : ℂ | 0 < s.re}) hev hs
    have hσ_eq := heq_all (σ : ℂ) (by simp [hσ])
    have hσ_ne1 : (σ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp only [lhs, Function.update_of_ne hσ_ne1] at hσ_eq
    have hre_pos : 0 < (∑' k : ℕ, etaTerm k (σ : ℂ)).re := by
      have hterm_re : ∀ k : ℕ, (etaTerm k (σ : ℂ)).re =
          ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) := by
        intro k; unfold etaTerm
        rw [Complex.sub_re, ← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
          Complex.ofReal_re, Complex.ofReal_re]
      have hsumm : Summable (fun k : ℕ => etaTerm k (σ : ℂ)) := by
        refine Summable.of_norm_bounded (g := fun k => ‖(σ : ℂ)‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1)))
          ((summable_etaTerm_bound hσ).mul_left _) fun k => ?_
        have h1 := norm_etaTerm_le k (by rw [Complex.ofReal_re]; exact hσ)
        rw [Complex.ofReal_re] at h1
        exact h1
      rw [Complex.re_tsum hsumm]
      simp_rw [hterm_re]
      have hnn : ∀ k : ℕ, 0 ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) := fun k => by
        have hle : ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)) (by linarith)
        linarith
      have h0pos : 0 < ((2 * 0 + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * 0 + 2 : ℕ) : ℝ) ^ (-σ) := by
        have hlt : ((2 : ℝ) ^ (-σ)) < (1 : ℝ) ^ (-σ) := by
          rw [Real.one_rpow, Real.rpow_neg (by norm_num)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hσ)
        simpa using sub_pos.mpr hlt
      have hre_summ : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) := by
        simpa [hterm_re] using Complex.reCLM.summable hsumm
      exact lt_of_lt_of_le h0pos (hre_summ.le_tsum 0 fun k _ => hnn k)
    intro hzero
    rw [zetaReg_of_ne_one hσ_ne1] at hzero
    rcases mul_eq_zero.mp hzero with hsub | hζ0
    · exact hσ_ne1 (sub_eq_zero.mp hsub)
    · rw [hζ0, mul_zero] at hσ_eq
      rw [← hσ_eq, Complex.zero_re] at hre_pos
      exact lt_irrefl 0 hre_pos

lemma exists_zetaReg_zero_half : ∃ s : ℂ, s.re = 1 / 2 ∧ zetaReg s = 0 := by
  obtain ⟨t, _, hzero⟩ := HardyFirstZero.first_zero_on_line
  refine ⟨1 / 2 + (t : ℂ) * I, by simp, ?_⟩
  have hne1 : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [zetaReg_of_ne_one hne1, hzero, mul_zero]

/-! ### Section 2: Holomorphic antiderivative and logarithm on convex open sets -/

lemma exists_holomorphic_antideriv_on_convex {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) {c : ℂ} (hc : c ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ F : ℂ → ℂ, F c = 0 ∧ ∀ z ∈ U, HasDerivAt F (f z) z := by
  let F : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..1, f (c + (t : ℂ) * (z - c)) * (z - c)
  refine ⟨F, by simp [F], fun z0 hz0 => ?_⟩
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp hU z0 hz0
  have hball_half : Metric.closedBall z0 (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let K : Set ℂ := (fun p : ℝ × ℂ => c + (p.1 : ℂ) * (p.2 - c)) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z0 (r / 2))
  have hK_sub : K ⊆ U := by
    rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    dsimp only
    have h1 : c + (t : ℂ) * (w - c) = (1 - t) • c + t • w := by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [h1]
    exact hconv hc (hball_half hw) (by linarith [ht.2]) ht.1 (by ring)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall z0 (r / 2))).image (by fun_prop)
  have hfc_cont : ContinuousOn f K := (hf.continuousOn).mono hK_sub
  have hdf_diff : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hdf_cont : ContinuousOn (deriv f) K := (hdf_diff.continuousOn).mono hK_sub
  obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn hfc_cont
  obtain ⟨M2, hM2⟩ := hK_comp.exists_bound_of_continuousOn hdf_cont
  let B : ℝ := max 0 M2 * (‖z0 - c‖ + r / 2) + max 0 M1
  let G : ℂ → ℝ → ℂ := fun z t => f (c + (t : ℂ) * (z - c)) * (z - c)
  let G' : ℂ → ℝ → ℂ := fun z t =>
    deriv f (c + (t : ℂ) * (z - c)) * (t : ℂ) * (z - c) + f (c + (t : ℂ) * (z - c))
  have hmemK : ∀ z ∈ Metric.ball z0 (r / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c + (t : ℂ) * (z - c) ∈ K := fun z hz t ht =>
    ⟨(t, z), ⟨ht, Metric.ball_subset_closedBall hz⟩, rfl⟩
  have hG_deriv : ∀ z ∈ Metric.ball z0 (r / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun w => G w t) (G' z t) z := by
    intro z hz t ht
    have hpt : c + (t : ℂ) * (z - c) ∈ U := hK_sub (hmemK z hz t ht)
    have hf_at : HasDerivAt f (deriv f (c + (t : ℂ) * (z - c))) (c + (t : ℂ) * (z - c)) :=
      (hf.differentiableAt (hU.mem_nhds hpt)).hasDerivAt
    have hin : HasDerivAt (fun w => c + (t : ℂ) * (w - c)) (t : ℂ) z := by
      have h1 := ((hasDerivAt_id z).sub_const c).const_mul (t : ℂ)
      simpa using h1.const_add c
    have hcomp := hf_at.comp z hin
    have hsub : HasDerivAt (fun w => w - c) 1 z := (hasDerivAt_id z).sub_const c
    have hmul := hcomp.mul hsub
    refine hmul.congr_deriv ?_
    dsimp [G']; ring
  have hG_bound : ∀ z ∈ Metric.ball z0 (r / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖G' z t‖ ≤ B := by
    intro z hz t ht
    have hpt := hmemK z hz t ht
    have h1 : ‖deriv f (c + (t : ℂ) * (z - c))‖ ≤ max 0 M2 :=
      le_trans (hM2 _ hpt) (le_max_right _ _)
    have h2 : ‖f (c + (t : ℂ) * (z - c))‖ ≤ max 0 M1 :=
      le_trans (hM1 _ hpt) (le_max_right _ _)
    have h3 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    have h4 : ‖z - c‖ ≤ ‖z0 - c‖ + r / 2 := by
      have hzdist : ‖z - z0‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z - c‖ = ‖(z - z0) + (z0 - c)‖ := by ring_nf
        _ ≤ ‖z - z0‖ + ‖z0 - c‖ := norm_add_le _ _
        _ ≤ ‖z0 - c‖ + r / 2 := by linarith
    dsimp [G']
    calc
      ‖deriv f (c + (t : ℂ) * (z - c)) * (t : ℂ) * (z - c) + f (c + (t : ℂ) * (z - c))‖
          ≤ ‖deriv f (c + (t : ℂ) * (z - c)) * (t : ℂ) * (z - c)‖ +
              ‖f (c + (t : ℂ) * (z - c))‖ := norm_add_le _ _
      _ = ‖deriv f (c + (t : ℂ) * (z - c))‖ * ‖(t : ℂ)‖ * ‖z - c‖ +
              ‖f (c + (t : ℂ) * (z - c))‖ := by rw [norm_mul, norm_mul]
      _ ≤ (max 0 M2) * 1 * (‖z0 - c‖ + r / 2) + max 0 M1 := by
            have hmul1 : ‖deriv f (c + (t : ℂ) * (z - c))‖ * ‖(t : ℂ)‖ ≤ max 0 M2 * 1 :=
              mul_le_mul h1 h3 (norm_nonneg _) (le_max_left _ _)
            exact add_le_add (mul_le_mul hmul1 h4 (norm_nonneg _) (by positivity)) h2
      _ = B := by dsimp [B]; ring
  have hcont_G : ∀ z ∈ Metric.ball z0 (r / 2), ContinuousOn (G z) (Set.Icc 0 1) := fun z hz =>
    (hfc_cont.comp (by fun_prop) (fun t ht => hmemK z hz t ht)).mul continuousOn_const
  have hcont_G' : ContinuousOn (G' z0) (Set.Icc 0 1) := by
    have hz0m : z0 ∈ Metric.ball z0 (r / 2) := Metric.mem_ball_self (by positivity)
    exact (((hdf_cont.comp (by fun_prop) (fun t ht => hmemK z0 hz0m t ht)).mul
      (Complex.continuous_ofReal.continuousOn)).mul continuousOn_const).add
      (hfc_cont.comp (by fun_prop) (fun t ht => hmemK z0 hz0m t ht))
  have hz0m : z0 ∈ Metric.ball z0 (r / 2) := Metric.mem_ball_self (by positivity)
  have hciB : IntervalIntegrable (fun _ : ℝ => B) volume 0 1 := intervalIntegrable_const
  have hdiff_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball z0 (r / 2)) (bound := fun _ => B)
    (Metric.isOpen_ball.mem_nhds hz0m)
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz0m) fun z hz =>
      ((hcont_G z hz).mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    ((hcont_G z0 hz0m).intervalIntegrable_of_Icc zero_le_one)
    ((hcont_G'.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht z hz =>
      hG_bound z hz t (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le zero_le_one] at ht)))
    hciB
    (Filter.Eventually.of_forall fun t ht z hz =>
      hG_deriv z hz t (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le zero_le_one] at ht)))).2
  have hftc_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (s : ℂ) * f (c + (s : ℂ) * (z0 - c))) (G' z0 t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpt : c + (t : ℂ) * (z0 - c) ∈ U := hK_sub (hmemK z0 hz0m t ht)
    have hf_at : HasDerivAt f (deriv f (c + (t : ℂ) * (z0 - c))) (c + (t : ℂ) * (z0 - c)) :=
      (hf.differentiableAt (hU.mem_nhds hpt)).hasDerivAt
    have hin : HasDerivAt (fun s : ℝ => c + (s : ℂ) * (z0 - c)) (z0 - c) t := by
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h1 := (h0.mul_const (z0 - c)).const_add c
      simpa using h1
    have hcomp := hf_at.comp t hin
    have hmul := (Complex.ofRealCLM.hasDerivAt (x := t)).mul hcomp
    refine hmul.congr_deriv ?_
    dsimp [G']; ring
  have hint_ftc : IntervalIntegrable (G' z0) volume 0 1 :=
    hcont_G'.intervalIntegrable_of_Icc zero_le_one
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_deriv hint_ftc
  have hval : ∫ t in (0 : ℝ)..1, G' z0 t = f z0 := by
    rw [heval]; simp
  exact hdiff_int.congr_deriv hval

lemma exists_holomorphic_log_on_convex {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) {c : ℂ} (hc : c ∈ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hne : ∀ z ∈ U, f z ≠ 0) (v0 : ℂ) (hv0 : Complex.exp v0 = f c) :
    ∃ L : ℂ → ℂ, L c = v0 ∧ (∀ z ∈ U, HasDerivAt L (deriv f z / f z) z) ∧
      ∀ z ∈ U, Complex.exp (L z) = f z := by
  have hld : DifferentiableOn ℂ (fun z => deriv f z / f z) U :=
    (hf.deriv hU).div hf hne
  obtain ⟨F, hFc, hFderiv⟩ := exists_holomorphic_antideriv_on_convex hU hconv hc hld
  let L : ℂ → ℂ := fun z => v0 + F z
  have hLderiv : ∀ z ∈ U, HasDerivAt L (deriv f z / f z) z := fun z hz =>
    (hFderiv z hz).const_add v0
  have hconst : ∀ z ∈ U, f z * Complex.exp (-L z) = 1 := by
    have hQd : ∀ z ∈ U, HasDerivAt (fun w => f w * Complex.exp (-L w)) 0 z := by
      intro z hz
      have hf' := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      have hE' : HasDerivAt (fun w => Complex.exp (-L w))
          (Complex.exp (-L z) * -(deriv f z / f z)) z := ((hLderiv z hz).neg).cexp
      have hmul : HasDerivAt (fun w => f w * Complex.exp (-L w))
          (deriv f z * Complex.exp (-L z) + f z * (Complex.exp (-L z) * -(deriv f z / f z))) z :=
        hf'.mul hE'
      have hzero : deriv f z * Complex.exp (-L z) +
          f z * (Complex.exp (-L z) * -(deriv f z / f z)) = 0 := by
        have hfz := hne z hz
        field_simp [hfz]; ring
      exact hmul.congr_deriv hzero
    intro z hz
    have hQeq := hconv.is_const_of_fderivWithin_eq_zero
      (f := fun w => f w * Complex.exp (-L w))
      (fun w hw => (hQd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen hU hw, (hQd w hw).hasFDerivAt.fderiv]; simp)
      hz hc
    rw [hQeq]
    simp [L, hFc, ← hv0, ← Complex.exp_add]
  refine ⟨L, by simp [L, hFc], hLderiv, fun z hz => ?_⟩
  have h1 := hconst z hz
  calc
    Complex.exp (L z) = 1 * Complex.exp (L z) := (one_mul _).symm
    _ = (f z * Complex.exp (-L z)) * Complex.exp (L z) := by rw [h1]
    _ = f z * (Complex.exp (-L z) * Complex.exp (L z)) := by ring
    _ = f z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

lemma exists_holomorphic_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) (hne : ∀ z ∈ Metric.ball c R, f z ≠ 0)
    (v0 : ℂ) (hv0 : Complex.exp v0 = f c) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball c R) ∧
      F c = v0 ∧ ∀ z ∈ Metric.ball c R, Complex.exp (F z) = f z := by
  obtain ⟨F, hFc, hFd, hFexp⟩ := exists_holomorphic_log_on_convex Metric.isOpen_ball
    (convex_ball c R) (Metric.mem_ball_self hR) hf hne v0 hv0
  exact ⟨F, fun z hz => (hFd z hz).differentiableAt.differentiableWithinAt, hFc, hFexp⟩

/-! ### Section 3: Mellin transforms of `piWeight` and `Real.logIntegral` -/

noncomputable def piWeight (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, vonMangoldt k / Real.log (k : ℝ)

noncomputable def Hfun (t : ℝ) : ℝ :=
  piWeight t + (Real.log 2)⁻¹ - Real.logIntegral t

lemma measurable_piWeight : Measurable piWeight := by
  have : piWeight = (fun n : ℕ => ∑ k ∈ Finset.Ioc 0 n, vonMangoldt k / Real.log (k : ℝ)) ∘ Nat.floor := rfl
  rw [this]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor

lemma hasDerivAt_logIntegral {x : ℝ} (hx : 1 < x) :
    HasDerivAt Real.logIntegral (1 / Real.log x) x := by
  have hcont : ContinuousOn (fun u : ℝ => 1 / Real.log u) (Set.Ioi (1 : ℝ)) := by
    refine continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_
    · intro u hu; exact (zero_lt_one.trans hu).ne'
    · intro u hu; exact (Real.log_pos hu).ne'
  have hint : IntervalIntegrable (fun u : ℝ => 1 / Real.log u) volume 2 x := by
    refine (hcont.mono ?_).intervalIntegrable
    intro u hu
    rcases le_total 2 x with h2x | hx2
    · rw [Set.uIcc_of_le h2x] at hu; exact lt_of_lt_of_le one_lt_two hu.1
    · rw [Set.uIcc_comm, Set.uIcc_of_le hx2] at hu; exact lt_of_lt_of_le hx hu.1
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint
    (by
      rw [← nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds hx)]
      exact hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi x)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hx))
  have heq : Real.logIntegral = fun u : ℝ => Real.logIntegralTwo + ∫ t in (2 : ℝ)..u, 1 / Real.log t :=
    funext fun _ => rfl
  rw [heq]
  exact hderiv.const_add Real.logIntegralTwo

lemma continuousOn_logIntegral_Ioi : ContinuousOn Real.logIntegral (Set.Ioi (1 : ℝ)) :=
  fun _ hx => (hasDerivAt_logIntegral hx).continuousAt.continuousWithinAt

lemma aestronglyMeasurable_Hfun {N : ℕ} (hN : 3 ≤ N) :
    AEStronglyMeasurable Hfun (volume.restrict (Set.Ioi (N : ℝ))) := by
  have hsub : Set.Ioi (N : ℝ) ⊆ Set.Ioi (1 : ℝ) := Set.Ioi_subset_Ioi (by exact_mod_cast (by omega : 1 ≤ N))
  have hli : AEStronglyMeasurable Real.logIntegral (volume.restrict (Set.Ioi (N : ℝ))) :=
    (continuousOn_logIntegral_Ioi.mono hsub).aestronglyMeasurable measurableSet_Ioi
  exact ((measurable_piWeight.aestronglyMeasurable).add aestronglyMeasurable_const).sub hli

lemma abs_piWeight_le {t : ℝ} (ht : 0 ≤ t) : |piWeight t| ≤ t := by
  have hnn : 0 ≤ piWeight t := Finset.sum_nonneg fun k _ =>
    div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg k)
  rw [abs_of_nonneg hnn]
  have hle : piWeight t ≤ (⌊t⌋₊ : ℝ) := by
    calc piWeight t ≤ ∑ _k ∈ Finset.Ioc 0 ⌊t⌋₊, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ioc.mp hk).1
          by_cases hk2 : k = 1
          · subst hk2; simp
          · have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
            exact (div_le_one hlogpos).mpr vonMangoldt_le_log
      _ = (⌊t⌋₊ : ℝ) := by simp
  exact hle.trans (Nat.floor_le ht)

lemma abs_logIntegral_le {t : ℝ} (ht : 2 ≤ t) :
    |Real.logIntegral t| ≤ (|Real.logIntegralTwo| + 2) * t := by
  have hcont : ContinuousOn (fun u : ℝ => 1 / Real.log u) (Set.Icc 2 t) := by
    refine continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_
    · intro u hu; exact ne_of_gt (by linarith [hu.1])
    · intro u hu; exact (Real.log_pos (by linarith [hu.1])).ne'
  have hint_nn : 0 ≤ ∫ u in (2 : ℝ)..t, 1 / Real.log u :=
    intervalIntegral.integral_nonneg ht fun u hu =>
      one_div_nonneg.mpr (Real.log_nonneg (by linarith [hu.1]))
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmono := intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable_of_Icc ht)
    (intervalIntegrable_const (μ := volume) (c := (2 : ℝ))) fun u hu => by
      have hlu : (1 / 2 : ℝ) < Real.log u := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hu.1)
      rw [div_le_iff₀ (by linarith)]; linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hint_le : |∫ u in (2 : ℝ)..t, 1 / Real.log u| ≤ 2 * t := by
    rw [abs_of_nonneg hint_nn]; linarith
  have h1 : |Real.logIntegralTwo| ≤ |Real.logIntegralTwo| * t :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  rw [Real.logIntegral]
  calc |Real.logIntegralTwo + ∫ u in (2 : ℝ)..t, 1 / Real.log u|
      ≤ |Real.logIntegralTwo| + |∫ u in (2 : ℝ)..t, 1 / Real.log u| := abs_add_le _ _
    _ ≤ |Real.logIntegralTwo| * t + 2 * t := add_le_add h1 hint_le
    _ = (|Real.logIntegralTwo| + 2) * t := by ring

lemma abs_Hfun_le {t : ℝ} (ht : 2 ≤ t) : |Hfun t| ≤ (|Real.logIntegralTwo| + 4) * t := by
  have h1 := abs_piWeight_le (by linarith : 0 ≤ t)
  have h2 := abs_logIntegral_le ht
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hinv : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have hinv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (by linarith)
  dsimp [Hfun]
  calc |piWeight t + (Real.log 2)⁻¹ - Real.logIntegral t|
      ≤ |piWeight t + (Real.log 2)⁻¹| + |Real.logIntegral t| := abs_sub _ _
    _ ≤ |piWeight t| + |(Real.log 2)⁻¹| + |Real.logIntegral t| := by gcongr; exact abs_add_le _ _
    _ = |piWeight t| + (Real.log 2)⁻¹ + |Real.logIntegral t| := by rw [abs_of_nonneg hinv_nn]
    _ ≤ t + 2 + (|Real.logIntegralTwo| + 2) * t := by linarith
    _ ≤ (|Real.logIntegralTwo| + 4) * t := by linarith

lemma riemannZeta_eq_exp_mul_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = Complex.exp (s * ∫ t in Set.Ioi (1 : ℝ),
      (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  have h1 : riemannZeta s = (1 : DirichletCharacter ℂ 1).LFunction s := by
    rw [DirichletCharacter.LFunction_modOne_eq]
  rw [h1, DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hs,
    ← DirichletCharacter.LSeries_eq_exp_LSeries (1 : DirichletCharacter ℂ 1) hs]
  congr 1
  have hcongr : (fun n : ℕ => (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * (vonMangoldt n : ℂ) /
      (Real.log n : ℂ)) = (fun n : ℕ => ((vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) := by
    ext n
    have h1n : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
      exact MulChar.one_apply hu
    rw [h1n, one_mul]; push_cast; rfl
  rw [hcongr]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖((vonMangoldt k / Real.log (k : ℝ) : ℝ) : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_of_le atTop fun n => ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    calc ∑ k ∈ Finset.Icc 1 n, ‖((vonMangoldt k / Real.log (k : ℝ) : ℝ) : ℂ)‖
        ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg k))]
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          by_cases hk2 : k = 1
          · subst hk2; simp
          · exact (div_le_one (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))).mpr vonMangoldt_le_log
      _ = (n : ℝ) := by simp
  rw [LSeries_eq_mul_integral' (fun n => ((vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) zero_le_one hs hO]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hIcc : Finset.Icc 1 ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by ext k; simp; omega
  rw [hIcc, ← Complex.ofReal_sum]; rfl

lemma integrableOn_piWeight_cpow {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have h1 : Measurable (fun t : ℝ => (piWeight t : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_piWeight
    have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
    exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)
  have hint : IntegrableOn (fun t : ℝ => t ^ (-s.re)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
  calc |piWeight t| * t ^ (-(s.re + 1))
      ≤ t * t ^ (-(s.re + 1)) := mul_le_mul_of_nonneg_right (abs_piWeight_le htpos.le) (Real.rpow_nonneg htpos.le _)
    _ = t ^ (1 : ℝ) * t ^ (-(s.re + 1)) := by rw [Real.rpow_one]
    _ = t ^ (-s.re) := by rw [← Real.rpow_add htpos]; congr 1; ring

lemma integral_Ioc_piWeight_eq_sum (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    s * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      ∑ m ∈ Finset.Ico 1 N, (piWeight (m : ℝ) : ℂ) * (((m : ℂ) ^ (-s)) - (((m + 1 : ℕ) : ℂ) ^ (-s))) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hpiece : s * ∫ t in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (piWeight (m : ℝ) : ℂ) * (((m : ℂ) ^ (-s)) - (((m + 1 : ℕ) : ℂ) ^ (-s))) := by
      have hcongr : ∫ t in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
          (piWeight (m : ℝ) : ℂ) * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1)) := by
        rw [← intervalIntegral.integral_of_le hm1, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ t ∂volume, t ≠ ((m + 1 : ℕ) : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hne] with t ht hmem
        rw [Set.uIoc_of_le hm1] at hmem
        have hfl : ⌊t⌋₊ = m := by
          have hlt : t < ((m + 1 : ℕ) : ℝ) := lt_of_le_of_ne hmem.2 ht
          exact (Nat.floor_eq_iff (by linarith [hmem.1])).mpr ⟨hmem.1.le, by simpa using hlt⟩
        simp [piWeight, hfl]
      rw [hcongr]
      have hderiv : ∀ t ∈ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ),
          HasDerivAt (fun u : ℝ => -((u : ℂ) ^ (-s))) (s * (t : ℂ) ^ (-(s + 1))) t := by
        intro t ht
        rw [Set.uIcc_of_le hm1] at ht
        have htpos : 0 < t := by linarith [ht.1]
        have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1) * 1) t :=
          ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [htpos]))).comp_ofReal
        refine h2.neg.congr_deriv ?_
        have : -s - 1 = -(s + 1) := by ring
        rw [this]; ring
      have hcont : ContinuousOn (fun t : ℝ => s * (t : ℂ) ^ (-(s + 1))) (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
        rw [Set.uIcc_of_le hm1]
        refine continuousOn_const.mul fun t ht => ?_
        exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (by linarith [ht.1]))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      rw [intervalIntegral.integral_const_mul] at hftc
      calc s * ((piWeight (m : ℝ) : ℂ) * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1)))
          = (piWeight (m : ℝ) : ℂ) * (s * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1))) := by ring
        _ = (piWeight (m : ℝ) : ℂ) * ((((m : ℂ) ^ (-s)) - (((m + 1 : ℕ) : ℂ) ^ (-s)))) := by
            rw [hftc]; simp only [Complex.ofReal_natCast]; ring
    have hint1 : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioc (1 : ℝ) (m : ℝ)) := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioc (1 : ℝ) (m : ℝ))) := by
        have h1 : Measurable (fun t : ℝ => (piWeight t : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp measurable_piWeight
        have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioc (1 : ℝ) (m : ℝ)) := fun t ht =>
          (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
        exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioc)
      refine (integrableOn_const (C := (m : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht1 : 1 < t := ht.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht1), neg_re, add_re, one_re]
      calc |piWeight t| * t ^ (-(s.re + 1))
          ≤ t * 1 := mul_le_mul (abs_piWeight_le (by linarith))
            (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith))
            (Real.rpow_nonneg (by linarith) _) (by linarith)
        _ ≤ (m : ℝ) := by linarith [ht.2]
    have hint2 : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ))) := by
        have h1 : Measurable (fun t : ℝ => (piWeight t : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp measurable_piWeight
        have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := fun t ht =>
          (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (by linarith [ht.1]))).continuousWithinAt
        exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioc)
      refine (integrableOn_const (C := ((m + 1 : ℕ) : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht1 : 1 < t := by linarith [ht.1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht1), neg_re, add_re, one_re]
      calc |piWeight t| * t ^ (-(s.re + 1))
          ≤ t * 1 := mul_le_mul (abs_piWeight_le (by linarith))
            (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith))
            (Real.rpow_nonneg (by linarith) _) (by linarith)
        _ ≤ ((m + 1 : ℕ) : ℝ) := by linarith [ht.2]
    rw [← Set.Ioc_union_Ioc_eq_Ioc h1m hm1,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2,
      mul_add, ih, hpiece, Finset.sum_Ico_succ_top hm]

lemma integral_Ioi_const_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-(s + 1)) = (N : ℂ) ^ (-s) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hre : (-(s + 1)).re < -1 := by simp only [neg_re, add_re, one_re]; linarith
  have h1 := integral_Ioi_cpow_of_lt hre (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < (N : ℝ))
  have hexp : -(s + 1) + 1 = -s := by ring
  rw [h1, hexp]
  simp only [Complex.ofReal_natCast]
  field_simp [hs0]

lemma integrableOn_logIntegral_cpow {N : ℕ} (hN : 3 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (N : ℝ))) := by
    have h1 : ContinuousOn (fun t : ℝ => (Real.logIntegral t : ℂ)) (Set.Ioi (N : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_logIntegral_Ioi.mono (Set.Ioi_subset_Ioi hN1.le))
    have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN1, ht.out])))).continuousWithinAt
    exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ => (|Real.logIntegralTwo| + 2) * t ^ (-s.re)) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity : (0 : ℝ) < (N : ℝ))).const_mul (|Real.logIntegralTwo| + 2)
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := le_trans (by exact_mod_cast (show 2 ≤ N by omega)) ht.le
  have htpos : 0 < t := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
  calc |Real.logIntegral t| * t ^ (-(s.re + 1))
      ≤ ((|Real.logIntegralTwo| + 2) * t) * t ^ (-(s.re + 1)) := mul_le_mul_of_nonneg_right (abs_logIntegral_le ht2) (Real.rpow_nonneg htpos.le _)
    _ = (|Real.logIntegralTwo| + 2) * (t ^ (1 : ℝ) * t ^ (-(s.re + 1))) := by rw [Real.rpow_one]; ring
    _ = (|Real.logIntegralTwo| + 2) * t ^ (-s.re) := by rw [← Real.rpow_add htpos]; congr 2; ring

lemma integrableOn_cpow_div_log {N : ℕ} (hN : 3 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s) / (Real.log t : ℂ)) (Set.Ioi (N : ℝ)) := by
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s) / (Real.log t : ℂ))
      (volume.restrict (Set.Ioi (N : ℝ))) := by
    have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN2, ht.out])))).continuousWithinAt
    have h2 : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Ioi (N : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [hN2, ht.out]))
    exact (h1.div h2 fun t ht => Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [hN2, ht.out])).ne').aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ => 2 * t ^ (-s.re)) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity : (0 : ℝ) < (N : ℝ))).const_mul 2
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 < t := lt_trans hN2 ht
  have htpos : 0 < t := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log t := lt_trans (by linarith [Real.log_two_gt_d9]) (Real.log_lt_log (by norm_num) ht2)
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.rpow_nonneg htpos.le (-s.re)]

lemma integral_Ioi_logIntegral_eq {N : ℕ} (hN : 3 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) +
      ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (Real.log t : ℂ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Integration by parts on [N, R] for R ≥ N
  have hibp : ∀ R : ℝ, (N : ℝ) ≤ R →
      s * ∫ t in (N : ℝ)..R, (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) - (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s) +
        ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (Real.log t : ℂ) := by
    intro R hNR
    have hderiv : ∀ t ∈ Set.uIcc (N : ℝ) R,
        HasDerivAt (fun u : ℝ => -(Real.logIntegral u : ℂ) * (u : ℂ) ^ (-s))
          (-(t : ℂ) ^ (-s) / (Real.log t : ℂ) + s * ((Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) t := by
      intro t ht
      rw [Set.uIcc_of_le hNR] at ht
      have ht1 : 1 < t := lt_of_lt_of_le hN1 ht.1
      have htpos : 0 < t := zero_lt_one.trans ht1
      have hli_d : HasDerivAt (fun u : ℝ => (Real.logIntegral u : ℂ)) ((1 / Real.log t : ℝ) : ℂ) t :=
        (hasDerivAt_logIntegral ht1).ofReal_comp
      have hpow_d : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1) * 1) t :=
        ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [htpos]))).comp_ofReal
      have hmul := (hli_d.neg).mul hpow_d
      refine hmul.congr_deriv ?_
      have h1 : (Real.log t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos ht1).ne'
      have hexp : -s - 1 = -(s + 1) := by ring
      simp only [Pi.neg_apply]
      rw [hexp]; push_cast; field_simp [h1]
    have hcont1 : ContinuousOn (fun t : ℝ => -(t : ℂ) ^ (-s) / (Real.log t : ℂ)) (Set.uIcc (N : ℝ) R) := by
      rw [Set.uIcc_of_le hNR]
      have ha : ContinuousOn (fun t : ℝ => -(t : ℂ) ^ (-s)) (Set.Icc (N : ℝ) R) := fun t ht =>
        (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN1, ht.1])))).neg.continuousWithinAt
      have hb : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Icc (N : ℝ) R) :=
        Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [hN1, ht.1]))
      exact ha.div hb fun t ht => Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [hN1, ht.1])).ne'
    have hcont2 : ContinuousOn (fun t : ℝ => s * ((Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) (Set.uIcc (N : ℝ) R) := by
      rw [Set.uIcc_of_le hNR]
      have ha : ContinuousOn (fun t : ℝ => (Real.logIntegral t : ℂ)) (Set.Icc (N : ℝ) R) :=
        Complex.continuous_ofReal.comp_continuousOn (continuousOn_logIntegral_Ioi.mono fun t ht => show (1 : ℝ) < t by linarith [hN1, ht.1])
      have hb : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Icc (N : ℝ) R) := fun t ht =>
        (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN1, ht.1])))).continuousWithinAt
      exact continuousOn_const.mul (ha.mul hb)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont1.add hcont2).intervalIntegrable
    rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable,
      intervalIntegral.integral_const_mul] at hftc
    have hneg_int : ∫ t in (N : ℝ)..R, -(t : ℂ) ^ (-s) / (Real.log t : ℂ) =
        -(∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (Real.log t : ℂ)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hneg_int] at hftc
    simp only [Complex.ofReal_natCast] at hftc
    linear_combination hftc
  -- Take R → ∞
  have hLHS : Tendsto (fun R : ℝ => s * ∫ t in (N : ℝ)..R, (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      atTop (𝓝 (s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) :=
    (intervalIntegral_tendsto_integral_Ioi (N : ℝ) (integrableOn_logIntegral_cpow hN hs) tendsto_id).const_mul s
  have hInt2 : Tendsto (fun R : ℝ => ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (Real.log t : ℂ))
      atTop (𝓝 (∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (Real.log t : ℂ))) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) (integrableOn_cpow_div_log hN hs) tendsto_id
  have hbdry : Tendsto (fun R : ℝ => (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun R : ℝ => (|Real.logIntegralTwo| + 2) * R ^ (1 - s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => (|Real.logIntegralTwo| + 2) * R ^ (-(s.re - 1))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).const_mul (|Real.logIntegralTwo| + 2)
      refine h1.congr fun R => by congr 2; ring
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    have hRpos : 0 < R := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hRpos, neg_re]
    calc |Real.logIntegral R| * R ^ (-s.re)
        ≤ ((|Real.logIntegralTwo| + 2) * R) * R ^ (-s.re) := mul_le_mul_of_nonneg_right (abs_logIntegral_le hR) (Real.rpow_nonneg hRpos.le _)
      _ = (|Real.logIntegralTwo| + 2) * (R ^ (1 : ℝ) * R ^ (-s.re)) := by rw [Real.rpow_one]; ring
      _ = (|Real.logIntegralTwo| + 2) * R ^ (1 - s.re) := by rw [← Real.rpow_add hRpos, sub_eq_add_neg]
  have hRHS : Tendsto (fun R : ℝ => (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) -
      (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s) +
      ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (Real.log t : ℂ))
      atTop (𝓝 ((Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) +
      ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (Real.log t : ℂ))) := by
    simpa using ((tendsto_const_nhds.sub hbdry).add hInt2)
  have hev : (fun R : ℝ => s * ∫ t in (N : ℝ)..R, (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) =ᶠ[atTop]
      (fun R : ℝ => (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) - (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s) +
      ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (Real.log t : ℂ)) :=
    Filter.eventually_of_mem (eventually_ge_atTop (N : ℝ)) hibp
  exact tendsto_nhds_unique (hLHS.congr' hev) hRHS

lemma hasDerivAt_integral_cpow_div_log {N : ℕ} (hN : 3 ≤ N) {s₀ : ℂ} (hs₀ : 1 < s₀.re) :
    HasDerivAt (fun s : ℂ => ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (Real.log t : ℂ))
      (-(N : ℂ) ^ (1 - s₀) / (s₀ - 1)) s₀ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  set δ := (s₀.re - 1) / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t => (t : ℂ) ^ (-s) / (Real.log t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun s t => -((t : ℂ) ^ (-s))
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s => by
    have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN2, ht.out])))).continuousWithinAt
    have h2 : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Ioi (N : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [hN2, ht.out]))
    exact (h1.div h2 fun t ht => Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [hN2, ht.out])).ne').aestronglyMeasurable measurableSet_Ioi
  have hmeas' : AEStronglyMeasurable (F' s₀) μ := by
    have h1 : ContinuousOn (fun t : ℝ => -((t : ℂ) ^ (-s₀))) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt (by linarith [hN2, ht.out])))).neg.continuousWithinAt
    exact h1.aestronglyMeasurable measurableSet_Ioi
  have hbound_int : Integrable (fun t : ℝ => t ^ (-(1 + δ))) μ :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  have hbound : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ, ‖F' s t‖ ≤ t ^ (-(1 + δ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := by linarith [hN2, ht.out]
    have htpos : 0 < t := zero_lt_one.trans ht1
    have hsre : 1 + δ ≤ s.re := by
      have h1 := Complex.abs_re_le_norm (s - s₀)
      simp only [Complex.sub_re, Complex.re_ofNat] at h1
      have h2 : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
      linarith [hδ_def]
    dsimp [F']
    rw [norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
  have hdiff : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have htpos : 0 < t := lt_trans hNpos ht
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
    have hlogne : (Real.log t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [hN2, ht.out])).ne'
    have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-z)) ((t : ℂ) ^ (-s) * Complex.log (t : ℂ) * (-1)) s :=
      (hasDerivAt_id s).neg.const_cpow (Or.inl htne)
    rw [← Complex.ofReal_log htpos.le] at h1
    have h2 := h1.div_const (Real.log t : ℂ)
    refine h2.congr_deriv ?_
    dsimp [F']; field_simp [hlogne]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Eventually.of_forall hmeas) (integrableOn_cpow_div_log hN hs₀) hmeas' hbound hbound_int hdiff).2
  have hval : ∫ t, F' s₀ t ∂μ = -(N : ℂ) ^ (1 - s₀) / (s₀ - 1) := by
    have hre : (-s₀).re < -1 := by simp only [neg_re]; linarith
    have hint := integral_Ioi_cpow_of_lt hre hNpos
    have hneg : ∫ t, F' s₀ t ∂μ = -(∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s₀)) := by
      dsimp [F', μ]; rw [integral_neg]
    rw [hneg, hint]
    have h1 : -s₀ + 1 = 1 - s₀ := by ring
    have hne : s₀ - 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hne2 : 1 - s₀ ≠ 0 := fun h => hne (by linear_combination -h)
    rw [h1]; simp only [Complex.ofReal_natCast]; field_simp [hne, hne2]; ring
  rw [hval] at hres
  exact hres

lemma exists_entire_logIntegral_mellin (N : ℕ) (hN : 3 ≤ N) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
      ∀ s : ℂ, 1 < s.re →
        Complex.exp (s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
          (s - 1)⁻¹ * Complex.exp (E s) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  let h : ℂ → ℂ := Function.update (fun z : ℂ => (1 - (N : ℂ) ^ (1 - z)) / (z - 1)) 1 (Real.log N : ℂ)
  have hh_diff : Differentiable ℂ h := by
    intro s
    rcases ne_or_eq s 1 with hs | rfl
    · have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 - (N : ℂ) ^ (1 - z)) / (z - 1)) s :=
        ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
          ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp [hNpos])))).div
          (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs)
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hs)
        fun z hz => Function.update_of_ne (show z ≠ 1 from hz) _ _)
    · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : z ≠ 1 := hz
        have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 - (N : ℂ) ^ (1 - w)) / (w - 1)) z :=
          ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
            ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp [hNpos])))).div
            (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz')
        exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz')
          fun w hw => Function.update_of_ne (show w ≠ 1 from hw) _ _)
      · change ContinuousAt (Function.update (fun z : ℂ => (1 - (N : ℂ) ^ (1 - z)) / (z - 1)) 1 (Real.log N : ℂ)) 1
        rw [continuousAt_update_same]
        have hd : HasDerivAt (fun z : ℂ => -(N : ℂ) ^ (1 - z)) (Real.log N : ℂ) 1 := by
          have hsub : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) 1 :=
            ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))).congr_deriv (by ring)
          have hc := (hsub.const_cpow (Or.inl hNne)).neg
          refine hc.congr_deriv ?_
          rw [Complex.ofReal_log hNpos.le]; simp
        have h2 := hasDerivAt_iff_tendsto_slope.mp hd
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [slope_def_field, sub_self, Complex.cpow_zero, sub_neg_eq_add]
        ring
  obtain ⟨E₁, hE₁_zero, hE₁_deriv⟩ := exists_holomorphic_antideriv_on_convex isOpen_univ convex_univ
    (Set.mem_univ (2 : ℂ)) hh_diff.differentiableOn
  let J : ℂ → ℂ := fun s => ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (Real.log t : ℂ)
  let E : ℂ → ℂ := fun s => (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) + J 2 + E₁ s
  have hE_diff : Differentiable ℂ E := fun s =>
    (((differentiableAt_const _).mul ((differentiableAt_const _).cpow differentiableAt_id.neg
      (Or.inl (by simp [hNpos])))).add (differentiableAt_const _)).add (hE₁_deriv s (Set.mem_univ s)).differentiableAt
  refine ⟨E, hE_diff, fun s hs => ?_⟩
  rw [integral_Ioi_logIntegral_eq hN hs]
  have hQ_eq : (s - 1) * Complex.exp (J s - (J 2 + E₁ s)) = 1 := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have hconv : Convex ℝ {z : ℂ | 1 < z.re} := convex_halfSpace_re_gt 1
    have hQd : ∀ z ∈ {w : ℂ | 1 < w.re}, HasDerivAt (fun w : ℂ => (w - 1) * Complex.exp (J w - (J 2 + E₁ w))) 0 z := by
      intro z hz
      have hz1 : z ≠ 1 := fun heq => by rw [heq] at hz; simp at hz
      have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hJd : HasDerivAt J (-(N : ℂ) ^ (1 - z) / (z - 1)) z := hasDerivAt_integral_cpow_div_log hN hz
      have hEd : HasDerivAt (fun w => J 2 + E₁ w) (h z) z := (hE₁_deriv z (Set.mem_univ z)).const_add (J 2)
      have hexp_d := (hJd.sub hEd).cexp
      have hmul := ((hasDerivAt_id z).sub_const 1).mul hexp_d
      refine hmul.congr_deriv ?_
      have hhz : h z = (1 - (N : ℂ) ^ (1 - z)) / (z - 1) := by simp [h, hz1]
      rw [hhz]; dsimp only [id_eq]; field_simp [hzsub]; ring
    have hconst := hconv.is_const_of_fderivWithin_eq_zero
      (f := fun w : ℂ => (w - 1) * Complex.exp (J w - (J 2 + E₁ w)))
      (fun w hw => (hQd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen hopen hw, (hQd w hw).hasFDerivAt.fderiv]; simp)
      hs (by simp : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})
    rw [hconst, hE₁_zero]
    simp; norm_num
  have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hJexp : Complex.exp (J s) = (s - 1)⁻¹ * Complex.exp (J 2 + E₁ s) := by
    have h1 : Complex.exp (J s) = Complex.exp (J s - (J 2 + E₁ s)) * Complex.exp (J 2 + E₁ s) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (J s - (J 2 + E₁ s)) = (s - 1)⁻¹ :=
      eq_inv_of_mul_eq_one_right hQ_eq
    rw [h1, h2]
  dsimp only [E, J] at hJexp ⊢
  rw [Complex.exp_add, hJexp, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  ring

/-! ### Section 4: Landau's theorem on `Hfun` and final contradiction -/

noncomputable def gDeriv (N k : ℕ) (s : ℂ) : ℂ :=
  (-1 : ℂ) ^ k * ∫ t in Set.Ioi (N : ℝ), (Hfun t : ℂ) * ((Real.log t : ℂ) ^ k) * (t : ℂ) ^ (-(s + 1))

lemma integrableOn_Hfun_log_pow {N : ℕ} (hN : 3 ≤ N) (k : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => |Hfun t| * (Real.log t) ^ k * t ^ (-(σ + 1))) (Set.Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  set δ := (σ - 1) / 2
  have hδ : 0 < δ := by positivity
  have hmeas : AEStronglyMeasurable (fun t : ℝ => |Hfun t| * (Real.log t) ^ k * t ^ (-(σ + 1)))
      (volume.restrict (Set.Ioi (N : ℝ))) :=
    ((continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_Hfun hN)).mul
      (Real.measurable_log.pow_const k).aestronglyMeasurable).mul
      (measurable_id.pow_const _).aestronglyMeasurable
  let C : ℝ := (|Real.logIntegralTwo| + 4) * ((k : ℝ) / δ) ^ k
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-(1 + δ))) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hNpos).const_mul C
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := le_trans hN2 ht.le
  have ht1 : 1 < t := by linarith
  have htpos : 0 < t := zero_lt_one.trans ht1
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
  have hpow_le : (Real.log t) ^ k ≤ ((k : ℝ) / δ) ^ k * t ^ δ := by
    by_cases hk0 : k = 0
    · subst hk0; simp [Real.one_le_rpow ht1.le hδ.le]
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos htpos (δ / (k : ℝ)))
      rw [Real.log_rpow htpos] at h1
      have h2 : Real.log t ≤ ((k : ℝ) / δ) * t ^ (δ / (k : ℝ)) := by
        have h3 : (δ / (k : ℝ)) * Real.log t ≤ t ^ (δ / (k : ℝ)) := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (k : ℝ) / δ)
        have hsimp : ((k : ℝ) / δ) * ((δ / (k : ℝ)) * Real.log t) = Real.log t := by
          field_simp [hδ.ne', hkpos.ne']
        linarith
      calc (Real.log t) ^ k
          ≤ (((k : ℝ) / δ) * t ^ (δ / (k : ℝ))) ^ k := pow_le_pow_left₀ hlog_nn h2 k
        _ = ((k : ℝ) / δ) ^ k * (t ^ (δ / (k : ℝ))) ^ k := mul_pow _ _ _
        _ = ((k : ℝ) / δ) ^ k * t ^ δ := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
            congr 1; field_simp [hkpos.ne']
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hlog_nn k)) (Real.rpow_nonneg htpos.le _))]
  calc |Hfun t| * (Real.log t) ^ k * t ^ (-(σ + 1))
      ≤ ((|Real.logIntegralTwo| + 4) * t) * (((k : ℝ) / δ) ^ k * t ^ δ) * t ^ (-(σ + 1)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (abs_Hfun_le ht2) hpow_le (pow_nonneg hlog_nn k) (by positivity))
          (Real.rpow_nonneg htpos.le _)
    _ = C * (t ^ (1 : ℝ) * t ^ δ * t ^ (-(σ + 1))) := by dsimp [C]; rw [Real.rpow_one]; ring
    _ = C * t ^ (-(1 + δ)) := by
        congr 1; rw [← Real.rpow_add htpos, ← Real.rpow_add htpos]
        congr 1; dsimp [δ]; ring

lemma hasDerivAt_gDeriv {N : ℕ} (hN : 3 ≤ N) (k : ℕ) {s₀ : ℂ} (hs₀ : 1 < s₀.re) :
    HasDerivAt (gDeriv N k) (gDeriv N (k + 1) s₀) s₀ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set δ := (s₀.re - 1) / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t => (Hfun t : ℂ) * ((Real.log t : ℂ) ^ k) * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t => -(Hfun t : ℂ) * ((Real.log t : ℂ) ^ (k + 1)) * (t : ℂ) ^ (-(s + 1))
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s => by
    have h1 : AEStronglyMeasurable (fun t : ℝ => (Hfun t : ℂ) * ((Real.log t : ℂ) ^ k)) μ :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_Hfun hN)).mul
        ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).pow_const k).aestronglyMeasurable
    have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (hNpos.trans ht).ne')).continuousWithinAt
    exact h1.mul (h2.aestronglyMeasurable measurableSet_Ioi)
  have hmeas' : AEStronglyMeasurable (F' s₀) μ := by
    have h1 : AEStronglyMeasurable (fun t : ℝ => -(Hfun t : ℂ) * ((Real.log t : ℂ) ^ (k + 1))) μ :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_Hfun hN)).neg).mul
        ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).pow_const (k + 1)).aestronglyMeasurable
    have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s₀ + 1))) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (hNpos.trans ht).ne')).continuousWithinAt
    exact h1.mul (h2.aestronglyMeasurable measurableSet_Ioi)
  have hF_int : Integrable (F s₀) μ := by
    refine (integrableOn_Hfun_log_pow hN k hs₀).mono' (hmeas s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ N by omega)) ht
    have htpos : 0 < t := zero_lt_one.trans ht1
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1.le), Complex.norm_cpow_eq_rpow_re_of_pos htpos,
      neg_re, add_re, one_re]
  have hbound_int : Integrable (fun t : ℝ => |Hfun t| * (Real.log t) ^ (k + 1) * t ^ (-((1 + δ) + 1))) μ :=
    integrableOn_Hfun_log_pow hN (k + 1) (by linarith)
  have hbound : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ,
      ‖F' s t‖ ≤ |Hfun t| * (Real.log t) ^ (k + 1) * t ^ (-((1 + δ) + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ N by omega)) ht
    have htpos : 0 < t := zero_lt_one.trans ht1
    have hsre : 1 + δ ≤ s.re := by
      have h1 := Complex.abs_re_le_norm (s - s₀)
      simp only [Complex.sub_re, Complex.re_ofNat] at h1
      have h2 : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
      linarith [hδ_def]
    dsimp [F']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1.le), Complex.norm_cpow_eq_rpow_re_of_pos htpos,
      neg_re, add_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
      (mul_nonneg (abs_nonneg _) (pow_nonneg (Real.log_nonneg ht1.le) (k + 1)))
  have hdiff : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have htpos : 0 < t := lt_trans hNpos ht
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
    have h1 : HasDerivAt (fun z : ℂ => -(z + 1)) (-1) s := ((hasDerivAt_id s).add_const (1 : ℂ)).neg
    have hcpow := h1.const_cpow (Or.inl htne)
    rw [← Complex.ofReal_log htpos.le] at hcpow
    have hmul := hcpow.const_mul ((Hfun t : ℂ) * ((Real.log t : ℂ) ^ k))
    refine hmul.congr_deriv ?_
    dsimp [F']; rw [pow_succ]; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Eventually.of_forall hmeas) hF_int hmeas' hbound hbound_int hdiff).2
  have hmul := hres.const_mul ((-1 : ℂ) ^ k)
  have hrew : (-1 : ℂ) ^ k * ∫ t, F' s₀ t ∂μ = gDeriv N (k + 1) s₀ := by
    dsimp [gDeriv, F', μ]
    have hneg : ∫ t in Set.Ioi (N : ℝ), -(Hfun t : ℂ) * (Real.log t : ℂ) ^ (k + 1) * (t : ℂ) ^ (-(s₀ + 1)) =
        -(∫ t in Set.Ioi (N : ℝ), (Hfun t : ℂ) * (Real.log t : ℂ) ^ (k + 1) * (t : ℂ) ^ (-(s₀ + 1))) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    rw [hneg, pow_succ]; ring
  exact hmul.congr_deriv hrew

lemma iteratedDeriv_gDeriv_zero {N : ℕ} (hN : 3 ≤ N) (k : ℕ) :
    ∀ s : ℂ, 1 < s.re → iteratedDeriv k (gDeriv N 0) s = gDeriv N k s := by
  induction k with
  | zero => intro s _; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (gDeriv N 0) =ᶠ[𝓝 s] gDeriv N k :=
      Filter.eventually_of_mem ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs)
        fun z hz => ih z hz
    rw [hev.deriv_eq]
    exact (hasDerivAt_gDeriv hN k hs).deriv

lemma differentiableOn_g0_of_integrableOn {N : ℕ} (hN : 3 ≤ N) {σ₁ : ℝ}
    (hH_nonneg : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ Hfun t)
    (hInt : IntegrableOn (fun t : ℝ => Hfun t * t ^ (-σ₁ - 1)) (Set.Ioi (N : ℝ))) :
    DifferentiableOn ℂ (gDeriv N 0) {s : ℂ | σ₁ < s.re} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  intro s₀ hs₀
  have hs₀gt : σ₁ < s₀.re := hs₀
  set δ := (s₀.re - σ₁) / 2 with hδ_def
  have hδ : 0 < δ := by linarith
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t => (Hfun t : ℂ) * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t => -(Hfun t : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s => by
    have h1 : AEStronglyMeasurable (fun t : ℝ => (Hfun t : ℂ)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_Hfun hN)
    have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (hNpos.trans ht).ne')).continuousWithinAt
    exact h1.mul (h2.aestronglyMeasurable measurableSet_Ioi)
  have hmeas' : AEStronglyMeasurable (F' s₀) μ := by
    have h1 : AEStronglyMeasurable (fun t : ℝ => -(Hfun t : ℂ) * (Real.log t : ℂ)) μ :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_Hfun hN)).neg).mul
        (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
    have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s₀ + 1))) (Set.Ioi (N : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (hNpos.trans ht).ne')).continuousWithinAt
    exact h1.mul (h2.aestronglyMeasurable measurableSet_Ioi)
  have hF_int : Integrable (F s₀) μ := by
    refine hInt.mono' (hmeas s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := lt_of_le_of_lt hN1 ht
    have htpos : 0 < t := zero_lt_one.trans ht1
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH_nonneg t ht),
      Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)) (hH_nonneg t ht)
  have hbound_int : Integrable (fun t : ℝ => (1 / δ) * (Hfun t * t ^ (-σ₁ - 1))) μ :=
    hInt.const_mul (1 / δ)
  have hbound : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ,
      ‖F' s t‖ ≤ (1 / δ) * (Hfun t * t ^ (-σ₁ - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := lt_of_le_of_lt hN1 ht
    have htpos : 0 < t := zero_lt_one.trans ht1
    have hH0 : 0 ≤ Hfun t := hH_nonneg t ht
    have hsre : σ₁ + δ ≤ s.re := by
      have h1 := Complex.abs_re_le_norm (s - s₀)
      simp only [Complex.sub_re, Complex.re_ofNat] at h1
      have h2 : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
      linarith [hδ_def]
    have hlog_le : Real.log t ≤ (1 / δ) * t ^ δ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos htpos δ)
      rw [Real.log_rpow htpos] at h1
      have h2 : δ * Real.log t ≤ t ^ δ := by linarith
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]
      linarith
    dsimp [F']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hH0, Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
    calc Hfun t * Real.log t * t ^ (-(s.re + 1))
        ≤ Hfun t * ((1 / δ) * t ^ δ) * t ^ (-(σ₁ + δ + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_le hH0)
            (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
            (Real.rpow_nonneg htpos.le _)
            (mul_nonneg hH0 (mul_nonneg (by positivity) (Real.rpow_nonneg htpos.le _)))
      _ = (1 / δ) * (Hfun t * (t ^ δ * t ^ (-(σ₁ + δ + 1)))) := by ring
      _ = (1 / δ) * (Hfun t * t ^ (-σ₁ - 1)) := by
          congr 2; rw [← Real.rpow_add htpos]; congr 1; ring
  have hdiff : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have htpos : 0 < t := hNpos.trans ht
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
    have h1 : HasDerivAt (fun z : ℂ => -(z + 1)) (-1) s := ((hasDerivAt_id s).add_const (1 : ℂ)).neg
    have hcpow := h1.const_cpow (Or.inl htne)
    rw [← Complex.ofReal_log htpos.le] at hcpow
    have hmul := hcpow.const_mul (Hfun t : ℂ)
    exact hmul.congr_deriv (by dsimp [F']; ring)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Eventually.of_forall hmeas) hF_int hmeas' hbound hbound_int hdiff).2
  have hrew : (fun s : ℂ => ∫ t, F s t ∂μ) = gDeriv N 0 := by ext s; simp [gDeriv, F, μ]
  rw [hrew] at hres
  exact hres.differentiableAt.differentiableWithinAt

set_option maxHeartbeats 800000 in
theorem skewes_R2_H2 : OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R2.H2 := by
  unfold OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R2.H2
  by_contra hnot
  push Not at hnot
  obtain ⟨X, hX⟩ := hnot
  let N : ℕ := max ⌈X⌉₊ 3
  have hN3 : 3 ≤ N := le_max_right _ _
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hH_nonneg : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ Hfun t := by
    intro t ht
    have ht2 : 2 ≤ t := le_trans (by exact_mod_cast (show 2 ≤ N by omega)) ht.le
    have htX : X ≤ t := (Nat.le_ceil X).trans ((by exact_mod_cast (le_max_left ⌈X⌉₊ 3) : (⌈X⌉₊ : ℝ) ≤ (N : ℝ)).trans ht.le)
    have hge := hX t (max_le ht2 htX)
    dsimp [Hfun, piWeight]
    linarith
  -- Entire pieces: finite part P(s), constant part C(s), and logIntegral entire part Eli(s)
  let P : ℂ → ℂ := fun s =>
    ∑ m ∈ Finset.Ico 1 N, (piWeight (m : ℝ) : ℂ) * (((m : ℂ) ^ (-s)) - (((m + 1 : ℕ) : ℂ) ^ (-s)))
  have hP_diff : Differentiable ℂ P := by
    intro z
    refine DifferentiableAt.fun_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmz : 0 < (m : ℂ).re := by simp; omega
    have hm1z : 0 < ((m + 1 : ℕ) : ℂ).re := by simp; positivity
    exact (differentiableAt_const _).mul
      (((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl hmz)).sub
        ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl hm1z)))
  obtain ⟨Eli, hEli_diff, hEli_eq⟩ := exists_entire_logIntegral_mellin N hN3
  let Etot : ℂ → ℂ := fun s =>
    -P s + ((Real.log 2)⁻¹ : ℂ) * (N : ℂ) ^ (-s) - Eli s
  have hEtot_diff : Differentiable ℂ Etot := fun z =>
    ((hP_diff z).neg.add ((differentiableAt_const _).mul
      ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by simp; positivity))))).sub
      (hEli_diff z)
  let Ψ : ℂ → ℂ := fun s => s * gDeriv N 0 s - Etot s
  have hzeta_eq_exp_Ψ : ∀ s : ℂ, 1 < s.re → zetaReg s = Complex.exp (Ψ s) := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
    rw [zetaReg_of_ne_one hs1, riemannZeta_eq_exp_mul_integral hs]
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hint_pi := integrableOn_piWeight_cpow hs
    have hsplit_pi : ∫ t in Set.Ioi (1 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
        (∫ t in Set.Ioi (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi h1N, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_pi.mono_set Set.Ioc_subset_Ioi_self) (hint_pi.mono_set (Set.Ioi_subset_Ioi h1N))]
    have hint_c : IntegrableOn (fun t : ℝ => ((Real.log 2)⁻¹ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := by
      have hre : (-(s + 1)).re < -1 := by simp only [neg_re, add_re, one_re]; linarith
      exact (integrableOn_Ioi_cpow_of_lt hre (by positivity : (0 : ℝ) < (N : ℝ))).const_mul _
    have hint_li := integrableOn_logIntegral_cpow hN3 hs
    have hint_piN := hint_pi.mono_set (Set.Ioi_subset_Ioi h1N)
    have hg0_eq : s * gDeriv N 0 s =
        (s * ∫ t in Set.Ioi (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
        ((Real.log 2)⁻¹ : ℂ) * (N : ℂ) ^ (-s) -
        (s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      have h1 : gDeriv N 0 s = ∫ t in Set.Ioi (N : ℝ),
          (((piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
           (((Real.log 2)⁻¹ : ℂ) * (t : ℂ) ^ (-(s + 1))) -
           ((Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) := by
        simp only [gDeriv, pow_zero, one_mul, mul_one]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        dsimp [Hfun]; push_cast; ring
      have hint_sum : IntegrableOn (fun t : ℝ =>
          ((piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
          (((Real.log 2)⁻¹ : ℂ) * (t : ℂ) ^ (-(s + 1)))) (Set.Ioi (N : ℝ)) :=
        hint_piN.add hint_c
      rw [h1, integral_sub hint_sum hint_li, integral_add hint_piN hint_c,
        mul_sub, mul_add, integral_const_mul]
      have hc_eq : s * (((Real.log 2)⁻¹ : ℂ) * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-(s + 1))) =
          ((Real.log 2)⁻¹ : ℂ) * (N : ℂ) ^ (-s) := by
        rw [← mul_assoc, mul_comm s, mul_assoc, integral_Ioi_const_cpow hN1 (by linarith)]
      rw [hc_eq]
    have hPi_full : s * ∫ t in Set.Ioi (1 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        P s + s * ∫ t in Set.Ioi (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [hsplit_pi, mul_add, integral_Ioc_piWeight_eq_sum N hN1 (by linarith)]
    have hΨ_eq : Ψ s = (s * ∫ t in Set.Ioi (1 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) -
        (s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) + Eli s := by
      dsimp only [Ψ, Etot]
      rw [hg0_eq, hPi_full]; ring
    rw [hΨ_eq, Complex.exp_add, Complex.exp_sub, hEli_eq s hs]
    have hsub0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hexp0 : Complex.exp (Eli s) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hsub0, hexp0]
  -- Define σ₀ = sup of real parts of zeros of zetaReg
  let S : Set ℝ := {σ : ℝ | ∃ t : ℝ, zetaReg ((σ : ℂ) + (t : ℂ) * I) = 0}
  obtain ⟨s_bad, hs_bad_re, hs_bad_zero⟩ := exists_zetaReg_zero_half
  have hs_bad_eq : ((1 / 2 : ℝ) : ℂ) + (s_bad.im : ℂ) * I = s_bad := by
    rw [← hs_bad_re]; exact Complex.re_add_im s_bad
  have hS_nonempty : S.Nonempty := ⟨1 / 2, s_bad.im, by rwa [hs_bad_eq]⟩
  have hS_bdd : BddAbove S := ⟨1, fun σ ⟨t, hz⟩ => by
    by_contra hgt; push Not at hgt
    exact zetaReg_ne_zero_of_one_le_re (by simp [hgt.le]) hz⟩
  set σ₀ := sSup S with hσ₀_def
  have hσ₀_ge : 1 / 2 ≤ σ₀ := le_csSup hS_bdd ⟨s_bad.im, by rwa [hs_bad_eq]⟩
  have hσ₀_le : σ₀ ≤ 1 := csSup_le hS_nonempty fun σ ⟨t, hz⟩ => by
    by_contra hgt; push Not at hgt
    exact zetaReg_ne_zero_of_one_le_re (by simp [hgt.le]) hz
  -- Since zetaReg(σ₀) ≠ 0, zetaReg is nonzero on a ball around σ₀
  have hZσ₀ : zetaReg (σ₀ : ℂ) ≠ 0 := zetaReg_real_ne_zero (by linarith)
  have hopen_nz : IsOpen {z : ℂ | zetaReg z ≠ 0} :=
    isOpen_ne_fun zetaReg_differentiable.continuous continuous_const
  obtain ⟨r₀, hr₀pos, hr₀ball⟩ := Metric.isOpen_iff.mp hopen_nz (σ₀ : ℂ) hZσ₀
  let r : ℝ := min r₀ (1 / 4)
  have hrpos : 0 < r := lt_min hr₀pos (by norm_num)
  have hr_sub : ∀ z ∈ Metric.ball (σ₀ : ℂ) r, zetaReg z ≠ 0 :=
    fun z hz => hr₀ball (Metric.ball_subset_ball (min_le_left _ _) hz)
  let ε : ℝ := min (r / 2) (r ^ 2 / 8)
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrpos)
  let R : ℝ := 2 - σ₀ + ε
  have hRpos : 0 < R := by linarith
  have hball_re : ∀ z ∈ Metric.ball (2 : ℂ) R, 1 / 4 < z.re := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - 2)
    simp only [Complex.sub_re, Complex.re_ofNat] at h1
    have h2 : ‖z - 2‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
    have hrle : r ≤ 1 / 4 := min_le_right _ _
    linarith
  have hball_nz : ∀ z ∈ Metric.ball (2 : ℂ) R, zetaReg z ≠ 0 := by
    intro z hz
    by_cases hgt : σ₀ < z.re
    · intro hzero
      exact (not_le_of_gt hgt) (le_csSup hS_bdd ⟨z.im, by simpa [Complex.re_add_im] using hzero⟩)
    · push Not at hgt
      refine hr_sub z ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hre_gt : σ₀ - ε < z.re := by
        have h1 := Complex.abs_re_le_norm (z - 2)
        simp only [Complex.sub_re, Complex.re_ofNat] at h1
        have h3 := (abs_lt.mp (lt_of_le_of_lt h1 hz)).1
        linarith
      have hnorm2 : ‖z - 2‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (z - 2)]
      have hsq2 : ‖z - 2‖ ^ 2 = (z.re - 2) ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hsqσ : ‖z - (σ₀ : ℂ)‖ ^ 2 = (z.re - σ₀) ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hre_sq : (2 - σ₀) ^ 2 ≤ (z.re - 2) ^ 2 := by nlinarith
      have him_sq : z.im ^ 2 < 2 * ε * (2 - σ₀) + ε ^ 2 := by dsimp [R] at hnorm2; nlinarith
      have hdiff_sq : (z.re - σ₀) ^ 2 < ε ^ 2 := by nlinarith
      have hε_le1 : ε ≤ r / 2 := min_le_left _ _
      have hε_le2 : ε ≤ r ^ 2 / 8 := min_le_right _ _
      have h2σ : 2 - σ₀ ≤ 3 / 2 := by linarith
      have htot : ‖z - (σ₀ : ℂ)‖ ^ 2 < r ^ 2 := by
        rw [hsqσ]
        have h3 : 2 * ε * (2 - σ₀) ≤ 3 * ε := by nlinarith
        have h4 : 2 * ε ^ 2 ≤ r ^ 2 / 2 := by nlinarith
        have h5 : 3 * ε ≤ 3 * r ^ 2 / 8 := by linarith
        nlinarith
      nlinarith [norm_nonneg (z - (σ₀ : ℂ))]
  -- Construct holomorphic log F of zetaReg on Metric.ball 2 R with F 2 = Ψ 2
  obtain ⟨F, hF_diff, hF_two, hF_exp⟩ :=
    exists_holomorphic_log_on_ball hRpos zetaReg_differentiable.differentiableOn hball_nz
      (Ψ 2) (hzeta_eq_exp_Ψ 2 (by simp)).symm
  let gTilde : ℂ → ℂ := fun z => (F z + Etot z) / z
  have hgTilde_diff : DifferentiableOn ℂ gTilde (Metric.ball (2 : ℂ) R) := by
    intro z hz
    have hzre := hball_re z hz
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hzre; linarith
    exact ((hF_diff z hz).add (hEtot_diff z).differentiableWithinAt).div differentiableWithinAt_id hz0
  have hR_gt_half : (1 / 2 : ℝ) < R := by dsimp [R]; linarith
  have hΨ_diff_half : DifferentiableOn ℂ Ψ (Metric.ball (2 : ℂ) (1 / 2)) := by
    intro z hz
    have hzre : 1 < z.re := by
      have h1 := Complex.abs_re_le_norm (z - 2)
      simp only [Complex.sub_re, Complex.re_ofNat] at h1
      have h2 : ‖z - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
    have hg0 : DifferentiableAt ℂ (gDeriv N 0) z := (hasDerivAt_gDeriv hN3 0 hzre).differentiableAt
    exact ((differentiableAt_id.mul hg0).sub (hEtot_diff z)).differentiableWithinAt
  have hF_eq_Ψ : ∀ z ∈ Metric.ball (2 : ℂ) (1 / 2), F z = Ψ z := by
    have hsub : Metric.ball (2 : ℂ) (1 / 2) ⊆ Metric.ball (2 : ℂ) R :=
      Metric.ball_subset_ball hR_gt_half.le
    have hexp_eq : ∀ z ∈ Metric.ball (2 : ℂ) (1 / 2), Complex.exp (F z - Ψ z) = 1 := by
      intro z hz
      have hzre : 1 < z.re := by
        have h1 := Complex.abs_re_le_norm (z - 2)
        simp only [Complex.sub_re, Complex.re_ofNat] at h1
        have h2 : ‖z - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
      rw [Complex.exp_sub, hF_exp z (hsub hz), ← hzeta_eq_exp_Ψ z hzre, div_self (hball_nz z (hsub hz))]
    have hD : ∀ z ∈ Metric.ball (2 : ℂ) (1 / 2), deriv (fun w => F w - Ψ w) z = 0 := by
      intro z hz
      have hdiff_sub : DifferentiableAt ℂ (fun w => F w - Ψ w) z :=
        ((hF_diff.mono hsub).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).sub
          (hΨ_diff_half.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
      have h1 : HasDerivAt (fun w => Complex.exp (F w - Ψ w))
          (Complex.exp (F z - Ψ z) * deriv (fun w => F w - Ψ w) z) z := hdiff_sub.hasDerivAt.cexp
      have h2 : HasDerivAt (fun w => Complex.exp (F w - Ψ w)) 0 z :=
        (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => hexp_eq w hw)
      have heq := h1.unique h2
      rw [hexp_eq z hz, one_mul] at heq
      exact heq
    intro z hz
    have h2mem : (2 : ℂ) ∈ Metric.ball (2 : ℂ) (1 / 2) := Metric.mem_ball_self (by norm_num)
    have h0 : F z - Ψ z = F 2 - Ψ 2 :=
      (convex_ball (2 : ℂ) (1 / 2)).is_const_of_fderivWithin_eq_zero
        (f := fun w => F w - Ψ w) ((hF_diff.mono hsub).sub hΨ_diff_half)
        (fun w hw => by
          have hdiff_sub : DifferentiableAt ℂ (fun u => F u - Ψ u) w :=
            ((hF_diff.mono hsub).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).sub
              (hΨ_diff_half.differentiableAt (Metric.isOpen_ball.mem_nhds hw))
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hdiff_sub.hasDerivAt.hasFDerivAt.fderiv, hD w hw]
          simp)
        hz h2mem
    rw [hF_two, sub_self] at h0
    exact sub_eq_zero.mp h0
  have hgTilde_eq_g0 : gTilde =ᶠ[𝓝 (2 : ℂ)] gDeriv N 0 := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))) ?_
    intro z hz
    have hzre : 1 < z.re := by
      have h1 := Complex.abs_re_le_norm (z - 2)
      simp only [Complex.sub_re, Complex.re_ofNat] at h1
      have h2 : ‖z - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hzre; linarith
    dsimp [gTilde]
    rw [hF_eq_Ψ z hz]
    dsimp [Ψ]; field_simp [hz0]; ring
  -- Taylor series at σ₁ = σ₀ - ε / 2 ∈ Metric.ball 2 R
  let σ₁ : ℝ := σ₀ - ε / 2
  have hσ₁_mem : (σ₁ : ℂ) ∈ Metric.ball (2 : ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : ((σ₁ : ℂ) - 2) = ((σ₁ - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp [σ₁]; linarith)]
    dsimp [σ₁, R]; linarith
  have hTaylor := Complex.hasSum_taylorSeries_on_ball hgTilde_diff hσ₁_mem
  let c : ℕ → ℝ := fun k =>
    ((2 - σ₁) ^ k / (k ! : ℝ)) * ∫ t in Set.Ioi (N : ℝ), Hfun t * (Real.log t) ^ k * t ^ (-3 : ℝ)
  have hc_term : ∀ k : ℕ,
      (k ! : ℂ)⁻¹ • ((σ₁ : ℂ) - 2) ^ k • iteratedDeriv k gTilde 2 = (c k : ℂ) := by
    intro k
    rw [hgTilde_eq_g0.iteratedDeriv_eq k, iteratedDeriv_gDeriv_zero hN3 k 2 (by simp)]
    dsimp [gDeriv, c]
    have hsub : ((σ₁ : ℂ) - 2) ^ k = (-1 : ℂ) ^ k * ((2 - σ₁ : ℝ) : ℂ) ^ k := by
      rw [← mul_pow]; congr 1; push_cast; ring
    have hint_real : ∫ t in Set.Ioi (N : ℝ),
        (Hfun t : ℂ) * ((Real.log t : ℂ) ^ k) * (t : ℂ) ^ (-((2 : ℂ) + 1)) =
        ((∫ t in Set.Ioi (N : ℝ), Hfun t * (Real.log t) ^ k * t ^ (-3 : ℝ) : ℝ) : ℂ) := by
      have hof : ((∫ t in Set.Ioi (N : ℝ), Hfun t * (Real.log t) ^ k * t ^ (-3 : ℝ) : ℝ) : ℂ) =
          ∫ t in Set.Ioi (N : ℝ), ((Hfun t * (Real.log t) ^ k * t ^ (-3 : ℝ) : ℝ) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ)).symm
      rw [hof]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htpos : 0 < t := lt_trans (by positivity) ht
      have h3 : -((2 : ℂ) + 1) = ((-3 : ℝ) : ℂ) := by norm_num
      rw [h3, ← Complex.ofReal_cpow htpos.le]
      push_cast; ring
    have hneg1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [hsub, hint_real]
    push_cast
    calc (k ! : ℂ)⁻¹ * ((-1 : ℂ) ^ k * (2 - (σ₁ : ℂ)) ^ k *
            ((-1 : ℂ) ^ k * ↑(∫ t in Set.Ioi (N : ℝ), Hfun t * (Real.log t) ^ k * t ^ (-3 : ℝ))))
        = ((k ! : ℂ)⁻¹ * (2 - (σ₁ : ℂ)) ^ k *
            ↑(∫ t in Set.Ioi (N : ℝ), Hfun t * (Real.log t) ^ k * t ^ (-3 : ℝ))) *
            ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by ring
      _ = (2 - (σ₁ : ℂ)) ^ k / (k ! : ℂ) *
            ↑(∫ t in Set.Ioi (N : ℝ), Hfun t * (Real.log t) ^ k * t ^ (-3 : ℝ)) := by
            rw [hneg1, mul_one, div_eq_mul_inv]; ring
  simp_rw [hc_term] at hTaylor
  have hc_summable : Summable c := by
    have hre := Complex.reCLM.summable hTaylor.summable
    refine hre.congr fun k => by simp
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k => by
    dsimp [c]
    refine mul_nonneg (div_nonneg (pow_nonneg (by dsimp [σ₁]; linarith) k) (by positivity)) ?_
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast hN1) ht
    exact mul_nonneg (mul_nonneg (hH_nonneg t ht) (pow_nonneg (Real.log_nonneg ht1.le) k))
      (Real.rpow_nonneg (zero_lt_one.trans ht1).le _)
  -- Tonelli (lintegral_tsum) gives integrability of H(t) * t^(-σ₁ - 1) on Ioi N
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let psi : ℕ → ℝ → ENNReal := fun k t =>
    ENNReal.ofReal (((2 - σ₁) ^ k / (k ! : ℝ)) * (Hfun t * (Real.log t) ^ k * t ^ (-3 : ℝ)))
  have hpsi_meas : ∀ k : ℕ, AEMeasurable (psi k) μ := fun k =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_const.mul ((((aestronglyMeasurable_Hfun hN3).aemeasurable).mul
        (Real.measurable_log.pow_const k).aemeasurable).mul (measurable_id.pow_const _).aemeasurable))
  have hpsi_lint : ∀ k : ℕ, ∫⁻ t, psi k t ∂μ = ENNReal.ofReal (c k) := by
    intro k
    have hint_k : IntegrableOn (fun t : ℝ =>
        ((2 - σ₁) ^ k / (k ! : ℝ)) * (Hfun t * (Real.log t) ^ k * t ^ (-3 : ℝ))) (Set.Ioi (N : ℝ)) := by
      have h1 := (integrableOn_Hfun_log_pow hN3 k (σ := 2) (by norm_num)).const_mul ((2 - σ₁) ^ k / (k ! : ℝ))
      refine IntegrableOn.congr_fun h1 (fun t ht => ?_) measurableSet_Ioi
      rw [abs_of_nonneg (hH_nonneg t ht), show -((2 : ℝ) + 1) = (-3 : ℝ) by norm_num]
    have hnn : 0 ≤ᵐ[μ] fun t : ℝ =>
        ((2 - σ₁) ^ k / (k ! : ℝ)) * (Hfun t * (Real.log t) ^ k * t ^ (-3 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast hN1) ht
      exact mul_nonneg (div_nonneg (pow_nonneg (by dsimp [σ₁]; linarith) k) (by positivity))
        (mul_nonneg (mul_nonneg (hH_nonneg t ht) (pow_nonneg (Real.log_nonneg ht1.le) k))
          (Real.rpow_nonneg (zero_lt_one.trans ht1).le _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k hnn, integral_const_mul]
  have htonelli : ∫⁻ t, ENNReal.ofReal (Hfun t * t ^ (-σ₁ - 1)) ∂μ =
      ENNReal.ofReal (∑' k : ℕ, c k) := by
    have hpt : ∀ᵐ t ∂μ, ENNReal.ofReal (Hfun t * t ^ (-σ₁ - 1)) = ∑' k : ℕ, psi k t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast hN1) ht
      have htpos : 0 < t := zero_lt_one.trans ht1
      have h2σ : 0 ≤ 2 - σ₁ := by dsimp [σ₁]; linarith
      have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      have hexp : HasSum (fun k : ℕ => ((2 - σ₁) * Real.log t) ^ k / (k ! : ℝ))
          (Real.exp ((2 - σ₁) * Real.log t)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((2 - σ₁) * Real.log t)
      have hmul : HasSum (fun k : ℕ =>
          ((2 - σ₁) ^ k / (k ! : ℝ)) * (Hfun t * (Real.log t) ^ k * t ^ (-3 : ℝ)))
          (Hfun t * t ^ (-σ₁ - 1)) := by
        have h1 := (hexp.mul_left (Hfun t)).mul_right (t ^ (-3 : ℝ))
        have hval : Hfun t * Real.exp ((2 - σ₁) * Real.log t) * t ^ (-3 : ℝ) =
            Hfun t * t ^ (-σ₁ - 1) := by
          rw [mul_comm (2 - σ₁), ← Real.rpow_def_of_pos htpos, mul_assoc, ← Real.rpow_add htpos]
          congr 2; ring
        rw [hval] at h1
        refine h1.congr_fun fun k => by rw [mul_pow]; ring
      rw [← hmul.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k =>
        mul_nonneg (div_nonneg (pow_nonneg h2σ k) (by positivity))
          (mul_nonneg (mul_nonneg (hH_nonneg t ht) (pow_nonneg hlog0 k))
            (Real.rpow_nonneg htpos.le _))) hmul.summable]
    rw [lintegral_congr_ae hpt, lintegral_tsum hpsi_meas]
    simp_rw [hpsi_lint]
    rw [ENNReal.ofReal_tsum_of_nonneg hc_nonneg hc_summable]
  have hInt_σ₁ : IntegrableOn (fun t : ℝ => Hfun t * t ^ (-σ₁ - 1)) (Set.Ioi (N : ℝ)) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => Hfun t * t ^ (-σ₁ - 1)) μ :=
      (aestronglyMeasurable_Hfun hN3).mul (measurable_id.pow_const _).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∀ᵐ t ∂μ, ‖Hfun t * t ^ (-σ₁ - 1)‖ₑ = ENNReal.ofReal (Hfun t * t ^ (-σ₁ - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : 0 < t := lt_trans (by positivity) ht
      rw [Real.enorm_eq_ofReal (mul_nonneg (hH_nonneg t ht) (Real.rpow_nonneg htpos.le _))]
    rw [lintegral_congr_ae heq, htonelli]
    exact ENNReal.ofReal_lt_top
  -- Holomorphic extension of exp(Ψ(s)) to {s | σ₁ < s.re}
  have hg0_diff : DifferentiableOn ℂ (gDeriv N 0) {s : ℂ | σ₁ < s.re} :=
    differentiableOn_g0_of_integrableOn hN3 hH_nonneg hInt_σ₁
  have hΨ_diff : DifferentiableOn ℂ Ψ {s : ℂ | σ₁ < s.re} := fun s hs =>
    (differentiableWithinAt_id.mul (hg0_diff s hs)).sub (hEtot_diff s).differentiableWithinAt
  have hzeta_ext : ∀ s : ℂ, σ₁ < s.re → zetaReg s = Complex.exp (Ψ s) := by
    have hopen : IsOpen {z : ℂ | σ₁ < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have hconn : IsPreconnected {z : ℂ | σ₁ < z.re} := (convex_halfSpace_re_gt σ₁).isPreconnected
    have han1 : AnalyticOnNhd ℂ zetaReg {z : ℂ | σ₁ < z.re} :=
      zetaReg_differentiable.differentiableOn.analyticOnNhd hopen
    have han2 : AnalyticOnNhd ℂ (fun z => Complex.exp (Ψ z)) {z : ℂ | σ₁ < z.re} :=
      hΨ_diff.cexp.analyticOnNhd hopen
    have hev : zetaReg =ᶠ[𝓝 (2 : ℂ)] (fun z => Complex.exp (Ψ z)) :=
      Filter.eventually_of_mem ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re))
        fun z hz => hzeta_eq_exp_Ψ z hz
    exact fun s hs => han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn
      (show σ₁ < (2 : ℂ).re by dsimp [σ₁]; linarith) hev hs
  -- Contradiction: σ₁ < σ₀ = sSup S, so there is σ ∈ S with σ₁ < σ
  have hlt_sup : σ₁ < σ₀ := by dsimp [σ₁]; linarith
  obtain ⟨σ, ⟨t, hzero⟩, hσ_gt⟩ := exists_lt_of_lt_csSup hS_nonempty hlt_sup
  have hne : zetaReg ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
    rw [hzeta_ext ((σ : ℂ) + (t : ℂ) * I) (by simp [hσ_gt])]
    exact Complex.exp_ne_zero _
  exact hne hzero

end SkewesH2Proof

theorem proof_H2 : OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R2.H2 :=
  SkewesH2Proof.skewes_R2_H2
end
theorem OMA.solution : type_of% @SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes :=
  OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R2.main proof_H1 proof_H2
