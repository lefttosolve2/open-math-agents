import OMAStatements.S_mo_41421
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped ContDiff
open Real
noncomputable section
open OMA.S_mo_41421

private def A : ℝ × ℝ →L[ℝ] ℂ :=
  (-(π^2) : ℝ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

private def B : ℝ × ℝ →L[ℝ] ℂ :=
  ((π : ℂ) * Complex.I) • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def phase (n : ℕ) : ℝ × ℝ →L[ℝ] ℂ := ((n:ℝ)^2) • A + (n:ℝ) • B

private def coeff (n : ℕ) : ℂ := if Odd n then ((4 / (n:ℝ) / π : ℝ) : ℂ) else 0

private def heat (z : ℝ × ℝ) : ℝ :=
  (∑' n, Complex.exp (phase n z) * coeff n).im


private lemma smoothExp (s : Set (ℝ × ℝ)) (ho : IsOpen s) (hc : IsPreconnected s)
    (L : ℕ → (ℝ × ℝ →L[ℝ] ℂ)) (k : ℕ)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F] (a : ℕ → F)
    (hm : ∀ j : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ z ∈ s,
      ‖L n‖^j * ‖Complex.exp (L n z) • a n‖ ≤ u n) :
    ContDiffOn ℝ k (fun z => ∑' n, Complex.exp (L n z) • a n) s := by
  induction k generalizing F with
  | zero =>
    obtain ⟨u, hu, h⟩ := hm 0
    simp only [pow_zero, one_mul] at h
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_tsum (fun n => (((L n).continuous.cexp).smul continuous_const).continuousOn) hu h
  | succ k ih =>
    let b : ℕ → (ℝ × ℝ →L[ℝ] F) := fun n => (L n).smulRight (a n)
    have normb (n : ℕ) : ‖b n‖ ≤ ‖L n‖ * ‖a n‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro y
      change ‖L n y • a n‖ ≤ _
      rw [norm_smul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((L n).le_opNorm y) (norm_nonneg _)
    have hb : ∀ j : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ z ∈ s,
        ‖L n‖^j * ‖Complex.exp (L n z) • b n‖ ≤ u n := by
      intro j
      obtain ⟨u, hu, h⟩ := hm (j+1)
      refine ⟨u, hu, fun n z hz => le_trans ?_ (h n z hz)⟩
      rw [pow_succ, norm_smul, norm_smul]
      calc
        _ ≤ ‖L n‖ ^ j * (‖Complex.exp (L n z)‖ * (‖L n‖ * ‖a n‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (normb n) (norm_nonneg _)) (by positivity)
        _ = _ := by ring
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ho.uniqueDiffOn]
    refine ⟨by simp, _, ih b hb, ?_⟩
    intro x hx
    obtain ⟨u, hu, h⟩ := hm 0
    obtain ⟨v, hv, h'⟩ := hb 0
    simp only [pow_zero, one_mul] at h h'
    have d (n : ℕ) (z : ℝ × ℝ) (_ : z ∈ s) :
        HasFDerivAt (fun y => Complex.exp (L n y) • a n) (Complex.exp (L n z) • b n) z := by
      rw [show Complex.exp (L n z) • b n = (Complex.exp (L n z) • L n).smulRight (a n) by
        apply ContinuousLinearMap.ext
        intro y
        simp [b, mul_smul]]
      exact ((L n).hasFDerivAt.cexp.smul_const (a n))
    exact (hasFDerivAt_tsum_of_isPreconnected hv ho hc d h' hx
      (Summable.of_norm_bounded hu (fun n => h n x hx)) hx).hasFDerivWithinAt

private lemma regular (z : ℝ × ℝ) (ht : 0 < z.1) : ContDiffAt ℝ ∞ sineSeries z := by
  let δ := z.1 / 2
  let s : Set (ℝ × ℝ) := {w | δ < w.1}
  have hp : 0 < δ := half_pos ht
  have ho : IsOpen s := isOpen_lt continuous_const continuous_fst
  have hc : IsPreconnected s :=
    (convex_halfSpace_gt (𝕜 := ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ).isLinear δ).isPreconnected
  have hm : ∀ j : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ w ∈ s,
      ‖phase n‖^j * ‖Complex.exp (phase n w) • coeff n‖ ≤ u n := by
    intro j
    have hj := summable_pow_mul_exp_neg_nat_mul (2*j) (show 0 < π^2*δ by positivity)
    refine ⟨_, hj.mul_left ((‖A‖+‖B‖)^j * (4/π)), ?_⟩
    intro n w hw
    change δ < w.1 at hw
    have hsq : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    have hl : ‖phase n‖ ≤ (‖A‖+‖B‖) * (n:ℝ)^2 := by
      unfold phase
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^2),
        Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
      nlinarith [mul_le_mul_of_nonneg_right hsq (norm_nonneg B)]
    have hr : (phase n w).re = -(π^2*w.1) * (n:ℝ)^2 := by
      simp [phase, A, B, pow_two, Complex.real_smul]
      ring
    have hd : ‖Complex.exp (phase n w)‖ ≤ exp (-(π^2*δ) * n) := by
      rw [Complex.norm_exp, hr]
      apply exp_le_exp.mpr
      exact (mul_le_mul_of_nonpos_left hsq (show -(π^2*w.1) ≤ 0 by
        have : 0 < w.1 := hp.trans hw
        exact neg_nonpos.mpr (by positivity))).trans
        (mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hw.le (sq_nonneg π))) (by positivity))
    have ha : ‖coeff n‖ ≤ 4/π := by
      unfold coeff
      split
      next hn =>
        have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn.pos
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (div_le_self (by norm_num) hn') pi_pos.le
      next => simp; positivity
    rw [norm_smul]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hl j)
      (mul_le_mul hd ha (norm_nonneg _) (exp_pos _).le) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_pow, ← pow_mul]
    ring
  have smooth : ContDiffOn ℝ ∞ (fun w => ∑' n, Complex.exp (phase n w) • coeff n) s :=
    contDiffOn_infty.mpr fun k => smoothExp s ho hc phase k coeff hm
  have hreg : ContDiffAt ℝ ∞ heat z := Complex.imCLM.contDiff.contDiffAt.comp z
    (smooth.contDiffAt (ho.mem_nhds (show z ∈ s from half_lt_self ht)))
  have eq : ∀ w ∈ s, heat w = sineSeries w := by
    intro w hw
    obtain ⟨u, hu, hu'⟩ := hm 0
    simp only [pow_zero, one_mul] at hu'
    have summ : Summable fun n => Complex.exp (phase n w) * coeff n :=
      Summable.of_norm_bounded hu (fun n => hu' n w hw)
    unfold heat sineSeries
    rw [Complex.im_tsum summ]
    apply tsum_congr
    intro n
    have hr : (phase n w).re = -(π^2*w.1) * (n:ℝ)^2 := by
      simp [phase, A, B, pow_two, Complex.real_smul]
      ring
    have hi : (phase n w).im = n*π*w.2 := by
      simp [phase, A, B, pow_two, Complex.real_smul]
      ring
    simp only [coeff]
    split
    · simp [Complex.mul_im, Complex.exp_im, hr, hi]
    · simp
  exact hreg.congr_of_eventuallyEq (Filter.eventually_of_mem (ho.mem_nhds (show z ∈ s from half_lt_self ht))
    (fun w hw => (eq w hw).symm))

private lemma sides (t : ℝ) : sineSeries (t,0) = 0 ∧ sineSeries (t,1) = 0 := by
  simp [sineSeries, Real.sin_nat_mul_pi]

theorem OMA.solution : type_of% @OMA.S_mo_41421.main := by
  refine ⟨regular, sides, ?_⟩
  constructor
  · intro R S hb hc hg k
    induction k with
    | zero => exact hb
    | succ k ih =>
      intro b hb'
      have hp : 0 < b/2 := by linarith
      have lt : b/2 < b := by linarith
      exact hg k _ _ hp lt (hc k _ _ hp lt (ih _ hp))
  intro F C r hr hf he
  have h (k : ℕ) : Summable fun n : ℕ => (n:ℝ)^(2*k) * exp (-r * (n:ℝ)^2) := by
    apply (summable_pow_mul_exp_neg_nat_mul (2*k) hr).of_nonneg_of_le
    · intro n
      positivity
    · intro n
      have hsq : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hr.le))) (by positivity)
  exact contDiff_tsum hf (fun k _ => (h k).mul_left (C k)) (fun k n x _ => he k n x)
