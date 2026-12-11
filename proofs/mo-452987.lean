-- Upstream: statements/mo-452987.lean (declaration OMA.S_mo_452987.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_452987
import Mathlib

open OMA.S_mo_452987

namespace SB452987

lemma ncos (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cos]
  have h1 := Complex.norm_exp_le_exp_norm (z * Complex.I)
  have h2 := Complex.norm_exp_le_exp_norm (-z * Complex.I)
  have e1 : ‖z * Complex.I‖ = ‖z‖ := by simp
  have e2 : ‖-z * Complex.I‖ = ‖z‖ := by simp
  rw [e1] at h1; rw [e2] at h2
  rw [norm_div]
  have : ‖(2:ℂ)‖ = 2 := by simp
  rw [this, div_le_iff₀ (by norm_num)]
  calc _ ≤ ‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

lemma G {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (c : ℝ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^2 * r^(n*n) * Real.exp (c*((n:ℝ)+1))) := by
  have ht : Filter.Tendsto (fun n : ℕ => r^n * Real.exp c) Filter.atTop (nhds (0 * Real.exp c)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const _
  rw [zero_mul] at ht
  have hev : ∀ᶠ n : ℕ in Filter.atTop, r^n * Real.exp c ≤ 1/2 :=
    ht.eventually (ge_mem_nhds (by norm_num))
  have hs : Summable (fun n : ℕ => Real.exp c * (((n:ℝ)+1)^2 * (1/2:ℝ)^n)) := by
    apply Summable.mul_left
    have := (summable_nat_add_iff 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1/2:ℝ)) (by norm_num))
    have h2 : Summable (fun n : ℕ => (2:ℝ) * (((n+1:ℕ):ℝ)^2 * (1/2:ℝ)^(n+1))) := this.mul_left 2
    refine h2.congr (fun n => ?_)
    push_cast; ring
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [hev] with n hn
  have hpos : 0 ≤ r^n * Real.exp c := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have e : r^(n*n) * Real.exp (c*((n:ℝ)+1)) = Real.exp c * (r^n * Real.exp c)^n := by
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, show c*((n:ℝ)+1) = c + n*c by ring, Real.exp_add]; ring
  rw [mul_assoc, e]
  have : (r^n * Real.exp c)^n ≤ (1/2:ℝ)^n := pow_le_pow_left₀ hpos hn n
  have hp : (0:ℝ) ≤ ((n:ℝ)+1)^2 := by positivity
  calc ((n:ℝ)+1)^2 * (Real.exp c * (r^n * Real.exp c)^n)
      = Real.exp c * (((n:ℝ)+1)^2 * (r^n * Real.exp c)^n) := by ring
    _ ≤ Real.exp c * (((n:ℝ)+1)^2 * (1/2:ℝ)^n) := by gcongr

lemma bnd (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (n k : ℕ) (hk : n*n ≤ k) (z : ℂ) (a : ℝ)
    (ha : ‖z‖ ≤ a) (m : ℝ) (_hm0 : 0 ≤ m) (hm : m ≤ ((n:ℝ)+1)^2) :
    m * r^k * ‖Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * z)‖ ≤
      ((n:ℝ)+1)^2 * r^(n*n) * Real.exp ((2*a)*((n:ℝ)+1)) := by
  have hc := ncos (2 * ((n + 1 : ℕ) : ℂ) * z)
  have hn : ‖2 * ((n + 1 : ℕ) : ℂ) * z‖ = 2 * ((n:ℝ)+1) * ‖z‖ := by
    rw [norm_mul, norm_mul]; push_cast
    have : ‖((n:ℂ)+1)‖ = (n:ℝ)+1 := by exact_mod_cast Complex.norm_natCast (n+1)
    rw [this]; simp
  rw [hn] at hc
  have hc2 : ‖Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * z)‖ ≤ Real.exp ((2*a)*((n:ℝ)+1)) :=
    hc.trans (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z]))
  have hr : r^k ≤ r^(n*n) := pow_le_pow_of_le_one h0 h1 hk
  have : 0 ≤ r^k := pow_nonneg h0 k
  calc m * r^k * ‖Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * z)‖
      ≤ ((n:ℝ)+1)^2 * r^(n*n) * Real.exp ((2*a)*((n:ℝ)+1)) := by
        gcongr

lemma nsin (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.sin]
  have h1 := Complex.norm_exp_le_exp_norm (z * Complex.I)
  have h2 := Complex.norm_exp_le_exp_norm (-z * Complex.I)
  have e1 : ‖z * Complex.I‖ = ‖z‖ := by simp
  have e2 : ‖-z * Complex.I‖ = ‖z‖ := by simp
  rw [e1] at h1; rw [e2] at h2
  rw [norm_div, norm_mul]
  have : ‖(2:ℂ)‖ = 2 := by simp
  rw [this, Complex.norm_I, mul_one, div_le_iff₀ (by norm_num)]
  calc _ ≤ ‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

lemma bnd' (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (n k : ℕ) (hk : n*n ≤ k) (z w : ℂ)
    (hw : ‖w‖ ≤ Real.exp ‖2 * ((n + 1 : ℕ) : ℂ) * z‖) :
    r^k * ‖w‖ ≤ r^(n*n) * Real.exp ((2*‖z‖)*((n:ℝ)+1)) := by
  have hr : r^k ≤ r^(n*n) := pow_le_pow_of_le_one h0 h1 hk
  have hn : ‖2 * ((n + 1 : ℕ) : ℂ) * z‖ = 2 * ((n:ℝ)+1) * ‖z‖ := by
    rw [norm_mul, norm_mul, Complex.norm_natCast]; push_cast; simp
  rw [hn] at hw
  have hc2 : ‖w‖ ≤ Real.exp ((2*‖z‖)*((n:ℝ)+1)) := hw.trans (le_of_eq (by ring_nf))
  have : 0 ≤ r^k := pow_nonneg h0 k
  calc r^k * ‖w‖ ≤ r^(n*n) * Real.exp ((2*‖z‖)*((n:ℝ)+1)) := by gcongr

lemma sq_le (n : ℕ) : n*n ≤ exponent n := by unfold exponent; nlinarith
lemma sq_le' (n : ℕ) : n*n ≤ exponent n - 1 := by
  unfold exponent; rw [show (n+1)^2 = n*n + 2*n + 1 by ring]; omega

end SB452987

open SB452987

theorem OMA.solution : type_of% @OMA.S_mo_452987.main := by
  intro v q C hq _
  set r := ‖q‖ with hr
  have r0 : 0 ≤ r := norm_nonneg q
  -- v-derivative
  set F : ℕ → ℂ → ℂ := fun n w => thetaTerm w q n with hF
  have hFd : ∀ n, DifferentiableOn ℂ (F n) Set.univ := fun n => by
    intro w _; simp only [hF, thetaTerm, angle]; fun_prop
  have hFb : ∀ n (w : ℂ), w ∈ Metric.ball v 1 → ‖F n w‖ ≤
      ((n:ℝ)+1)^2 * r^(n*n) * Real.exp ((2*(‖v‖+1))*((n:ℝ)+1)) := by
    intro n w hw
    have hw' : ‖w‖ ≤ ‖v‖ + 1 := by
      have := norm_le_norm_add_norm_sub' w v
      rw [Metric.mem_ball, dist_eq_norm] at hw; linarith
    simp only [hF, thetaTerm, angle, norm_mul, norm_pow]
    have := bnd r r0 hq.le n (exponent n) (sq_le n) w (‖v‖+1) hw' 1 zero_le_one
      (by nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
    simpa using this
  have hsv := G r0 hq (2*(‖v‖+1))
  have hDv : HasSum (fun n => deriv (F n) v) (deriv (fun w => ∑' n, F n w) v) :=
    Complex.hasSum_deriv_of_summable_norm hsv (fun n => (hFd n).mono (Set.subset_univ _)) Metric.isOpen_ball
      hFb (Metric.mem_ball_self one_pos)
  have hdiffv : DifferentiableAt ℂ (fun w => ∑' n, F n w) v :=
    (Complex.differentiableOn_tsum_of_summable_norm hsv (fun n => (hFd n).mono (Set.subset_univ _))
      Metric.isOpen_ball hFb).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  have hderF : ∀ n, deriv (F n) v = vTerm v q n := by
    intro n
    have h : HasDerivAt (F n) (q ^ exponent n * (-Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * v) *
        (2 * ((n + 1 : ℕ) : ℂ)))) v := by
      have := ((hasDerivAt_id v).const_mul (2 * ((n + 1 : ℕ) : ℂ))).ccos.const_mul (q ^ exponent n)
      simpa only [id, mul_one, hF, thetaTerm, angle] using this
    rw [h.deriv, vTerm, angle]; ring
  have dv : deriv (fun w => theta w q) v = 2 * ∑' n, vTerm v q n := by
    have e : (fun w => theta w q) = fun w => 1 + 2 * ∑' n, F n w := rfl
    rw [e, deriv_const_add, deriv_const_mul _ hdiffv, ← hDv.tsum_eq]
    simp only [hderF]
  -- q-derivative
  set ρ := (r + 1) / 2 with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  have ρ1 : ρ < 1 := by linarith
  have rρ : r < ρ := by linarith
  set H : ℕ → ℂ → ℂ := fun n w => thetaTerm v w n with hH
  have hHd : ∀ n, DifferentiableOn ℂ (H n) Set.univ := fun n => by
    intro w _; simp only [hH, thetaTerm, angle]; fun_prop
  have hHb : ∀ n (w : ℂ), w ∈ Metric.ball 0 ρ → ‖H n w‖ ≤
      ((n:ℝ)+1)^2 * ρ^(n*n) * Real.exp ((2*‖v‖)*((n:ℝ)+1)) := by
    intro n w hw
    rw [mem_ball_zero_iff] at hw
    simp only [hH, thetaTerm, angle, norm_mul, norm_pow]
    have h1 : ‖w‖^exponent n ≤ ρ^exponent n := pow_le_pow_left₀ (norm_nonneg _) hw.le _
    have := bnd ρ ρ0 ρ1.le n (exponent n) (sq_le n) v ‖v‖ le_rfl 1 zero_le_one
      (by nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
    rw [one_mul] at this
    calc ‖w‖ ^ exponent n * ‖Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * v)‖
        ≤ ρ ^ exponent n * ‖Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * v)‖ := by gcongr
      _ ≤ _ := this
  have hsq := G ρ0 ρ1 (2*‖v‖)
  have hqb : q ∈ Metric.ball (0:ℂ) ρ := by rw [mem_ball_zero_iff]; exact rρ
  have hDq : HasSum (fun n => deriv (H n) q) (deriv (fun w => ∑' n, H n w) q) :=
    Complex.hasSum_deriv_of_summable_norm hsq (fun n => (hHd n).mono (Set.subset_univ _)) Metric.isOpen_ball
      hHb hqb
  have hdiffq : DifferentiableAt ℂ (fun w => ∑' n, H n w) q :=
    (Complex.differentiableOn_tsum_of_summable_norm hsq (fun n => (hHd n).mono (Set.subset_univ _))
      Metric.isOpen_ball hHb).differentiableAt (Metric.isOpen_ball.mem_nhds hqb)
  have hderH : ∀ n, deriv (H n) q = qTerm v q n := by
    intro n
    have h := (hasDerivAt_pow (exponent n) q).mul_const (Complex.cos (angle v n))
    simp only [hH, thetaTerm]
    rw [h.deriv, qTerm]
  have dq : deriv (theta v) q = 2 * ∑' n, qTerm v q n := by
    have e : theta v = fun w => 1 + 2 * ∑' n, H n w := rfl
    rw [e, deriv_const_add, deriv_const_mul _ hdiffq, ← hDq.tsum_eq]
    simp only [hderH]
  have hB : ∀ n, r ^ exponent n * ‖Complex.cos (angle v n)‖ ≤ r^(n*n) * Real.exp ((2*‖v‖)*((n:ℝ)+1)) :=
    fun n => bnd' r r0 hq.le n (exponent n) (sq_le n) v _ (ncos _)
  have hS : ∀ n, r ^ exponent n * ‖Complex.sin (angle v n)‖ ≤ r^(n*n) * Real.exp ((2*‖v‖)*((n:ℝ)+1)) :=
    fun n => bnd' r r0 hq.le n (exponent n) (sq_le n) v _ (nsin _)
  have hB' : ∀ n, r ^ (exponent n - 1) * ‖Complex.cos (angle v n)‖ ≤ r^(n*n) * Real.exp ((2*‖v‖)*((n:ℝ)+1)) :=
    fun n => bnd' r r0 hq.le n (exponent n - 1) (sq_le' n) v _ (ncos _)
  have h1n : ∀ n : ℕ, (1:ℝ) ≤ ((n:ℝ)+1)^2 := fun n => by nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hG := G r0 hq (2*‖v‖)
  have hE : ∀ n : ℕ, 0 ≤ r^(n*n) * Real.exp ((2*‖v‖)*((n:ℝ)+1)) := fun n => by positivity
  refine ⟨?_, ?_, ?_, by rw [dv], by rw [dq], by rw [dv, dq]⟩
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hG
    rw [thetaTerm, norm_mul, norm_pow, ← hr, mul_assoc]
    exact (hB n).trans (le_mul_of_one_le_left (hE n) (h1n n))
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hG.mul_left 2)
    rw [vTerm, norm_mul, norm_mul, norm_pow, norm_neg, norm_mul, Complex.norm_natCast, ← hr]
    have e2 : ‖(2:ℂ)‖ = 2 := by simp
    rw [e2]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ ((n:ℝ)+1)^2 := by push_cast; nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    have hx : 0 ≤ r ^ exponent n * ‖Complex.sin (angle v n)‖ := by positivity
    calc 2 * ((n + 1 : ℕ) : ℝ) * r ^ exponent n * ‖Complex.sin (angle v n)‖
        = 2 * (((n + 1 : ℕ) : ℝ) * (r ^ exponent n * ‖Complex.sin (angle v n)‖)) := by ring
      _ ≤ 2 * (((n:ℝ)+1)^2 * (r^(n*n) * Real.exp ((2*‖v‖)*((n:ℝ)+1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hn1 (hS n) hx (by positivity)) (by norm_num)
      _ = _ := by ring
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hG
    rw [qTerm, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, ← hr]
    have hn1 : ((exponent n : ℕ) : ℝ) = ((n:ℝ)+1)^2 := by unfold exponent; push_cast; ring
    rw [hn1]
    calc _ = ((n:ℝ)+1)^2 * (r ^ (exponent n - 1) * ‖Complex.cos (angle v n)‖) := by ring
      _ ≤ ((n:ℝ)+1)^2 * (r^(n*n) * Real.exp ((2*‖v‖)*((n:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left (hB' n) (by positivity)
      _ = _ := by ring
