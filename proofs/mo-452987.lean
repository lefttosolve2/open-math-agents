import OMAStatements.S_mo_452987
import Mathlib

-- Problem: mo-452987
-- Upstream: https://mathoverflow.net/questions/452987
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_452987

open OMA.S_mo_452987

lemma exp_bound (z : ℂ) : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm z))

lemma cos_bound (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa [norm_mul] using exp_bound (z * Complex.I)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa [norm_mul] using exp_bound (-z * Complex.I)
  have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [← Complex.two_cos, norm_mul, Complex.norm_two] at h
  linarith

lemma sin_bound (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa [norm_mul] using exp_bound (z * Complex.I)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa [norm_mul] using exp_bound (-z * Complex.I)
  have h := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  have he := congrArg norm (Complex.two_sin (x := z))
  simp only [norm_mul, Complex.norm_two, Complex.norm_I, mul_one] at he
  linarith

lemma angle_bound (v : ℂ) (n : ℕ) {S : ℝ} (hv : ‖v‖ ≤ S) :
    Real.exp ‖angle v n‖ ≤ Real.exp (2 * S) ^ (n+1) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  simp only [angle, norm_mul, Complex.norm_two, Complex.norm_natCast]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ (n : ℝ) + 1 by positivity)]

noncomputable def bound (r S : ℝ) (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1)^2 * r^(exponent n - 1) * Real.exp (2*S)^(n+1)

lemma summable_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : ℝ) :
    Summable (bound r S) := by
  let A := Real.exp (2*S)
  have hA : 0 < A := Real.exp_pos _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / A by positivity) hr1
  have hbase0 : 0 ≤ r^N*A := by positivity
  have hbase1 : r^N*A < 1 := (lt_div_iff₀ hA).mp hN
  have hgeom := summable_pow_mul_geometric_of_norm_lt_one 2
    (r := r^N*A) (by simpa [Real.norm_of_nonneg hbase0] using hbase1)
  refine (hgeom.mul_left (8*A)).of_norm_bounded_eventually_nat ?_
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1] with n hn hn1
  have hp : N*n ≤ exponent n - 1 := by
    unfold exponent
    apply Nat.le_sub_of_add_le
    calc
      N*n+1 ≤ n*n+1 := Nat.add_le_add_right (Nat.mul_le_mul_right n hn) 1
      _ ≤ (n+1)^2 := by nlinarith
  have hrpow : r^(exponent n - 1) ≤ (r^N)^n := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hr0 hr1.le hp
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpoly : 2*((n : ℝ)+1)^2 ≤ 8*(n : ℝ)^2 := by nlinarith
  rw [bound, Real.norm_of_nonneg (by positivity)]
  change 2 * ((n : ℝ)+1)^2 * r^(exponent n-1) * A^(n+1) ≤ 8*A*((n : ℝ)^2*(r^N*A)^n)
  calc
    _ ≤ 8*(n : ℝ)^2 * (r^N)^n * A^(n+1) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ]; ring


lemma term_bounds {v q : ℂ} {r S : ℝ} (hq : ‖q‖ ≤ r) (hr : r ≤ 1)
    (hv : ‖v‖ ≤ S) (n : ℕ) :
    ‖thetaTerm v q n‖ ≤ bound r S n ∧
    ‖vTerm v q n‖ ≤ bound r S n ∧
    ‖qTerm v q n‖ ≤ bound r S n := by
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hq
  have hc := (cos_bound (angle v n)).trans (angle_bound v n hv)
  have hs := (sin_bound (angle v n)).trans (angle_bound v n hv)
  have hp (m : ℕ) : ‖q‖^m ≤ r^m :=
    pow_le_pow_left₀ (norm_nonneg q) hq _
  have hp' : ‖q‖^exponent n ≤ r^(exponent n-1) :=
    (hp _).trans (pow_le_pow_of_le_one hr0 hr (Nat.sub_le _ _))
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hcoef1 : (1 : ℝ) ≤ 2*((n : ℝ)+1)^2 := by nlinarith
  have hcoef2 : 2*((n : ℝ)+1) ≤ 2*((n : ℝ)+1)^2 := by nlinarith
  have hcoef3 : (exponent n : ℝ) ≤ 2*((n : ℝ)+1)^2 := by
    simp only [exponent, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    nlinarith
  simp only [thetaTerm, vTerm, qTerm, norm_mul, norm_pow, norm_neg, Complex.norm_two,
    Complex.norm_natCast, bound]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ r^(exponent n-1) * Real.exp (2*S)^(n+1) :=
        mul_le_mul hp' hc (norm_nonneg _) (by positivity)
      _ = 1 * r^(exponent n-1) * Real.exp (2*S)^(n+1) := by ring
      _ ≤ _ := by gcongr
  · gcongr
  · gcongr

lemma v_term_deriv (v q : ℂ) (n : ℕ) :
    HasDerivAt (fun w => thetaTerm w q n) (vTerm v q n) v := by
  have ha := (hasDerivAt_id v).const_mul (2 * ((n+1 : ℕ) : ℂ))
  simp only [id_eq, mul_one] at ha
  have hh := ha.ccos.const_mul (q^exponent n)
  change HasDerivAt (fun w => thetaTerm w q n)
    (q^exponent n * (-Complex.sin (angle v n) * (2 * ((n+1 : ℕ) : ℂ)))) v at hh
  have he : q^exponent n * (-Complex.sin (angle v n) * (2 * ((n+1 : ℕ) : ℂ))) =
      vTerm v q n := by unfold vTerm; ring
  rw [he] at hh
  exact hh

lemma q_term_deriv (v q : ℂ) (n : ℕ) :
    HasDerivAt (fun w => thetaTerm v w n) (qTerm v q n) q := by
  unfold thetaTerm qTerm
  exact (hasDerivAt_pow (exponent n) q).mul_const (Complex.cos (angle v n))

lemma results (v q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n => ‖thetaTerm v q n‖) ∧
    Summable (fun n => ‖vTerm v q n‖) ∧
    Summable (fun n => ‖qTerm v q n‖) ∧
    deriv (fun w => theta w q) v = 2 * (∑' n, vTerm v q n) ∧
    deriv (theta v) q = 2 * (∑' n, qTerm v q n) := by
  let r := (‖q‖ + 1) / 2
  let S := ‖v‖+1
  have hqr : ‖q‖ < r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hqr.le
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hvS : ‖v‖ < S := by dsimp [S]; linarith
  have hb := summable_bound hr0 hr1 S
  have ht := fun n => term_bounds hqr.le hr1.le hvS.le n
  have ht0 : Summable (thetaTerm v q) := hb.of_norm_bounded fun n => (ht n).1
  have htn : Summable (fun n => ‖thetaTerm v q n‖) :=
    hb.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (ht n).1)
  have hvn : Summable (fun n => ‖vTerm v q n‖) :=
    hb.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (ht n).2.1)
  have hqn : Summable (fun n => ‖qTerm v q n‖) :=
    hb.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (ht n).2.2)
  have hvball : v ∈ Metric.ball (0 : ℂ) S := by simpa [Metric.mem_ball, dist_zero_right] using hvS
  have hqball : q ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hqr
  have hvd : HasDerivAt (fun w : ℂ => ∑' n, thetaTerm w q n)
      (∑' n, vTerm v q n) v := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun n w => thetaTerm w q n)
      (g' := fun n w => vTerm w q n) hb Metric.isOpen_ball
      (convex_ball (0 : ℂ) S).isPreconnected (fun n w _ => v_term_deriv w q n)
      ?_ hvball ht0 hvball
    intro n w hw
    have hw' : ‖w‖ < S := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact (term_bounds hqr.le hr1.le hw'.le n).2.1
  have hqd : HasDerivAt (fun w : ℂ => ∑' n, thetaTerm v w n)
      (∑' n, qTerm v q n) q := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun n w => thetaTerm v w n)
      (g' := fun n w => qTerm v w n) hb Metric.isOpen_ball
      (convex_ball (0 : ℂ) r).isPreconnected (fun n w _ => q_term_deriv v w n)
      ?_ hqball ht0 hqball
    intro n w hw
    have hw' : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact (term_bounds hw'.le hr1.le hvS.le n).2.2
  exact ⟨htn, hvn, hqn, ((hvd.const_mul 2).const_add 1).deriv,
    ((hqd.const_mul 2).const_add 1).deriv⟩

end OMA.Aux_mo_452987

theorem OMA.solution : type_of% @OMA.S_mo_452987.main := by
  intro v q C hq _
  obtain ⟨ht, hv, hq', hdv, hdq⟩ := OMA.Aux_mo_452987.results v q hq
  exact ⟨ht, hv, hq', by rw [hdv], by rw [hdq], by rw [hdv, hdq]⟩
