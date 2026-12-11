import OMAStatements.S_mo_150024
import Mathlib

-- Problem: mo-150024
-- Upstream: https://mathoverflow.net/questions/150024
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory Set
open scoped BigOperators


namespace OMA.Aux_mo_150024

open OMA.S_mo_150024

private lemma weight_pos (x t : ℝ) : 0 < weight x t :=
  Real.exp_pos _

private lemma weight_le_one {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : weight x t ≤ 1 := by
  unfold weight
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hx (sq_nonneg (Real.sinh (t / 2)))])

private lemma weight_zero (x : ℝ) : weight x 0 = 1 := by
  simp [weight]

private lemma weight_anti {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) :
    weight x b ≤ weight x a := by
  apply Real.exp_le_exp.mpr
  have hs : Real.sinh (a / 2) ≤ Real.sinh (b / 2) :=
    Real.sinh_le_sinh.mpr (by linarith)
  have hs₀ : 0 ≤ Real.sinh (a / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hs₀ hs 2) (by linarith)

private lemma continuous_weight (x : ℝ) : Continuous (weight x) := by
  unfold weight
  fun_prop

private lemma half_weight_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    weight (x / 2) t ≤ Real.exp (1 / 4) * Real.exp (-(Real.sqrt x / 2) * t) := by
  unfold weight
  rw [← Real.exp_add, Real.exp_le_exp]
  have hs : t / 2 ≤ Real.sinh (t / 2) :=
    Real.self_le_sinh_iff.mpr (by linarith)
  have hsq := pow_le_pow_left₀ (show 0 ≤ t / 2 by positivity) hs 2
  calc
    _ ≤ -x * (t / 2) ^ 2 := by
      rw [show 2 * (x / 2) = x by ring]
      exact mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hx)
    _ ≤ _ := by
      have h := sq_nonneg (Real.sqrt x * t / 2 - 1 / 2)
      rw [show (Real.sqrt x * t / 2 - 1 / 2) ^ 2 =
        (Real.sqrt x) ^ 2 * t ^ 2 / 4 - Real.sqrt x * t / 2 + 1 / 4 by ring,
        Real.sq_sqrt hx] at h
      linarith

private lemma moment_domination (k : ℕ) {x R t : ℝ} (hx : 0 ≤ x)
    (hR : 0 ≤ R) (ht : R ≤ t) :
    t ^ k * weight x t ≤
      (weight (x / 2) R * Real.exp (1 / 4)) *
        (t ^ k * Real.exp (-(Real.sqrt x / 2) * t)) := by
  have ht₀ := hR.trans ht
  have hsplit : weight x t = weight (x / 2) t * weight (x / 2) t := by
    unfold weight
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = t ^ k * (weight (x / 2) t * weight (x / 2) t) := by rw [hsplit]
    _ ≤ t ^ k * (weight (x / 2) R * (Real.exp (1 / 4) *
          Real.exp (-(Real.sqrt x / 2) * t))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (weight_anti (by positivity) hR ht) (half_weight_le hx ht₀)
          (weight_pos _ _).le (weight_pos _ _).le) (pow_nonneg ht₀ k)
    _ = _ := by ring

private lemma exp_moment_integrable (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-a * t)) (Ioi 0) := by
  simpa only [Real.rpow_natCast, Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ))
      ((by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg k)) zero_lt_one ha)

private lemma exp_moment_integral (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t)) =
      (k.factorial : ℝ) / a ^ (k + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (k : ℝ)) zero_lt_one
    ((by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg k)) ha
  simp only [Real.rpow_one, Real.rpow_natCast, div_one, mul_one, Real.Gamma_nat_eq_factorial] at h
  rw [h, Real.rpow_neg ha.le, ← Nat.cast_succ, Real.rpow_natCast, div_eq_mul_inv, mul_comm]

private lemma integrable_moment (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ k * weight x t) (Ioi 0) := by
  have hi := (exp_moment_integrable k (a := Real.sqrt x / 2) (by positivity)).const_mul
    (weight (x / 2) 0 * Real.exp (1 / 4))
  refine hi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall fun t ht => ?_))
  · exact ((continuous_id.pow k).mul (continuous_weight x)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht.le k) (weight_pos _ _).le)]
    exact moment_domination k hx.le le_rfl ht.le

private lemma integral_tail_le (k : ℕ) {x R : ℝ} (hx : 0 < x) (hR : 0 ≤ R) :
    (∫ t in Ioi R, t ^ k * weight x t) ≤ tailBound k x R := by
  let a := Real.sqrt x / 2
  let C := weight (x / 2) R * Real.exp (1 / 4)
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 ≤ C := mul_nonneg (weight_pos _ _).le (Real.exp_pos _).le
  have hi : IntegrableOn (fun t : ℝ => C * (t ^ k * Real.exp (-a * t))) (Ioi 0) :=
    (exp_moment_integrable k ha).const_mul C
  have hsub : Ioi R ⊆ Ioi (0 : ℝ) := fun _ ht => hR.trans_lt ht
  calc
    _ ≤ ∫ t in Ioi R, C * (t ^ k * Real.exp (-a * t)) :=
      setIntegral_mono_on ((integrable_moment k hx).mono_set hsub)
        (hi.mono_set hsub) measurableSet_Ioi
        (fun _ ht => moment_domination k hx.le hR ht.le)
    _ ≤ ∫ t in Ioi (0 : ℝ), C * (t ^ k * Real.exp (-a * t)) :=
      setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Ioi).2
        (Filter.Eventually.of_forall fun t ht =>
          mul_nonneg hC (mul_nonneg (pow_nonneg ht.le k) (Real.exp_pos _).le)))
        (Filter.Eventually.of_forall hsub)
    _ = tailBound k x R := by
      rw [integral_const_mul, exp_moment_integral k ha]
      rfl

private lemma mesh_integral (f : ℝ → ℝ) (hf : Continuous f) (h : ℝ) (n : ℕ) :
    (∫ t in (0 : ℝ)..(h * (n : ℝ)), f t) =
      ∑ j ∈ Finset.range n, ∫ t in (h * (j : ℝ))..(h * ((j + 1 : ℕ) : ℝ)), f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

private lemma mesh_denom_le {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (n : ℕ) :
    meshMoment 0 x h n ≤ ∫ t in (0 : ℝ)..(h * (n : ℝ)), weight x t := by
  rw [mesh_integral (weight x) (continuous_weight x), meshMoment, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  let a := h * (j : ℝ)
  let b := h * ((j + 1 : ℕ) : ℝ)
  have hba : b - a = h := by simp [a, b, Nat.cast_add, mul_add]
  have hab : a ≤ b := by linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  simp only [pow_zero, one_mul]
  change h * weight x b ≤ ∫ t in a..b, weight x t
  rw [← hba, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
    ((continuous_weight x).intervalIntegrable _ _)
    (fun t ht => weight_anti hx (ha.trans ht.1) ht.2)

private lemma centered_cell {x a b R c : ℝ} (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R) (hc : 0 ≤ c) (hcR : c ≤ R ^ 2) :
    |(∫ t in a..b, (t ^ 2 - c) * weight x t) -
        (b - a) * ((b ^ 2 - c) * weight x b)| ≤
      (R ^ 2 * (weight x a - weight x b) + (b ^ 2 - a ^ 2)) * (b - a) := by
  have hf : Continuous (fun t : ℝ => (t ^ 2 - c) * weight x t) :=
    ((continuous_id.pow 2).sub continuous_const).mul (continuous_weight x)
  rw [← smul_eq_mul, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), ← Real.norm_eq_abs]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => (t ^ 2 - c) * weight x t - (b ^ 2 - c) * weight x b)
    (a := a) (b := b)
    (C := R ^ 2 * (weight x a - weight x b) + (b ^ 2 - a ^ 2))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hbound
  apply hbound
  intro t ht
  rw [uIoc_of_le hab] at ht
  have ht₀ := ha.trans ht.1.le
  have htw := weight_anti hx ht₀ ht.2
  have hwt := weight_anti hx ha ht.1.le
  have hts := pow_le_pow_left₀ ht₀ ht.2 2
  have hst := pow_le_pow_left₀ ha ht.1.le 2
  have htR := pow_le_pow_left₀ ht₀ (ht.2.trans hb) 2
  have htc : |t ^ 2 - c| ≤ R ^ 2 := abs_le.mpr
    ⟨by linarith [sq_nonneg t], by linarith⟩
  rw [Real.norm_eq_abs, show (t ^ 2 - c) * weight x t - (b ^ 2 - c) * weight x b =
    (t ^ 2 - c) * (weight x t - weight x b) + (t ^ 2 - b ^ 2) * weight x b by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr htw),
    abs_of_nonpos (sub_nonpos.mpr hts), abs_of_pos (weight_pos _ _)]
  apply add_le_add
  · exact mul_le_mul htc (sub_le_sub_right hwt _) (sub_nonneg.mpr htw) (sq_nonneg _)
  · rw [neg_sub]
    simpa only [mul_one] using
      (mul_le_mul (sub_le_sub_left hst _) (weight_le_one hx b)
        (weight_pos _ _).le (sub_nonneg.mpr (hst.trans hts)))

private lemma centered_mesh {x h c : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (n : ℕ)
    (hc : 0 ≤ c) (hcR : c ≤ (h * (n : ℝ)) ^ 2)
    (hcmesh : meshMoment 2 x h n = c * meshMoment 0 x h n) :
    |∫ t in (0 : ℝ)..(h * (n : ℝ)), (t ^ 2 - c) * weight x t| ≤
      2 * h * (h * (n : ℝ)) ^ 2 := by
  let p : ℕ → ℝ := fun j => h * (j : ℝ)
  let f : ℝ → ℝ := fun t => (t ^ 2 - c) * weight x t
  have hf : Continuous f := ((continuous_id.pow 2).sub continuous_const).mul (continuous_weight x)
  have hzero : (∑ j ∈ Finset.range n, h * f (p (j + 1))) = 0 := by
    have heq : (∑ j ∈ Finset.range n, h * f (p (j + 1))) =
        meshMoment 2 x h n - c * meshMoment 0 x h n := by
      simp only [f, p, meshMoment, sub_mul, pow_zero, one_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq, hcmesh, sub_self]
  have htelw : (∑ j ∈ Finset.range n, (weight x (p j) - weight x (p (j + 1)))) =
      1 - weight x (p n) := by
    have hp₀ : p 0 = 0 := by simp [p]
    simpa only [neg_sub_neg, hp₀, weight_zero] using
      (Finset.sum_range_sub (fun j => -weight x (p j)) n)
  have htels : (∑ j ∈ Finset.range n, (p (j + 1) ^ 2 - p j ^ 2)) = p n ^ 2 := by
    have hp₀ : p 0 ^ 2 = 0 := by norm_num [p]
    calc
      _ = p n ^ 2 - p 0 ^ 2 := Finset.sum_range_sub (fun j => p j ^ 2) n
      _ = _ := by rw [hp₀, sub_zero]
  change |∫ t in (0 : ℝ)..(p n), f t| ≤ 2 * h * (p n) ^ 2
  calc
    _ = |∑ j ∈ Finset.range n, ((∫ t in (p j)..(p (j + 1)), f t) -
        h * f (p (j + 1)))| := by
      rw [Finset.sum_sub_distrib, hzero, sub_zero, mesh_integral f hf h n]
    _ ≤ ∑ j ∈ Finset.range n, |(∫ t in (p j)..(p (j + 1)), f t) -
        h * f (p (j + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n,
        (p n ^ 2 * (weight x (p j) - weight x (p (j + 1))) +
          (p (j + 1) ^ 2 - p j ^ 2)) * h := by
      apply Finset.sum_le_sum
      intro j hj
      have ha : 0 ≤ p j := by dsimp [p]; positivity
      have hba : p (j + 1) - p j = h := by simp [p, Nat.cast_add, mul_add]
      have hab : p j ≤ p (j + 1) := by linarith
      have hb : p (j + 1) ≤ p n :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.mem_range.mp hj) hh
      simpa only [hba] using centered_cell hx ha hab hb hc hcR
    _ = (p n ^ 2 * (1 - weight x (p n)) + p n ^ 2) * h := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, htelw, htels]
    _ ≤ _ := by
      have h := mul_nonneg (mul_nonneg (sq_nonneg (p n)) (weight_pos x (p n)).le) hh
      linarith

private lemma exp_cosh_eq (x t : ℝ) :
    Real.exp (-x * Real.cosh t) = Real.exp (-x) * weight x t := by
  unfold weight
  rw [← Real.exp_add]
  have h := Real.cosh_sq_sub_sinh_sq (t / 2)
  have ht : Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := by
    conv_lhs => rw [show t = 2 * (t / 2) by ring, Real.cosh_two_mul]
    linarith
  rw [ht]
  congr 1
  ring

private lemma ratio_eq (x : ℝ) :
    besselRatio x = (∫ t in Ioi (0 : ℝ), t ^ 2 * weight x t) /
      (∫ t in Ioi (0 : ℝ), weight x t) := by
  simp only [besselRatio, exp_cosh_eq]
  simp_rw [show ∀ t : ℝ, t ^ 2 * (Real.exp (-x) * weight x t) =
    Real.exp (-x) * (t ^ 2 * weight x t) by intro t; ring]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

end OMA.Aux_mo_150024

theorem OMA.solution : type_of% @OMA.S_mo_150024.main := by
  open OMA.S_mo_150024 OMA.Aux_mo_150024 in
  intro x h n hx hh hn
  dsimp only
  let R := h * (n : ℝ)
  let D := meshMoment 0 x h n
  let N := meshMoment 2 x h n
  let A := ∫ t in Ioi (0 : ℝ), t ^ 2 * weight x t
  let B := ∫ t in Ioi (0 : ℝ), weight x t
  let At := ∫ t in Ioi R, t ^ 2 * weight x t
  let Bt := ∫ t in Ioi R, weight x t
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hD : 0 < D := by
    simp only [D, meshMoment, pow_zero, one_mul]
    refine mul_pos hh (Finset.sum_pos (fun _ _ => weight_pos _ _) ?_)
    exact ⟨0, Finset.mem_range.mpr hn⟩
  refine ⟨hD, ?_⟩
  change |N / D - besselRatio x| ≤
    (2 * h * R ^ 2 + tailBound 2 x R + R ^ 2 * tailBound 0 x R) / D
  let c := N / D
  have hN : 0 ≤ N := by
    unfold N meshMoment
    exact mul_nonneg hh.le (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (weight_pos _ _).le)
  have hND : N ≤ R ^ 2 * D := by
    simp only [N, D, meshMoment, pow_zero, one_mul]
    rw [mul_left_comm (R ^ 2) h]
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjn : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hjn hh.le) 2)
      (weight_pos _ _).le
  have hc : 0 ≤ c := div_nonneg hN hD.le
  have hcR : c ≤ R ^ 2 := (div_le_iff₀ hD).mpr hND
  have hcmesh : N = c * D := (div_mul_cancel₀ _ hD.ne').symm
  have hAint := integrable_moment 2 hx
  have hBint : IntegrableOn (weight x) (Ioi (0 : ℝ)) := by
    simpa only [pow_zero, one_mul] using integrable_moment 0 hx
  have hsub : Ioi R ⊆ Ioi (0 : ℝ) := fun _ ht => hR.trans_lt ht
  have hAsplit : (∫ t in (0 : ℝ)..R, t ^ 2 * weight x t) + At = A :=
    intervalIntegral.integral_interval_add_Ioi hAint (hAint.mono_set hsub)
  have hBsplit : (∫ t in (0 : ℝ)..R, weight x t) + Bt = B :=
    intervalIntegral.integral_interval_add_Ioi hBint (hBint.mono_set hsub)
  have hAt : 0 ≤ At := setIntegral_nonneg measurableSet_Ioi (fun _ _ =>
    mul_nonneg (sq_nonneg _) (weight_pos _ _).le)
  have hBt : 0 ≤ Bt := setIntegral_nonneg measurableSet_Ioi (fun _ _ => (weight_pos _ _).le)
  have hDB : D ≤ B := by
    have hm := mesh_denom_le hx.le hh.le n
    change D ≤ ∫ t in (0 : ℝ)..R, weight x t at hm
    linarith
  have hB := hD.trans_le hDB
  have htail2 : At ≤ tailBound 2 x R := integral_tail_le 2 hx hR
  have htail0 : Bt ≤ tailBound 0 x R := by
    simpa only [pow_zero, one_mul] using integral_tail_le 0 hx hR
  have hm := centered_mesh hx.le hh.le n hc hcR hcmesh
  have hsplit : A - c * B =
      (∫ t in (0 : ℝ)..R, (t ^ 2 - c) * weight x t) + (At - c * Bt) := by
    simp_rw [sub_mul]
    have hAi : IntervalIntegrable (fun t : ℝ => t ^ 2 * weight x t) volume 0 R :=
      ((continuous_id.pow 2).mul (continuous_weight x)).intervalIntegrable _ _
    have hBi : IntervalIntegrable (fun t : ℝ => c * weight x t) volume 0 R :=
      (continuous_const.mul (continuous_weight x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hAi hBi,
      intervalIntegral.integral_const_mul, ← hAsplit, ← hBsplit]
    ring
  have htail : |At - c * Bt| ≤ tailBound 2 x R + R ^ 2 * tailBound 0 x R := by
    calc
      _ ≤ |At| + |-(c * Bt)| := by
        simpa only [sub_eq_add_neg] using abs_add_le At (-(c * Bt))
      _ = At + c * Bt := by
        rw [abs_of_nonneg hAt, abs_neg, abs_of_nonneg (mul_nonneg hc hBt)]
      _ ≤ _ := add_le_add htail2 (mul_le_mul hcR htail0 hBt (sq_nonneg R))
  let E := 2 * h * R ^ 2 + tailBound 2 x R + R ^ 2 * tailBound 0 x R
  have hE : |A - c * B| ≤ E := by
    rw [hsplit]
    apply (abs_add_le ..).trans
    change _ ≤ E
    have hs := add_le_add hm htail
    dsimp [E]
    linarith only [hs]
  calc
    |N / D - besselRatio x| = |A - c * B| / B := by
      rw [ratio_eq]
      change |c - A / B| = |A - c * B| / B
      rw [abs_sub_comm c, show A / B - c = (A - c * B) / B by field_simp, abs_div,
        abs_of_pos hB]
    _ ≤ E / B := div_le_div_of_nonneg_right hE hB.le
    _ ≤ E / D := div_le_div_of_nonneg_left ((abs_nonneg _).trans hE) hD hDB
