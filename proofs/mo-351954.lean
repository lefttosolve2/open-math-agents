import OMAStatements.S_mo_351954
import Mathlib

/-!
The flat metric has all derivatives zero, so its density vanishes. For the metric
`dx^2 + (2 + sin (2 pi x)) dy^2` the density is `-(pi^2 cos^2 (2 pi x) / S) * sqrt S` with
`S = 2 + sin (2 pi x)`, which is at most `-(pi^2/2) cos^2 (2 pi x)`, whose integral is `-pi^2/4`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_351954.main := by
  have hc : OMA.S_mo_351954.TorusCoeff (fun _ => (1:ℝ)) :=
    ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
  have hz : OMA.S_mo_351954.TorusCoeff (fun _ => (0:ℝ)) :=
    ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
  have hG : OMA.S_mo_351954.TorusCoeff
      (fun p : ℝ × ℝ => 2 + Real.sin (2 * Real.pi * p.1)) := by
    refine ⟨contDiff_const.add (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)),
      fun x y => ?_, fun _ _ => rfl⟩
    show 2 + Real.sin (2 * Real.pi * (x + 1)) = 2 + Real.sin (2 * Real.pi * x)
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hSpos : ∀ x : ℝ, 0 < 2 + Real.sin (2 * Real.pi * x) := fun x => by
    linarith [Real.neg_one_le_sin (2 * Real.pi * x)]
  obtain ⟨g, gE, gF, gG⟩ : ∃ m : OMA.S_mo_351954.Metric, m.E = (fun _ => 1) ∧
      m.F = (fun _ => 0) ∧ m.G = (fun _ => 1) :=
    ⟨⟨fun _ => 1, fun _ => 0, fun _ => 1, hc, hz, hc, fun _ => one_pos,
      fun _ => by norm_num⟩, rfl, rfl, rfl⟩
  obtain ⟨hM, hE, hF, hGe⟩ : ∃ m : OMA.S_mo_351954.Metric, m.E = (fun _ => 1) ∧
      m.F = (fun _ => 0) ∧ m.G = (fun p => 2 + Real.sin (2 * Real.pi * p.1)) :=
    ⟨⟨fun _ => 1, fun _ => 0, fun p => 2 + Real.sin (2 * Real.pi * p.1), hc, hz, hG,
      fun _ => one_pos, fun p => by
        show (0:ℝ) < 1 * (2 + Real.sin (2 * Real.pi * p.1)) - 0 ^ 2
        linarith [hSpos p.1]⟩, rfl, rfl, rfl⟩
  have hder : ∀ x : ℝ, deriv (fun s => 2 + Real.sin (2 * Real.pi * s)) x =
      2 * Real.pi * Real.cos (2 * Real.pi * x) := by
    intro x
    have h1 := (((hasDerivAt_id' x).const_mul (2 * Real.pi)).sin).const_add 2
    rw [h1.deriv]
    ring
  refine ⟨g, hM, ?_, ?_⟩
  · have hd0 : ∀ p, g.density p = 0 := by
      intro p
      simp only [OMA.S_mo_351954.Metric.density, OMA.S_mo_351954.Metric.pair,
        OMA.S_mo_351954.Metric.XX, OMA.S_mo_351954.Metric.YY, OMA.S_mo_351954.Metric.XY,
        OMA.S_mo_351954.Metric.sharp, OMA.S_mo_351954.dx, OMA.S_mo_351954.dy, gE, gF, gG,
        deriv_const]
      ring
    simp only [OMA.S_mo_351954.Metric.number, hd0, intervalIntegral.integral_zero]
  · obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ, ∀ x, d x =
        -(Real.pi ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 / (2 + Real.sin (2 * Real.pi * x))) *
          Real.sqrt (2 + Real.sin (2 * Real.pi * x)) := ⟨_, fun _ => rfl⟩
    have key : ∀ x y : ℝ, hM.density (x, y) = d x := by
      intro x y
      have hS := (hSpos x).ne'
      simp only [OMA.S_mo_351954.Metric.density, OMA.S_mo_351954.Metric.pair,
        OMA.S_mo_351954.Metric.XX, OMA.S_mo_351954.Metric.YY, OMA.S_mo_351954.Metric.XY,
        OMA.S_mo_351954.Metric.sharp, OMA.S_mo_351954.dx, OMA.S_mo_351954.dy, hE, hF, hGe,
        deriv_const, hder, hd]
      rw [show (1:ℝ) * (2 + Real.sin (2 * Real.pi * x)) - 0 ^ 2 =
        2 + Real.sin (2 * Real.pi * x) by ring]
      linear_combination (-(Real.pi ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 *
        Real.sqrt (2 + Real.sin (2 * Real.pi * x)) * (2 + Real.sin (2 * Real.pi * x))⁻¹)) *
        (mul_inv_cancel₀ hS)
    have hcont : Continuous d := by
      rw [show d = fun x => -(Real.pi ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 /
          (2 + Real.sin (2 * Real.pi * x))) * Real.sqrt (2 + Real.sin (2 * Real.pi * x))
          from funext hd]
      exact ((Continuous.div (by fun_prop) (by fun_prop) (fun x => (hSpos x).ne')).neg).mul
        (by fun_prop)
    have hbound : ∀ x, d x ≤ -(Real.pi ^ 2 / 2) * Real.cos (2 * Real.pi * x) ^ 2 := by
      intro x
      have hS := hSpos x
      have hS4 : 2 + Real.sin (2 * Real.pi * x) ≤ 4 := by
        linarith [Real.sin_le_one (2 * Real.pi * x)]
      obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (2 + Real.sin (2 * Real.pi * x)) := ⟨_, rfl⟩
      have hrr : r * r = 2 + Real.sin (2 * Real.pi * x) := by
        rw [hr]
        exact Real.mul_self_sqrt hS.le
      have hr0 : 0 < r := by
        rw [hr]
        exact Real.sqrt_pos.mpr hS
      have hr2 : r ≤ 2 := by nlinarith
      have hK : 0 ≤ Real.pi ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 := by positivity
      rw [hd, ← hr, ← hrr, neg_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hr0.ne']
      have := div_le_div_of_nonneg_left hK hr0 hr2
      linarith
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have h1 : ∫ x in (0:ℝ)..1, Real.cos (2 * Real.pi * x) ^ 2 =
        (2 * Real.pi)⁻¹ • ∫ x in (2 * Real.pi * 0)..(2 * Real.pi * 1), Real.cos x ^ 2 :=
      intervalIntegral.integral_comp_mul_left (fun u => Real.cos u ^ 2) hpi
    have hcos : ∫ x in (0:ℝ)..1, Real.cos (2 * Real.pi * x) ^ 2 = 1 / 2 := by
      simp only [h1, integral_cos_sq, mul_zero, mul_one, Real.sin_two_pi, Real.sin_zero,
        sub_zero, zero_add, smul_eq_mul]
      rw [← mul_div_assoc, inv_mul_cancel₀ hpi]
    simp only [OMA.S_mo_351954.Metric.number, key, intervalIntegral.integral_const, sub_zero,
      one_smul]
    calc ∫ x in (0:ℝ)..1, d x
        ≤ ∫ x in (0:ℝ)..1, -(Real.pi ^ 2 / 2) * Real.cos (2 * Real.pi * x) ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x : ℝ =>
              -(Real.pi ^ 2 / 2) * Real.cos (2 * Real.pi * x) ^ 2).intervalIntegrable _ _)
            (fun x _ => hbound x)
      _ = -(Real.pi ^ 2 / 2) * (1 / 2) := by rw [intervalIntegral.integral_const_mul, hcos]
      _ < 0 := by
        have := pow_pos Real.pi_pos 2
        linarith
