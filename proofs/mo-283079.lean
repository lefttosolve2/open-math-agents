import OMAStatements.S_mo_283079

open OMA.S_mo_283079
open Real MeasureTheory Set Filter Topology

namespace Mo283079

theorem b1_ge (N : ℕ) (hN : 2 ≤ N) : 22 / 3 ≤ b1 N := by
  unfold b1
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

theorem density_eq (N : ℕ) (μ g ρ : ℝ) (hμ : 0 < μ) (hρ : 0 < ρ) :
    density N μ g ρ = (μ ^ b1 N * Real.exp (-(8 * π ^ 2) / g ^ 2)) * ρ ^ (b1 N - 5) := by
  unfold density
  rw [Real.mul_rpow hμ.le hρ.le, Real.rpow_sub hρ, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  ring

theorem K_pos (N : ℕ) (μ g : ℝ) (hμ : 0 < μ) :
    0 < μ ^ b1 N * Real.exp (-(8 * π ^ 2) / g ^ 2) :=
  mul_pos (Real.rpow_pos_of_pos hμ _) (Real.exp_pos _)

theorem integrable_near_zero (N : ℕ) (hN : 2 ≤ N) (μ g : ℝ) (hμ : 0 < μ) :
    IntegrableOn (density N μ g) (Ioc 0 1) := by
  have hr : -1 < b1 N - 5 := by have := b1_ge N hN; linarith
  have h1 : IntegrableOn (fun ρ : ℝ => ρ ^ (b1 N - 5)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr).1
  have h2 : IntegrableOn
      (fun ρ : ℝ => (μ ^ b1 N * Real.exp (-(8 * π ^ 2) / g ^ 2)) * ρ ^ (b1 N - 5)) (Ioc 0 1) :=
    Integrable.const_mul h1 _
  refine h2.congr_fun ?_ measurableSet_Ioc
  intro ρ hρ
  exact (density_eq N μ g ρ hμ hρ.1).symm

theorem not_integrable_infinity (N : ℕ) (hN : 2 ≤ N) (μ g : ℝ) (hμ : 0 < μ) :
    ¬ IntegrableOn (density N μ g) (Ioi 1) := by
  intro h
  have hK := K_pos N μ g hμ
  have h1 : IntegrableOn (fun ρ : ℝ =>
      (μ ^ b1 N * Real.exp (-(8 * π ^ 2) / g ^ 2))⁻¹ * density N μ g ρ) (Ioi 1) :=
    Integrable.const_mul h _
  have h2 : IntegrableOn (fun ρ : ℝ => ρ ^ (b1 N - 5)) (Ioi 1) := by
    refine h1.congr_fun ?_ measurableSet_Ioi
    intro ρ hρ
    simp only
    rw [density_eq N μ g ρ hμ (lt_trans one_pos hρ), ← mul_assoc, inv_mul_cancel₀ hK.ne',
      one_mul]
  have h3 := (integrableOn_Ioi_rpow_iff one_pos).1 h2
  have := b1_ge N hN
  linarith

theorem integral_cutoff (N : ℕ) (hN : 2 ≤ N) (μ g : ℝ) (hμ : 0 < μ) :
    ∫ ρ in Ioc 0 (1 / Lam N μ g), density N μ g ρ = Lam N μ g ^ 4 / (b1 N - 4) := by
  have hb := b1_ge N hN
  have hb0 : b1 N ≠ 0 := by linarith
  have hb4 : b1 N - 4 ≠ 0 := by linarith
  have hΛ : 0 < Lam N μ g := mul_pos hμ (Real.exp_pos _)
  have hKΛ : μ ^ b1 N * Real.exp (-(8 * π ^ 2) / g ^ 2) = Lam N μ g ^ b1 N := by
    rw [Lam, Real.mul_rpow hμ.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    rw [div_mul_eq_mul_div, mul_comm _ (b1 N), mul_div_mul_left _ _ hb0]
  have hc : (0 : ℝ) ≤ 1 / Lam N μ g := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioc
    (g := fun ρ => (μ ^ b1 N * Real.exp (-(8 * π ^ 2) / g ^ 2)) * ρ ^ (b1 N - 5))
    (fun ρ hρ => density_eq N μ g ρ hμ hρ.1)]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hc,
    integral_rpow (Or.inl (by linarith))]
  rw [show b1 N - 5 + 1 = b1 N - 4 by ring, Real.zero_rpow hb4, sub_zero, hKΛ, one_div,
    Real.inv_rpow hΛ.le]
  have key : Lam N μ g ^ b1 N * (Lam N μ g ^ (b1 N - 4))⁻¹ = Lam N μ g ^ (4 : ℕ) := by
    rw [← Real.rpow_neg hΛ.le, ← Real.rpow_add hΛ,
      show b1 N + -(b1 N - 4) = ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [mul_div_assoc', key]

/-! ### Witten's vacuum energy -/

theorem E_bdd (θ : ℝ) : BddBelow (range fun e : ℤ => (θ - 2 * π * e) ^ 2) :=
  ⟨0, by rintro _ ⟨e, rfl⟩; positivity⟩

theorem E_le (θ : ℝ) (e : ℤ) : E θ ≤ (θ - 2 * π * e) ^ 2 := ciInf_le (E_bdd θ) e

theorem two_pi_pos : 0 < 2 * π := by positivity

theorem expand (θ : ℝ) (z : ℤ) : θ - 2 * π * z = 2 * π * (θ / (2 * π) - z) := by
  field_simp

theorem sq_round_le (θ : ℝ) (e : ℤ) :
    (θ - 2 * π * round (θ / (2 * π))) ^ 2 ≤ (θ - 2 * π * e) ^ 2 := by
  have key := round_le (θ / (2 * π)) e
  rw [expand θ e, expand θ (round (θ / (2 * π)))]
  apply sq_le_sq.2
  rw [abs_mul (2 * π) (θ / (2 * π) - round (θ / (2 * π))), abs_mul (2 * π) (θ / (2 * π) - e)]
  exact mul_le_mul_of_nonneg_left key (abs_nonneg _)

theorem E_round (θ : ℝ) : E θ = (θ - 2 * π * round (θ / (2 * π))) ^ 2 :=
  le_antisymm (E_le θ _) (le_ciInf fun e => sq_round_le θ e)

theorem round_bound (θ : ℝ) : |θ - 2 * π * round (θ / (2 * π))| ≤ π := by
  rw [expand, abs_mul, abs_of_pos two_pi_pos]
  have := abs_sub_round (θ / (2 * π))
  have hp := pi_pos
  nlinarith

theorem E_periodic (θ : ℝ) : E (θ + 2 * π) = E θ := by
  rw [E_round, E_round]
  have h : (θ + 2 * π) / (2 * π) = θ / (2 * π) + 1 := by
    field_simp
  rw [h, round_add_one]
  push_cast
  ring

theorem E_sq (θ : ℝ) (hθ : |θ| ≤ π) : E θ = θ ^ 2 := by
  apply le_antisymm
  · simpa using E_le θ 0
  · refine le_ciInf fun e => ?_
    by_cases he : e = 0
    · subst he
      simp
    · have h1 : (1 : ℝ) ≤ |(e : ℝ)| := by exact_mod_cast Int.one_le_abs he
      have h2 : |2 * π * (e : ℝ)| = 2 * π * |(e : ℝ)| := by
        rw [abs_mul, abs_of_pos two_pi_pos]
      have h3 : |2 * π * (e : ℝ)| - |θ| ≤ |θ - 2 * π * e| := by
        rw [abs_sub_comm θ]
        exact abs_sub_abs_le_abs_sub _ _
      have hp := pi_pos
      have h4 : |θ| ≤ |θ - 2 * π * e| := by nlinarith
      exact sq_le_sq.2 h4

theorem E_lip (a b : ℝ) : E a - E b ≤ |a - b| * (|a - b| + 2 * π) := by
  have h1 := E_le a (round (b / (2 * π)))
  rw [E_round b]
  have hw := round_bound b
  set w := b - 2 * π * round (b / (2 * π)) with hw_def
  have e1 : a - 2 * π * round (b / (2 * π)) = (a - b) + w := by rw [hw_def]; ring
  rw [e1] at h1
  have h2 : ((a - b) + w) ^ 2 - w ^ 2 = (a - b) * ((a - b) + 2 * w) := by ring
  have h3 : (a - b) * ((a - b) + 2 * w) ≤ |a - b| * (|a - b| + 2 * π) := by
    calc (a - b) * ((a - b) + 2 * w) ≤ |(a - b) * ((a - b) + 2 * w)| := le_abs_self _
      _ = |a - b| * |(a - b) + 2 * w| := abs_mul _ _
      _ ≤ |a - b| * (|a - b| + 2 * π) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have := abs_add_le (a - b) (2 * w)
        have h2w : |2 * w| = 2 * |w| := by
          rw [abs_mul]
          norm_num
        linarith
  linarith

theorem E_continuous : Continuous E := by
  rw [Metric.continuous_iff]
  intro b ε hε
  have hp := pi_pos
  have hden : 0 < 1 + 2 * π := by positivity
  refine ⟨min 1 (ε / (1 + 2 * π)), by positivity, fun a hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  have hδ1 : |a - b| < 1 := lt_of_lt_of_le hab (min_le_left _ _)
  have hδ2 : |a - b| < ε / (1 + 2 * π) := lt_of_lt_of_le hab (min_le_right _ _)
  have hbound : |a - b| * (|a - b| + 2 * π) < ε := by
    have t0 := abs_nonneg (a - b)
    have s1 : |a - b| * (|a - b| + 2 * π) ≤ |a - b| * (1 + 2 * π) :=
      mul_le_mul_of_nonneg_left (by linarith) t0
    have s2 : |a - b| * (1 + 2 * π) < ε / (1 + 2 * π) * (1 + 2 * π) :=
      mul_lt_mul_of_pos_right hδ2 hden
    rw [div_mul_cancel₀ _ hden.ne'] at s2
    linarith
  have l1 := E_lip a b
  have l2 := E_lip b a
  rw [abs_sub_comm b a] at l2
  rw [abs_sub_lt_iff]
  constructor <;> linarith

theorem E_diff_zero : DifferentiableAt ℝ E 0 := by
  have hp := pi_pos
  have heq : E =ᶠ[𝓝 0] fun θ => θ ^ 2 := by
    filter_upwards [Ioo_mem_nhds (show -π < 0 by linarith) hp] with θ hθ
    exact E_sq θ (abs_le.2 ⟨hθ.1.le, hθ.2.le⟩)
  exact (differentiableAt_pow 2).congr_of_eventuallyEq heq

theorem E_not_diff_pi : ¬ DifferentiableAt ℝ E π := by
  intro h
  have hp := pi_pos
  have hd := h.hasDerivAt
  have hEπ : E π = π ^ 2 := E_sq π (by rw [abs_of_pos hp])
  have hL : E =ᶠ[𝓝[≤] π] fun θ => θ ^ 2 := by
    filter_upwards [Ioc_mem_nhdsLE hp] with θ hθ
    exact E_sq θ (abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩)
  have h1 : HasDerivWithinAt (fun θ : ℝ => θ ^ 2) (deriv E π) (Iic π) π :=
    hd.hasDerivWithinAt.congr_of_eventuallyEq hL.symm hEπ.symm
  have h2 : HasDerivWithinAt (fun θ : ℝ => θ ^ 2) (2 * π) (Iic π) π := by
    have := (hasDerivAt_pow 2 π).hasDerivWithinAt (s := Iic π)
    simpa using this
  have e1 : deriv E π = 2 * π := (uniqueDiffWithinAt_Iic π).eq_deriv _ h1 h2
  have hR : E =ᶠ[𝓝[≥] π] fun θ => (θ - 2 * π) * (θ - 2 * π) := by
    filter_upwards [Ico_mem_nhdsGE (show π < 3 * π by linarith)] with θ hθ
    have := E_periodic (θ - 2 * π)
    rw [sub_add_cancel] at this
    rw [this, ← sq]
    exact E_sq _ (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  have h3 : HasDerivWithinAt (fun θ : ℝ => (θ - 2 * π) * (θ - 2 * π)) (deriv E π) (Ici π) π :=
    hd.hasDerivWithinAt.congr_of_eventuallyEq hR.symm (by rw [hEπ]; ring)
  have hf := (hasDerivAt_id' π).sub_const (2 * π)
  have h4 : HasDerivWithinAt (fun θ : ℝ => (θ - 2 * π) * (θ - 2 * π)) (-(2 * π)) (Ici π) π :=
    ((hf.fun_mul hf).congr_deriv (by ring)).hasDerivWithinAt
  have e2 : deriv E π = -(2 * π) := (uniqueDiffWithinAt_Ici π).eq_deriv _ h3 h4
  linarith

theorem E_unique_branch (θ : ℝ) (hθ : |θ| < π) (e : ℤ) :
    (θ - 2 * π * e) ^ 2 = E θ ↔ e = 0 := by
  rw [E_sq θ hθ.le]
  constructor
  · intro h
    by_contra he
    have h1 : (1 : ℝ) ≤ |(e : ℝ)| := by exact_mod_cast Int.one_le_abs he
    have h2 : |2 * π * (e : ℝ)| = 2 * π * |(e : ℝ)| := by
      rw [abs_mul, abs_of_pos two_pi_pos]
    have h3 : |2 * π * (e : ℝ)| - |θ| ≤ |θ - 2 * π * e| := by
      rw [abs_sub_comm θ]
      exact abs_sub_abs_le_abs_sub _ _
    have hp := pi_pos
    have h4 : |θ| < |θ - 2 * π * e| := by nlinarith
    have h5 := sq_lt_sq.2 h4
    linarith
  · rintro rfl
    simp

theorem E_two_branches (e : ℤ) : (π - 2 * π * e) ^ 2 = E π ↔ e = 0 ∨ e = 1 := by
  have hp := pi_pos
  rw [E_sq π (by rw [abs_of_pos hp])]
  constructor
  · intro h
    have h1 : 4 * π ^ 2 * ((e : ℝ) * ((e : ℝ) - 1)) = 0 := by linear_combination h
    have h2 : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2) with h3 | h3
    · left
      exact_mod_cast h3
    · right
      have : (e : ℝ) = 1 := by linarith
      exact_mod_cast this
  · rintro (rfl | rfl)
    · simp
    · push_cast
      ring

end Mo283079

open Mo283079 in
theorem OMA.solution : type_of% @OMA.S_mo_283079.main := by
  refine ⟨fun N hN μ g hμ => ⟨integrable_near_zero N hN μ g hμ,
    not_integrable_infinity N hN μ g hμ, integral_cutoff N hN μ g hμ⟩,
    E_continuous, E_periodic, E_sq, E_diff_zero, E_not_diff_pi, E_unique_branch,
    E_two_branches⟩
