import OMAStatements.S_mo_271888
import Mathlib

/-!
Let `F u = ∫ s in 0..u, γ' s / γ s`. On `[0,1]` the function `γ u * exp (-F u)` has derivative
`γ' e^{-F} - γ e^{-F} γ'/γ = 0`, so it is constant, which gives `exp J = γ 1 / γ 0 = r`.
Hence `J = log r + 2πik` for some integer `k`, and the bound follows from
`‖log (1 + z)‖ ≤ 3/2 ‖z‖` for `‖z‖ ≤ 1/2`, applied to `z = r - 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_271888.main := by
  intro γ hγ hne J r
  have hJ : J = ∫ t in (0 : ℝ)..1, deriv γ t / γ t := rfl
  have hr : r = γ 1 / γ 0 := rfl
  have hγc : Continuous γ := hγ.continuous
  have hdc : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hS : IsOpen {t : ℝ | γ t ≠ 0} := isOpen_ne_fun hγc continuous_const
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ {t : ℝ | γ t ≠ 0} := fun t ht => hne t ht
  have hφc : ContinuousOn (fun t => deriv γ t / γ t) {t : ℝ | γ t ≠ 0} :=
    hdc.continuousOn.div hγc.continuousOn (fun t ht => ht)
  have hF : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, deriv γ s / γ s) (deriv γ t / γ t) t := by
    intro t ht
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hφc.mono ((Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht).trans hsub)).intervalIntegrable
    · exact hφc.stronglyMeasurableAtFilter hS t (hsub ht)
    · exact hφc.continuousAt (hS.mem_nhds (hsub ht))
  have hH : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u => γ u * Complex.exp (-∫ s in (0 : ℝ)..u, deriv γ s / γ s)) 0 t := by
    intro t ht
    have hγt : γ t ≠ 0 := hne t ht
    have h1 : HasDerivAt γ (deriv γ t) t := ((hγ.differentiable one_ne_zero) t).hasDerivAt
    have h2 : HasDerivAt (fun u => Complex.exp (-∫ s in (0 : ℝ)..u, deriv γ s / γ s))
        (Complex.exp (-∫ s in (0 : ℝ)..t, deriv γ s / γ s) * -(deriv γ t / γ t)) t :=
      (hF t ht).neg.cexp
    have aux : ∀ a e : ℂ, a * e + γ t * (e * -(a / γ t)) = 0 := fun a e => by
      linear_combination (-(a * e)) * mul_inv_cancel₀ hγt
    have h3 := HasDerivAt.fun_mul h1 h2
    rw [aux] at h3
    exact h3
  have hcont : ContinuousOn
      (fun u => γ u * Complex.exp (-∫ s in (0 : ℝ)..u, deriv γ s / γ s)) (Set.Icc 0 1) :=
    fun t ht => (hH t ht).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun t ht => (hH t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) 1
    ⟨zero_le_one, le_rfl⟩
  rw [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one, ← hJ,
    Complex.exp_neg] at hconst
  have h0 : γ 0 ≠ 0 := hne 0 ⟨le_rfl, zero_le_one⟩
  have hexp : Complex.exp J = r := by
    rw [hr, eq_div_iff h0]
    linear_combination (-Complex.exp J) * hconst + γ 1 * mul_inv_cancel₀ (Complex.exp_ne_zero J)
  have hr0 : r ≠ 0 := by
    rw [← hexp]
    exact Complex.exp_ne_zero J
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp.trans (Complex.exp_log hr0).symm)
  refine ⟨k, hk, fun hle => ?_⟩
  have hlog : J - (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = Complex.log (1 + (r - 1)) := by
    rw [show (1 : ℂ) + (r - 1) = r by ring]
    linear_combination hk
  rw [hlog]
  exact Complex.norm_log_one_add_half_le_self hle
