import OMAStatements.S_mo_369233
import Mathlib

/-!
Since `ψ' > 0` and `φ'^2 + ψ'^2 = 1`, we have `ψ' = √(1 - φ'^2)`, so the ODE turns the integrand into
`weight p q (φ' t) * φ'' t`, and the substitution `u = φ' t` gives part (1). As `|φ'| ≤ 1` and
`|weight p q u| ≤ 1` for `|u| ≤ 1`, the integral is bounded by `|φ' b - φ' a| ≤ 2`. Part (3) follows by
integrating the lower bound `c` over `[a, b]`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369233.main := by
  intro p q _ _ a b hab φ ψ hc hd ho
  have huI : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have hwc : Continuous (OMA.S_mo_369233.weight p q) := by
    show Continuous (fun u : ℝ => u ^ (q - 1) * (Real.sqrt (1 - u ^ 2)) ^ (p - 2))
    fun_prop
  have P2 : ∀ t ∈ Set.Icc a b, (φ t) ^ (p - 1) * (ψ t) ^ (q - 1)
      = (OMA.S_mo_369233.weight p q ∘ deriv φ) t * deriv (deriv φ) t := by
    intro t ht
    obtain ⟨_, hψ, hode, hsum⟩ := ho t ht
    have hs : Real.sqrt (1 - deriv φ t ^ 2) = deriv ψ t := by
      rw [show 1 - deriv φ t ^ 2 = deriv ψ t ^ 2 by linarith, Real.sqrt_sq hψ.le]
    rw [← hode, Function.comp_apply, OMA.S_mo_369233.weight, hs]
    ring
  have P3 : ∀ t ∈ Set.Icc a b, -1 ≤ deriv φ t ∧ deriv φ t ≤ 1 := by
    intro t ht
    have hsum := (ho t ht).2.2.2
    constructor <;> nlinarith [sq_nonneg (deriv ψ t)]
  have h1 : (∫ t in a..b, (φ t) ^ (p - 1) * (ψ t) ^ (q - 1))
      = ∫ u in deriv φ a..deriv φ b, OMA.S_mo_369233.weight p q u := by
    refine (intervalIntegral.integral_congr ?_).trans
      (intervalIntegral.integral_comp_mul_deriv (f := deriv φ) (f' := deriv (deriv φ))
        (fun x hx => (hd x (huI ▸ hx)).2.2) (huI ▸ hc) hwc)
    intro t ht
    rw [huI] at ht
    exact P2 t ht
  have ha := P3 a (Set.left_mem_Icc.mpr hab.le)
  have hb := P3 b (Set.right_mem_Icc.mpr hab.le)
  have h2 : |∫ t in a..b, (φ t) ^ (p - 1) * (ψ t) ^ (q - 1)| ≤ 2 := by
    rw [h1]
    have hbd : ∀ x ∈ Set.uIoc (deriv φ a) (deriv φ b), ‖OMA.S_mo_369233.weight p q x‖ ≤ 1 := by
      intro x hx
      have hx' := Set.uIoc_subset_uIcc hx
      rw [Set.mem_uIcc] at hx'
      have hx1 : -1 ≤ x ∧ x ≤ 1 := by
        rcases hx' with h | h <;> constructor <;> linarith [h.1, h.2, ha.1, ha.2, hb.1, hb.2]
      have hs0 := Real.sqrt_nonneg (1 - x ^ 2)
      have hs1 : Real.sqrt (1 - x ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x])
      rw [Real.norm_eq_abs, OMA.S_mo_369233.weight, abs_mul, abs_pow, abs_pow, abs_of_nonneg hs0]
      exact mul_le_one₀ (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx1)) (pow_nonneg hs0 _)
        (pow_le_one₀ hs0 hs1)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, one_mul] at h
    have h' : |deriv φ b - deriv φ a| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  refine ⟨h1, h2, ?_⟩
  intro c hc0 hcF
  have hFc : ContinuousOn (fun t => (φ t) ^ (p - 1) * (ψ t) ^ (q - 1)) (Set.Icc a b) :=
    (ContinuousOn.pow (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt) _).mul
      (ContinuousOn.pow (fun t ht => (hd t ht).2.1.continuousAt.continuousWithinAt) _)
  have hint := hFc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  have hmono := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint hcF
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have habs := le_abs_self (∫ t in a..b, (φ t) ^ (p - 1) * (ψ t) ^ (q - 1))
  rw [le_div_iff₀ hc0]
  linarith
