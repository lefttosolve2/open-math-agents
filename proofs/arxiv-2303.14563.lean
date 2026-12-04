import OMAStatements.S_arxiv_2303_14563
import Mathlib

/-!
On the unit sphere the harmonic weight is the constant (N - 2) / α, so the inner integral is
(1 - t/T)^l * ((N - 2)/α) * I. The time integral of (1 - t/T)^l over [0, T] is T / (l + 1),
by the change of variable s = 1 - t/T and the power rule.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14563.main := by
  intro N _ α T R l k hα hT _ hl Ψ σ f _
  have hα0 : α ≠ 0 := hα.ne'
  have hT0 : T ≠ 0 := hT.ne'
  have hl1 : l + 1 ≠ 0 := (by linarith : (0 : ℝ) < l + 1).ne'
  have hw : ∀ x : OMA.S_arxiv_2303_14563.Boundary N,
      OMA.S_arxiv_2303_14563.harmonicWeight α x = ((N : ℝ) - 2) / α := by
    intro x
    have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    rw [OMA.S_arxiv_2303_14563.harmonicWeight, hx, Real.one_rpow, eq_div_iff hα0, sub_mul,
      div_mul_cancel₀ _ hα0]
    ring
  have hinner : ∀ t : ℝ, (∫ x, f x * ((1 - t / T) ^ l *
      (OMA.S_arxiv_2303_14563.harmonicWeight α x * OMA.S_arxiv_2303_14563.cutoff R k Ψ x)) ∂σ)
      = ((1 - t / T) ^ l * (((N : ℝ) - 2) / α)) *
        ∫ x, f x * OMA.S_arxiv_2303_14563.cutoff R k Ψ x ∂σ := by
    intro t
    have hfun : (fun x => f x * ((1 - t / T) ^ l *
        (OMA.S_arxiv_2303_14563.harmonicWeight α x * OMA.S_arxiv_2303_14563.cutoff R k Ψ x)))
        = fun x => ((1 - t / T) ^ l * (((N : ℝ) - 2) / α)) *
          (f x * OMA.S_arxiv_2303_14563.cutoff R k Ψ x) := by
      funext x
      rw [hw x]
      ring
    rw [hfun, MeasureTheory.integral_const_mul]
  have hJ : ∫ t in (0 : ℝ)..T, (1 - t / T) ^ l = T / (l + 1) := by
    refine (intervalIntegral.integral_comp_sub_div (fun s : ℝ => s ^ l) hT0 1).trans ?_
    rw [div_self hT0, zero_div, sub_self, sub_zero, integral_rpow (Or.inl hl), Real.one_rpow,
      Real.zero_rpow hl1, smul_eq_mul]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hJ,
    div_mul_eq_div_div]
  ring
