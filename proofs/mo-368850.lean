import OMAStatements.S_mo_368850
import Mathlib

/-!
At `y = 0` the integrand equals `t e^{-t} / (1 - e^{-t})^2 - 1 / (1 - e^{-t})`, which is the
negative of the derivative of `t / (1 - e^{-t})`. Comparing the two derivatives at a point
`t ∈ (0, ε)` forces `t e^{-t} = 1 - e^{-t}`, contradicting `t + 1 < e^t`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368850.main) := by
  rintro ⟨ψ, ε, hε, -, hd, hv⟩
  obtain ⟨t, ht0, htε⟩ : ∃ t, 0 < t ∧ t < ε := ⟨ε / 2, by linarith, by linarith⟩
  have htm : t ∈ Set.Ioo 0 ε := ⟨ht0, htε⟩
  have hu0 : 0 < Real.exp (-t) := Real.exp_pos _
  have hu1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hne : 1 - Real.exp (-t) ≠ 0 := (sub_pos.mpr hu1).ne'
  have hkey : t * Real.exp (-t) < 1 - Real.exp (-t) := by
    have h1 := Real.add_one_lt_exp ht0.ne'
    have h2 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 := mul_lt_mul_of_pos_right h1 hu0
    nlinarith
  have hg : HasDerivAt (fun s => s / (1 - Real.exp (-s)))
      ((1 * (1 - Real.exp (-t)) - t * -(Real.exp (-t) * -1)) / (1 - Real.exp (-t)) ^ 2) t :=
    HasDerivAt.div (hasDerivAt_id' t) ((hasDerivAt_neg' (x := t)).exp.const_sub 1) hne
  have hψ : HasDerivAt ψ
      ((1 * (1 - Real.exp (-t)) - t * -(Real.exp (-t) * -1)) / (1 - Real.exp (-t)) ^ 2) t :=
    hg.congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds ht0 htε) (fun s hs => hv s hs))
  have E := (hd t htm).unique hψ
  have hl : Real.log (0 + (1 - 0) * Real.exp (-t)) = -t := by
    rw [zero_add, sub_zero, one_mul, Real.log_exp]
  rw [OMA.S_mo_368850.integrand₁, hl] at E
  field_simp at E
  nlinarith
