import OMAStatements.S_mo_368850

/-!
# Disproof of MathOverflow 368850 (local derivative sign mismatch)

At any `t ∈ Set.Ioo 0 ε`, `ψ₁` agrees on an open neighborhood of `t` with
`s ↦ s / (1 - Real.exp (-s))`, whose derivative at `t` is
`((1 - Real.exp (-t)) - t * Real.exp (-t)) / (1 - Real.exp (-t)) ^ 2`, whereas
`integrand₁ 0 t = (t * Real.exp (-t) - (1 - Real.exp (-t))) / (1 - Real.exp (-t)) ^ 2`.
Equating the two forces `1 + t = Real.exp t` for `t > 0`, contradicting
`Real.add_one_lt_exp`.
-/

namespace OMA.P_mo_368850

end OMA.P_mo_368850

open OMA.S_mo_368850

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368850.main) := by
  rintro ⟨ψ₁, ε, hε, _, hderiv, heq⟩
  let t : ℝ := min (ε / 2) 1
  have ht_pos : 0 < t := lt_min (by linarith) zero_lt_one
  have ht_lt : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht_mem : t ∈ Set.Ioo 0 ε := ⟨ht_pos, ht_lt⟩
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_ne : 1 - Real.exp (-t) ≠ 0 := sub_ne_zero.mpr hexp_lt.ne'
  have hderiv_ψ : HasDerivAt ψ₁ (integrand₁ 0 t) t := hderiv t ht_mem
  have hderiv_rhs :
      HasDerivAt (fun s : ℝ => s / (1 - Real.exp (-s)))
        ((1 * (1 - Real.exp (-t)) - t * Real.exp (-t)) / (1 - Real.exp (-t)) ^ 2) t := by
    have hnum : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hden : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      simpa using hexp.const_sub (1 : ℝ)
    exact hnum.div hden hden_ne
  have hev : ψ₁ =ᶠ[nhds t] (fun s : ℝ => s / (1 - Real.exp (-s))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
    exact heq s hs
  have hderiv_eq := hderiv_ψ.unique (hderiv_rhs.congr_of_eventuallyEq hev)
  have hint_eq : integrand₁ 0 t =
      (t * Real.exp (-t) - (1 - Real.exp (-t))) / (1 - Real.exp (-t)) ^ 2 := by
    have hlog : Real.log (Real.exp (-t)) = -t := Real.log_exp (-t)
    simp only [integrand₁, zero_add, sub_zero, one_mul, hlog]
    field_simp [hden_ne]
    ring
  rw [hint_eq] at hderiv_eq
  have hcross :
      t * Real.exp (-t) - (1 - Real.exp (-t)) =
        1 * (1 - Real.exp (-t)) - t * Real.exp (-t) := by
    have hsq_ne : (1 - Real.exp (-t)) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
    exact (div_eq_div_iff hsq_ne hsq_ne).mp hderiv_eq |> fun h => by
      have : (t * Real.exp (-t) - (1 - Real.exp (-t))) * (1 - Real.exp (-t)) ^ 2 =
          (1 * (1 - Real.exp (-t)) - t * Real.exp (-t)) * (1 - Real.exp (-t)) ^ 2 := h
      exact mul_right_cancel₀ hsq_ne this
  have hexp_eq : Real.exp t = t + 1 := by
    have hinv : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination -(Real.exp t / 2) * hcross + (t + 1) * hinv
  exact (Real.add_one_lt_exp ht_pos.ne').ne hexp_eq.symm
