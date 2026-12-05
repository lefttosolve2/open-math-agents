import OMAStatements.S_mo_236813

open OMA.S_mo_236813

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (n : ℝ) * ε ≠ 0 := by positivity
  have h1 : ∀ E : ℝ, E ≠ 0 →
      HasDerivAt (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) (((n : ℝ) - 1) * E⁻¹ - 1) E :=
    fun E hE => ((Real.hasDerivAt_log hE).const_mul _).sub (hasDerivAt_id E)
  have he : deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) =ᶠ[nhds ((n : ℝ) * ε)]
      fun E => ((n : ℝ) - 1) * E⁻¹ - 1 :=
    (eventually_ne_nhds hx).mono fun E hE => (h1 E hE).deriv
  have h2 : HasDerivAt (fun E : ℝ => ((n : ℝ) - 1) * E⁻¹ - 1)
      (((n : ℝ) - 1) * (-(((n : ℝ) * ε) ^ 2)⁻¹)) ((n : ℝ) * ε) :=
    ((hasDerivAt_inv hx).const_mul _).sub_const 1
  have h3 : deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε)
      = -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) := by
    rw [he.deriv_eq, h2.deriv]
    field_simp
  refine ⟨h3, ?_⟩
  rw [h3, abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (n : ℝ) * ε ^ 2 := by positivity
  nlinarith
