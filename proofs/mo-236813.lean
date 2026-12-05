import OMAStatements.S_mo_236813

-- Proof against a statement another account has sent (pull request 158844); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236813.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hE : 0 < (n : ℝ) * ε := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hd : ∀ E : ℝ, 0 < E → HasDerivAt (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) (((n : ℝ) - 1) * E⁻¹ - 1) E := by
    intro E hE0
    exact ((Real.hasDerivAt_log hE0.ne').const_mul _).sub (hasDerivAt_id E)
  have heq : deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) =ᶠ[nhds ((n:ℝ) * ε)] fun E => ((n : ℝ) - 1) * E⁻¹ - 1 := by
    filter_upwards [lt_mem_nhds hE] with E hE0
    exact (hd E hE0).deriv
  have h2 : HasDerivAt (fun E : ℝ => ((n : ℝ) - 1) * E⁻¹ - 1) (((n : ℝ) - 1) * (-(((n:ℝ) * ε) ^ 2)⁻¹)) ((n:ℝ) * ε) :=
    ((hasDerivAt_inv hE.ne').const_mul ((n : ℝ) - 1)).sub_const 1
  have hval : deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε) = -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) := by
    rw [heq.deriv_eq, h2.deriv]
    field_simp
  refine ⟨hval, ?_⟩
  rw [hval]
  have hn1 : (0:ℝ) ≤ (n:ℝ) - 1 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnpos : (0:ℝ) < n := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [abs_div, abs_neg, abs_of_nonneg hn1, abs_of_pos (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((n:ℝ) - 1) * ((n:ℝ) * ε ^ 2) ≤ (n:ℝ) * ((n:ℝ) * ε ^ 2) := by
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith [this]
