import OMAStatements.S_mo_236813

namespace OMA.P_mo_236813
open OMA.S_mo_236813

theorem solution : ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
  deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε)
    = -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) ∧
  |deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε)|
    ≤ 1 / ((n : ℝ) * ε ^ 2) := by
  intro n ε hn hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_pos : 0 < (n : ℝ) * ε := mul_pos hn_pos hε
  have h1 : ∀ E : ℝ, 0 < E →
      deriv (fun s : ℝ => ((n : ℝ) - 1) * Real.log s - s) E = ((n : ℝ) - 1) * E⁻¹ - 1 := by
    intro E hE
    have hd : HasDerivAt (fun s : ℝ => ((n : ℝ) - 1) * Real.log s - s)
        (((n : ℝ) - 1) * E⁻¹ - 1) E :=
      ((Real.hasDerivAt_log (ne_of_gt hE)).const_mul ((n : ℝ) - 1)).sub (hasDerivAt_id E)
    exact hd.deriv
  have hev : deriv (fun s : ℝ => ((n : ℝ) - 1) * Real.log s - s) =ᶠ[nhds ((n : ℝ) * ε)]
      (fun E : ℝ => ((n : ℝ) - 1) * E⁻¹ - 1) := by
    filter_upwards [lt_mem_nhds hx_pos] with E hE
    exact h1 E hE
  have hd2 : HasDerivAt (fun E : ℝ => ((n : ℝ) - 1) * E⁻¹ - 1)
      (((n : ℝ) - 1) * (-(((n : ℝ) * ε) ^ 2)⁻¹) - 0) ((n : ℝ) * ε) :=
    ((hasDerivAt_inv (ne_of_gt hx_pos)).const_mul ((n : ℝ) - 1)).sub (hasDerivAt_const _ (1 : ℝ))
  have hd2' : deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε) =
      -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) := by
    rw [(hd2.congr_of_eventuallyEq hev).deriv]
    ring
  refine ⟨hd2', ?_⟩
  rw [hd2', abs_div, abs_neg]
  have hn1 : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [abs_of_nonneg hn1, abs_of_pos (sq_pos_of_pos hx_pos)]
  have hnum : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
  calc ((n : ℝ) - 1) / ((n : ℝ) * ε) ^ 2
      ≤ (n : ℝ) / ((n : ℝ) * ε) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / ((n : ℝ) * ε ^ 2) := by
        have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        have hε0 : ε ≠ 0 := ne_of_gt hε
        field_simp [hn0, hε0]

end OMA.P_mo_236813

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := OMA.P_mo_236813.solution
