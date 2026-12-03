import OMAStatements.S_mo_236813

open OMA.S_mo_236813

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hE_pos : (0 : ℝ) < (n : ℝ) * ε := mul_pos hn_pos hε
  have hf1 : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) (((n : ℝ) - 1) / x - 1) x := by
    intro x hx
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have hmul : HasDerivAt (fun E : ℝ => ((n : ℝ) - 1) * Real.log E) (((n : ℝ) - 1) * x⁻¹) x :=
      hlog.const_mul ((n : ℝ) - 1)
    have hsub : HasDerivAt (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) (((n : ℝ) - 1) * x⁻¹ - 1) x :=
      hmul.sub (hasDerivAt_id x)
    simpa [div_eq_mul_inv] using hsub
  have hev : deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) =ᶠ[nhds ((n : ℝ) * ε)]
      (fun x : ℝ => ((n : ℝ) - 1) / x - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hE_pos] with x hx
    exact (hf1 x hx).deriv
  have hf2 : HasDerivAt (fun x : ℝ => ((n : ℝ) - 1) / x - 1)
      (-((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2)) ((n : ℝ) * ε) := by
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(((n : ℝ) * ε) ^ 2)⁻¹) ((n : ℝ) * ε) :=
      hasDerivAt_inv hE_pos.ne'
    have hmul : HasDerivAt (fun x : ℝ => ((n : ℝ) - 1) * x⁻¹)
        (((n : ℝ) - 1) * (-(((n : ℝ) * ε) ^ 2)⁻¹)) ((n : ℝ) * ε) :=
      hinv.const_mul ((n : ℝ) - 1)
    have hsub : HasDerivAt (fun x : ℝ => ((n : ℝ) - 1) * x⁻¹ - 1)
        (((n : ℝ) - 1) * (-(((n : ℝ) * ε) ^ 2)⁻¹) - 0) ((n : ℝ) * ε) :=
      hmul.sub (hasDerivAt_const _ (1 : ℝ))
    have hfun : (fun x : ℝ => ((n : ℝ) - 1) / x - 1) = (fun x : ℝ => ((n : ℝ) - 1) * x⁻¹ - 1) := by
      funext x; rw [div_eq_mul_inv]
    rw [hfun]
    convert hsub using 1
    ring
  have hderiv2 :
      deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε) =
      -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) := by
    rw [hev.deriv_eq, hf2.deriv]
  refine ⟨hderiv2, ?_⟩
  rw [hderiv2, abs_div, abs_neg]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [abs_of_nonneg hn1, abs_of_pos (sq_pos_of_pos hE_pos)]
  have hle : ((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) ≤ (n : ℝ) / (((n : ℝ) * ε) ^ 2) := by
    apply div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  calc
    ((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) ≤ (n : ℝ) / (((n : ℝ) * ε) ^ 2) := hle
    _ = 1 / ((n : ℝ) * ε ^ 2) := by
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hεne : ε ≠ 0 := hε.ne'
      field_simp [hne, hεne]
