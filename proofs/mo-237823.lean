import OMAStatements.S_mo_237823

namespace OMA.P_mo_237823

open OMA.S_mo_237823 Complex Filter Topology

theorem solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hfz hfsz hne hnes
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [star_star]
    field_simp [hne, hnes]
  · let g : ℂ → ℂ := fun w => f (star w)
    have hg_iff : DifferentiableAt ℂ (fun w => f w / g w) z ↔ DifferentiableAt ℂ g z := by
      constructor
      · intro hF
        have hFne : (fun w => f w / g w) z ≠ 0 := div_ne_zero hne hnes
        have hdiv : DifferentiableAt ℂ (fun w => f w / (f w / g w)) z := hfz.div hF hFne
        have heq : (fun w => f w / (f w / g w)) =ᶠ[𝓝 z] g := by
          have hf_ev : ∀ᶠ w in 𝓝 z, f w ≠ 0 :=
            hfz.continuousAt.eventually_ne hne
          filter_upwards [hf_ev] with w hw
          field_simp [hw]
        exact hdiv.congr_of_eventuallyEq heq.symm
      · intro hg
        exact hfz.div hg hnes
    rw [hg_iff]
    constructor
    · intro hg
      -- Compare directional derivatives of g along real t → 0 and imaginary (I * t) → 0!
      have hg_deriv : HasDerivAt g (deriv g z) z := hg.hasDerivAt
      have hf_deriv : HasDerivAt f (deriv f (star z)) (star z) := hfsz.hasDerivAt
      -- Along t ↦ z + t: g (z + t) = f (star z + t), so real deriv = deriv g z AND = deriv f (star z)!
      have hreal1 : HasDerivAt (fun t : ℝ => g (z + (t : ℂ))) (deriv g z) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
        have hg0 : HasDerivAt g (deriv g z) (z + ((0 : ℝ) : ℂ)) := by
          rw [Complex.ofReal_zero, add_zero]; exact hg_deriv
        have h2 := HasDerivAt.scomp (𝕜 := ℝ) (0 : ℝ) hg0 h1
        exact h2.congr_deriv (by simp)
      have hreal2 : HasDerivAt (fun t : ℝ => g (z + (t : ℂ))) (deriv f (star z)) 0 := by
        have hfun : (fun t : ℝ => g (z + (t : ℂ))) = fun t : ℝ => f (star z + (t : ℂ)) := by
          ext t; simp [g]
        rw [hfun]
        have h1 : HasDerivAt (fun t : ℝ => star z + (t : ℂ)) (1 : ℂ) 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (star z)
        have hf0 : HasDerivAt f (deriv f (star z)) (star z + ((0 : ℝ) : ℂ)) := by
          rw [Complex.ofReal_zero, add_zero]; exact hf_deriv
        have h2 := HasDerivAt.scomp (𝕜 := ℝ) (0 : ℝ) hf0 h1
        exact h2.congr_deriv (by simp)
      have heq1 : deriv g z = deriv f (star z) := hreal1.unique hreal2
      -- Along t ↦ z + I * t: g (z + I * t) = f (star z - I * t), so real deriv = I * deriv g z AND = -I * deriv f (star z)!
      have himag1 : HasDerivAt (fun t : ℝ => g (z + I * (t : ℂ))) (I * deriv g z) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => z + I * (t : ℂ)) I 0 := by
          have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
          have hm : HasDerivAt (fun t : ℝ => I * (t : ℂ)) (I * 1) 0 := h0.const_mul I
          simpa using hm.const_add z
        have hg0 : HasDerivAt g (deriv g z) (z + I * ((0 : ℝ) : ℂ)) := by
          rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hg_deriv
        have h2 := HasDerivAt.scomp (𝕜 := ℝ) (0 : ℝ) hg0 h1
        exact h2.congr_deriv (by simp [mul_comm])
      have himag2 : HasDerivAt (fun t : ℝ => g (z + I * (t : ℂ))) (-(I * deriv f (star z))) 0 := by
        have hfun : (fun t : ℝ => g (z + I * (t : ℂ))) = fun t : ℝ => f (star z + (-I) * (t : ℂ)) := by
          ext t; simp [g]
        rw [hfun]
        have h1 : HasDerivAt (fun t : ℝ => star z + (-I) * (t : ℂ)) (-I) 0 := by
          have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
          have hm : HasDerivAt (fun t : ℝ => (-I) * (t : ℂ)) ((-I) * 1) 0 := h0.const_mul (-I)
          simpa using hm.const_add (star z)
        have hf0 : HasDerivAt f (deriv f (star z)) (star z + (-I) * ((0 : ℝ) : ℂ)) := by
          rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hf_deriv
        have h2 := HasDerivAt.scomp (𝕜 := ℝ) (0 : ℝ) hf0 h1
        exact h2.congr_deriv (by simp [mul_comm])
      have heq2 : I * deriv g z = -(I * deriv f (star z)) := himag1.unique himag2
      rw [heq1] at heq2
      have h2I : (2 * I) * deriv f (star z) = 0 := by linear_combination heq2
      exact (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    · intro h0
      -- Since deriv f (star z) = 0, HasDerivAt f 0 (star z), so g w - g z = o(‖star w - star z‖) = o(‖w - z‖)!
      have hf0 : HasDerivAt f 0 (star z) := h0 ▸ hfsz.hasDerivAt
      have hg0 : HasDerivAt g 0 z := by
        rw [hasDerivAt_iff_isLittleO] at hf0 ⊢
        simp only [smul_zero, sub_zero] at hf0 ⊢
        have hcomp := hf0.comp_tendsto (continuous_star.continuousAt (x := z))
        refine hcomp.trans_isBigO ?_
        refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_)
        change ‖star w - star z‖ ≤ 1 * ‖w - z‖
        rw [one_mul, ← star_sub, norm_star]
      exact hg0.differentiableAt

end OMA.P_mo_237823

theorem OMA.solution : type_of% @OMA.S_mo_237823.main :=
  OMA.P_mo_237823.solution
