import OMAStatements.S_mo_330387

/-!
# Counterexample for time convolution of an merely integrable kernel

We prove `OMA.S_mo_330387.main`: for `g = (Set.Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ))`,
the integral `F(t) = ∫ s in 0..t, g s` equals `t` on `[0, 1]` and `1` on `[1, ∞)`,
so left and right derivatives at `1` are `1` and `0` and `F` is not differentiable at `1`.
-/

open MeasureTheory Set

namespace OMA.P_mo_330387

private noncomputable def g : ℝ → ℝ :=
  (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ))

private lemma g_intervalIntegrable (a b : ℝ) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  have hint : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (uIoc a b) volume :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact hint.indicator measurableSet_Iic

private lemma integral_g_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..t, g s) = t := by
  have hcongr : EqOn g (fun _ : ℝ => (1 : ℝ)) (uIcc (0 : ℝ) t) := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact indicator_of_mem (le_trans hs.2 ht.2) (fun _ : ℝ => (1 : ℝ))
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
  simp

private lemma integral_g_ge_one {t : ℝ} (ht : 1 ≤ t) :
    (∫ s in (0 : ℝ)..t, g s) = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (g_intervalIntegrable 0 1)
    (g_intervalIntegrable 1 t)]
  have h01 : (∫ s in (0 : ℝ)..1, g s) = 1 := integral_g_Icc ⟨by norm_num, le_rfl⟩
  have h1t : (∫ s in (1 : ℝ)..t, g s) = 0 := by
    have hcongr : EqOn g (fun _ : ℝ => (0 : ℝ)) (Ioc (1 : ℝ) t) := by
      intro s hs
      exact indicator_of_notMem (not_le.mpr hs.1) (fun _ : ℝ => (1 : ℝ))
    rw [intervalIntegral.integral_of_le ht, setIntegral_congr_fun measurableSet_Ioc hcongr]
    simp
  rw [h01, h1t, add_zero]

end OMA.P_mo_330387

/-- Proof of `OMA.S_mo_330387.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
  refine ⟨fun t ht => OMA.P_mo_330387.integral_g_Icc ht,
    fun t ht => OMA.P_mo_330387.integral_g_ge_one ht, ?_⟩
  intro hdiff
  set F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, OMA.P_mo_330387.g s
  have hleft : HasDerivWithinAt F 1 (Icc (0 : ℝ) 1) 1 := by
    refine (hasDerivWithinAt_id (1 : ℝ) (Icc (0 : ℝ) 1)).congr ?_ ?_
    · intro x hx
      exact OMA.P_mo_330387.integral_g_Icc hx
    · exact OMA.P_mo_330387.integral_g_Icc ⟨by norm_num, le_rfl⟩
  have hright : HasDerivWithinAt F 0 (Ici (1 : ℝ)) 1 := by
    refine (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (1 : ℝ)).congr ?_ ?_
    · intro x hx
      exact OMA.P_mo_330387.integral_g_ge_one hx
    · exact OMA.P_mo_330387.integral_g_ge_one le_rfl
  have uleft : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 1 :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩
  have uright : UniqueDiffWithinAt ℝ (Ici (1 : ℝ)) 1 :=
    uniqueDiffOn_Ici (1 : ℝ) 1 (by simp)
  have hd1 : deriv F 1 = 1 :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).derivWithin uleft).symm.trans
      (hleft.derivWithin uleft)
  have hd0 : deriv F 1 = 0 :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Ici (1 : ℝ))).derivWithin uright).symm.trans
      (hright.derivWithin uright)
  linarith
