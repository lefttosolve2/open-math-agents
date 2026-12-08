import OMAStatements.S_mo_291980
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291980.main := by
  constructor
  · refine ⟨{ toFun := fun p => (p.1, p.2 + |p.1|)
              invFun := fun p => (p.1, p.2 - |p.1|)
              left_inv := fun p => by simp
              right_inv := fun p => by simp
              continuous_toFun := by fun_prop
              continuous_invFun := by fun_prop }, ?_⟩
    ext ⟨a, b⟩
    simp [eq_comm]
  · rintro ⟨h, hs, hs', himg⟩
    have hmem : ∀ t : ℝ, (h (t, 0)).2 = |(h (t, 0)).1| := fun t => by
      have : h (t, 0) ∈ h '' {p : ℝ × ℝ | p.2 = 0} := ⟨(t, 0), rfl, rfl⟩
      rwa [himg] at this
    obtain ⟨⟨t0, s⟩, hp, hp0⟩ : ((0 : ℝ), (0 : ℝ)) ∈ h '' {p : ℝ × ℝ | p.2 = 0} := by
      rw [himg]; simp
    obtain rfl : s = 0 := hp
    have hv1 : (h (t0, 0)).1 = 0 := by rw [hp0]
    have hv2 : (h (t0, 0)).2 = 0 := by rw [hp0]
    have hL : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) t0 :=
      (hasDerivAt_id t0).prodMk (hasDerivAt_const t0 0)
    have hγ := ((hs.differentiable (by simp)) (t0, 0)).hasFDerivAt.comp_hasDerivAt t0 hL
    have hγ1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t0 hγ
    have hγ2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t0 hγ
    have z1 := (show IsLocalMin (fun t : ℝ => (h (t, 0)).2 - (h (t, 0)).1) t0 from
      Filter.Eventually.of_forall fun t => by
        simp only [hv1, hv2, sub_zero]
        rw [hmem t]; linarith [le_abs_self (h (t, 0)).1]).hasDerivAt_eq_zero (hγ2.sub hγ1)
    have z2 := (show IsLocalMin (fun t : ℝ => (h (t, 0)).2 + (h (t, 0)).1) t0 from
      Filter.Eventually.of_forall fun t => by
        simp only [hv1, hv2, add_zero]
        rw [hmem t]; linarith [neg_abs_le (h (t, 0)).1]).hasDerivAt_eq_zero (hγ2.add hγ1)
    have hz : fderiv ℝ h (t0, 0) (1, 0) = 0 := by
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at z1 z2
      exact Prod.ext (by simp; linarith) (by simp; linarith)
    have := hL.unique (by
      simpa [hz, Function.comp_def] using (((hs'.differentiable (by simp)) (h (t0, 0))).hasFDerivAt.comp_hasDerivAt t0 hγ) :
        HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) 0 t0)
    simp at this
