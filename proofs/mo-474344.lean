import OMAStatements.S_mo_474344

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_474344.main := by
  intro 𝕜 X _ _ _ _ _ _ A T hT f s t hs ht hf
  have hcomm : (∫ σ in 0..s, T t (T (s - σ) (f σ))) =
      T t (∫ σ in 0..s, T (s - σ) (f σ)) :=
    (T t).intervalIntegral_comp_comm hf
  refine ⟨hcomm, ?_⟩
  intro u hu
  have hst : s ≤ t + s := by linarith
  have h0 : 0 ≤ t + s := hs.trans hst
  obtain ⟨hi, huEnd⟩ := hu (t + s) ⟨h0, le_rfl⟩
  obtain ⟨_, huS⟩ := hu s ⟨hs, hst⟩
  let g : ℝ → X := fun σ => T (t + s - σ) (f σ)
  change IntervalIntegrable g volume 0 (t + s) at hi
  change u (t + s) = T (t + s) (u 0) + ∫ σ in 0..(t + s), g σ at huEnd
  have hi₁ : IntervalIntegrable g volume 0 s := hi.mono_set (by
    rw [Set.uIcc_of_le hs, Set.uIcc_of_le h0]
    exact fun _ hx => ⟨hx.1, hx.2.trans hst⟩)
  have hi₂ : IntervalIntegrable g volume s (t + s) := hi.mono_set (by
    rw [Set.uIcc_of_le hst, Set.uIcc_of_le h0]
    exact fun _ hx => ⟨hs.trans hx.1, hx.2⟩)
  have hfirst : (∫ σ in 0..s, g σ) = T t (∫ σ in 0..s, T (s - σ) (f σ)) := by
    rw [← hcomm]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hs]
    intro σ hσ
    dsimp [g]
    rw [show t + s - σ = t + (s - σ) by ring,
      hT.add_apply t (s - σ) ht (sub_nonneg.mpr hσ.2)]
  have hlast : (∫ σ in s..(t + s), g σ) = ∫ σ in 0..t, T (t - σ) (f (s + σ)) := by
    calc
      _ = ∫ σ in 0..t, g (s + σ) := by
        rw [intervalIntegral.integral_comp_add_left, add_zero, add_comm s t]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro σ _
        dsimp [g]
        rw [show t + s - (s + σ) = t - σ by ring]
  rw [huEnd, hT.add_apply t s ht hs, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    hfirst, hlast, huS, map_add, add_assoc]
