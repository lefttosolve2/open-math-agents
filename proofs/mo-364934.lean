import OMAStatements.S_mo_364934

open OMA.S_mo_364934 Filter

theorem OMA.solution : type_of% @OMA.S_mo_364934.main := by
  intro u hu
  classical
  have hp (x y : ℕ → ℕ) : point u x = point u y ↔ x =ᶠ[(u : Filter ℕ)] y := by
    exact Quotient.eq
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    by_cases h : point u x = point u y
    · apply tendsto_const_nhds.congr'
      filter_upwards [(hp x y).mp h] with n hn
      simp [discreteDist, h, hn]
    · have he : ∀ᶠ n in (u : Filter ℕ), x n ≠ y n :=
        u.eventually_not.mpr fun hxy => h ((hp x y).mpr hxy)
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      simp [discreteDist, h, hn]
  · intro a b
    have hh : point u (fun _ => a) = point u (fun _ => b) ↔ a = b := by
      rw [hp]
      exact ⟨fun h => by obtain ⟨_,hh⟩ := h.exists; exact hh,
      fun h => Eventually.of_forall fun _ => h⟩
    simp [discreteDist, hh]
  · refine ⟨point u id, fun a => ?_⟩
    have he : ∀ᶠ n in (u : Filter ℕ), n ≠ a := hu (eventually_cofinite_ne a)
    have hn : point u id ≠ point u (fun _ => a) := by
      intro h
      exact (u.eventually_not.mp he) ((hp id _).mp h)
    simp [discreteDist, hn]
