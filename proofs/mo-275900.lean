import OMAStatements.S_mo_275900

theorem OMA.solution : type_of% @OMA.S_mo_275900.main := by
  intro H
  let f : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let u : Fin 1 → ℝ := fun _ => -1
  have hf : f ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (fun _ => 1)
    simp [f] at this
  have hA : (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (fun _ => 1)
    have := congrFun this 0
    simp at this
  have key := (H 1 1 f LinearMap.id 0 {u} ⊤ hf hA (by simp) 0).mp ?_
  · obtain ⟨⟨x, ⟨hx, _⟩, hx0⟩, _⟩ := key
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp [f, u] at hx0
  · constructor
    · refine ⟨0, ⟨Submodule.zero_mem _, by simp⟩, by simp⟩
    · rintro y ⟨x, ⟨hx, _⟩, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp [f, u]
      change 0 ≤ (a : ℝ) * 1
      simpa using a.2

