import OMAStatements.S_mo_221236

theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  classical
  intro κ _
  by_contra h
  obtain ⟨s, hs, hc⟩ := Order.exists_cof_eq (κ → ℕ)
  have hle : Cardinal.mk s ≤ Cardinal.mk κ := hc.trans_le (le_of_not_gt h)
  obtain ⟨e⟩ := (Cardinal.le_def s κ).mp hle
  let g : κ → ℕ := fun i =>
    if hi : ∃ f : s, e f = i then (Classical.choose hi).val i + 1 else 0
  obtain ⟨f, hf, hfg⟩ := hs g
  let x : s := ⟨f, hf⟩
  have hx : ∃ y : s, e y = e x := ⟨x, rfl⟩
  have he : Classical.choose hx = x := e.injective (Classical.choose_spec hx)
  have hgi : g (e x) = f (e x) + 1 := by
    simp only [g, dif_pos hx, he, x]
  have hk : g (e x) ≤ f (e x) := hfg (e x)
  rw [hgi] at hk
  omega
