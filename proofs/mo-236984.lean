import OMAStatements.S_mo_236984

theorem OMA.solution : type_of% @OMA.S_mo_236984.main := by
  intro V W _ _ _ _ E C H d P L L₂ closed pe pc ph comm cartan ψ h s _hψ hh hs
  have hHker : ∀ x ∈ H, d x = 0 := by
    intro x hx
    have : x ∈ LinearMap.ker d := by rw [closed]; exact Submodule.mem_sup_right hx
    exact this
  have hEker : ∀ x ∈ E, d x = 0 := by
    intro x hx
    have : x ∈ LinearMap.ker d := by rw [closed]; exact Submodule.mem_sup_left hx
    exact this
  have hd : ∀ k ∈ H, d (s + k + L (ψ + h)) = d s + L₂ (d ψ) := by
    intro k hk
    rw [map_add, map_add, map_add, map_add, hHker k hk, comm ψ, hEker _ (cartan h hh)]
    abel
  refine ⟨hd, fun k hk => ⟨fun hmem => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rw [← hd k hk]
    exact hEker _ hmem
  · have hP := pe _ hmem
    simp only [map_add] at hP
    rw [pc s hs, ph k hk, pe _ (cartan h hh)] at hP
    rw [eq_neg_iff_add_eq_zero]
    simpa using hP
  · have hker : s + k + L (ψ + h) ∈ LinearMap.ker d := by
      rw [LinearMap.mem_ker, hd k hk, h1]
    rw [closed, Submodule.mem_sup] at hker
    obtain ⟨e, he, h', hh', hsum⟩ := hker
    have hP : P (s + k + L (ψ + h)) = h' := by
      rw [← hsum, map_add, pe e he, ph h' hh', zero_add]
    have hP2 : P (s + k + L (ψ + h)) = 0 := by
      simp only [map_add]
      rw [pc s hs, ph k hk, pe _ (cartan h hh), h2]
      abel
    rw [hP] at hP2
    rw [← hsum, hP2, add_zero]
    exact he
