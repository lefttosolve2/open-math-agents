import OMAStatements.S_mo_215792

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by
  intro X _ φ N Init h0 hadd hc hN hI H x hx t ht
  by_contra hnot
  have hg : Continuous fun t => φ t x := hc x
  set S := {s : ℝ | 0 ≤ s ∧ φ s x ∉ N} with hSdef
  have hSne : S.Nonempty := ⟨t, ht, hnot⟩
  have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  set τ := sInf S with hτdef
  have hτ0 : 0 ≤ τ := le_csInf hSne (fun s hs => hs.1)
  have hle : ∀ s ∈ S, τ ≤ s := fun s hs => csInf_le hSbdd hs
  have hbelow : ∀ s, 0 ≤ s → s < τ → φ s x ∈ N := by
    intro s hs hsτ
    by_contra h
    exact absurd (hle s ⟨hs, h⟩) (not_le.mpr hsτ)
  have hgap : ∀ c > (0 : ℝ), (∀ s, τ ≤ s → s < τ + c → φ s x ∈ N) → False := by
    intro c hc0 hcN
    have : τ + c ≤ τ := by
      apply le_csInf hSne
      intro s hs
      by_contra hlt
      push Not at hlt
      exact hs.2 (hcN s (hle s hs) hlt)
    linarith
  have hτN : φ τ x ∈ N := by
    by_cases hτ : τ = 0
    · rw [hτ, h0]
      exact hI hx
    · have hcl : IsClosed ((fun t => φ t x) ⁻¹' N) := hN.preimage hg
      have hsub : Set.Ico 0 τ ⊆ (fun t => φ t x) ⁻¹' N := fun s hs => hbelow s hs.1 hs.2
      have := closure_minimal hsub hcl
      rw [closure_Ico (Ne.symm hτ)] at this
      exact this ⟨hτ0, le_rfl⟩
  have hfront : φ τ x ∈ frontier N := by
    rw [frontier, hN.closure_eq]
    refine ⟨hτN, fun hint => ?_⟩
    have hopen : IsOpen ((fun t => φ t x) ⁻¹' interior N) := isOpen_interior.preimage hg
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen τ hint
    apply hgap ε hε
    intro s hs1 hs2
    have hsb : s ∈ Metric.ball τ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact interior_subset (hball hsb)
  obtain ⟨δ, hδ, hδN⟩ := H x hx τ hτ0 hfront
  apply hgap δ hδ
  intro s hs1 hs2
  have := hδN (s - τ) ⟨by linarith, by linarith⟩
  rw [← hadd] at this
  rw [show s - τ + τ = s by ring] at this
  exact this
