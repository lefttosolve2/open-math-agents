import OMAStatements.S_arxiv_2606_02921

open LinearMap

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02921.main := by
  intro V _ _ _ B hA hN K
  have hR : B.IsRefl := hA.isRefl
  constructor
  · intro hK
    let P : Set (Submodule ℂ V) := {S | B.orthogonal K ≤ S ∧ S ≤ K ∧ S ≤ B.orthogonal S}
    have h0 : B.orthogonal K ∈ P := by
      refine ⟨le_rfl, hK, ?_⟩
      exact le_trans hK (BilinForm.le_orthogonal_orthogonal hR)
    obtain ⟨S, ⟨hS1, hS2, hS3⟩, hmax⟩ := (wellFounded_gt (α := Submodule ℂ V)).has_min P ⟨_, h0⟩
    refine ⟨S, hS2, le_antisymm hS3 ?_⟩
    intro v hv
    by_contra hvS
    have hvK : v ∈ K := by
      have := BilinForm.orthogonal_le (B := B) hS1 hv
      rwa [BilinForm.orthogonal_orthogonal hN hR] at this
    apply hmax (S ⊔ Submodule.span ℂ {v})
    · refine ⟨le_trans hS1 le_sup_left, sup_le hS2 ?_, ?_⟩
      · rw [Submodule.span_le]; simpa using hvK
      · intro a ha
        rw [BilinForm.mem_orthogonal_iff]
        intro b hb
        obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
        obtain ⟨s', hs', c', hc', rfl⟩ := Submodule.mem_sup.1 hb
        obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hc
        obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.1 hc'
        have e1 : B s' s = 0 := hS3 hs s' hs'
        have e2 : B s' v = 0 := hv s' hs'
        have e3 : B v s = 0 := (hA.eq_iff).1 (hv s hs)
        have e4 : B v v = 0 := hA v
        simp [e1, e2, e3, e4]
    · refine lt_of_le_of_ne le_sup_left ?_
      intro h
      apply hvS
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  · rintro ⟨S, hSK, hS⟩
    calc B.orthogonal K ≤ B.orthogonal S := BilinForm.orthogonal_le hSK
      _ = S := hS.symm
      _ ≤ K := hSK
