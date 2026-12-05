import OMAStatements.S_arxiv_2609_34307

open OMA.S_arxiv_2609_34307 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34307.main := by
  intro G V _ _ _ _ _ H χ hfl hP
  obtain ⟨s, hs0, hs1⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfl
  obtain ⟨f, hf0, hf⟩ := hP
  classical
  have hex : ∃ k, ∃ h : k < s.length + 1, ∃ v ∈ s ⟨k, h⟩, f v ≠ 0 := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra hc; push_neg at hc; exact hf0 (LinearMap.ext hc)
    refine ⟨s.length, by omega, v, ?_, hv⟩
    have : s ⟨s.length, by omega⟩ = s.last := rfl
    rw [this, hs1]; trivial
  let m := Nat.find hex
  have hm : ∃ h : m < s.length + 1, ∃ v ∈ s ⟨m, h⟩, f v ≠ 0 := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    obtain ⟨h, v, hv, hfv⟩ := hm
    have : s ⟨m, h⟩ = s.head := by
      show s ⟨m, h⟩ = s 0
      congr 1; ext; simp [h0]
    rw [this, hs0] at hv
    rw [(Submodule.mem_bot _).mp hv, map_zero] at hfv
    exact hfv rfl
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hlt, v, hv, hfv⟩ := hm
  have hjl : j < s.length := by omega
  let i : Fin s.length := ⟨j, hjl⟩
  have hsucc : s i.succ = s ⟨m, hlt⟩ := by congr 1; ext; simp [i, hj]
  have hvan : ∀ w ∈ s i.castSucc, f w = 0 := by
    intro w hw
    by_contra hc
    have := Nat.find_min hex (show j < m by omega)
    exact this ⟨by omega, w, hw, hc⟩
  refine ⟨s, hs0, hs1, i, ?_⟩
  set W := s i.succ
  set N := (s i.castSucc).comap W.subtype
  let g : W →ₗ[ℂ] ℂ := f ∘ₗ (W.subtype.restrictScalars ℂ)
  have hg : N.restrictScalars ℂ ≤ LinearMap.ker g := by
    intro w hw
    exact hvan _ hw
  let F : (W ⧸ N) →ₗ[ℂ] ℂ :=
    ((N.restrictScalars ℂ).liftQ g hg) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv ℂ N).symm.toLinearMap
  have hF : ∀ w : W, F (Submodule.Quotient.mk w) = f w := by
    intro w
    rfl
  refine ⟨F, ?_, ?_⟩
  · intro hF0
    have hvW : v ∈ W := by rw [hsucc]; exact hv
    have := hF ⟨v, hvW⟩
    rw [hF0] at this
    exact hfv (by simpa using this.symm)
  · intro h q
    induction q using Submodule.Quotient.induction_on with
    | H w =>
      rw [← Submodule.Quotient.mk_smul, hF, hF]
      exact hf h w
