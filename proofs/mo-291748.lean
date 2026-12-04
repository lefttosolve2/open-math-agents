import OMAStatements.S_mo_291748

open OMA.S_mo_291748

theorem OMA.solution : type_of% @OMA.S_mo_291748.main := by
  classical
  intro R _ I
  have singleton_le {a : R} {L : Ideal R} : Ideal.span {a} ≤ L ↔ a ∈ L := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    rfl
  constructor
  · intro h
    let J : I → Ideal R := fun a => Ideal.span {a.val}
    have hI : I ≤ ⨆ a, J a := by
      intro a ha
      exact (le_iSup J ⟨a, ha⟩) (Ideal.subset_span (by simp))
    obtain ⟨x, hx⟩ := h J hI
    have heq : I = Ideal.span {x.val} :=
      le_antisymm hx (singleton_le.mpr x.property)
    let K : {a : R // ¬ a ∣ x.val} → Ideal R := fun a => Ideal.span {a.val}
    let M : Ideal R := ⨆ a, K a
    have hxM : x.val ∉ M := by
      intro hm
      have hle : I ≤ M := heq.symm ▸ (singleton_le.mpr hm)
      obtain ⟨a, ha⟩ := h K hle
      have hxa : x.val ∈ Ideal.span {a.val} := ha x.property
      exact a.property (Ideal.mem_span_singleton.mp hxa)
    refine ⟨x.val, heq, M, Set.ext ?_, ?_⟩
    · intro a
      change a ∈ M ↔ ¬ a ∣ x.val
      constructor
      · intro ha hd
        exact hxM ((singleton_le.mpr ha)
          (Ideal.mem_span_singleton.mpr hd))
      · intro ha
        exact (le_iSup K ⟨a, ha⟩) (Ideal.subset_span (by simp))
    · intro htop
      apply hxM
      rw [htop]
      simp
  · rintro ⟨x, rfl, M, hM, _⟩ A J hJ
    by_contra hn
    have hJM : ∀ i, J i ≤ M := by
      intro i a ha
      have hnd : ¬ a ∣ x := by
        intro hd
        exact hn ⟨i, singleton_le.mpr
          ((singleton_le.mpr ha)
            (Ideal.mem_span_singleton.mpr hd))⟩
      change a ∈ (M : Set R)
      rw [hM]
      exact hnd
    have hx : x ∈ M := singleton_le.mp (hJ.trans (iSup_le hJM))
    change x ∈ (M : Set R) at hx
    rw [hM] at hx
    exact hx (dvd_refl x)
