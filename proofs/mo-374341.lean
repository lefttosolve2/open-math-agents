import OMAStatements.S_mo_374341

open OMA.S_mo_374341

theorem OMA.succ_iff {K : ℕ} (x y : Fin K → ℕ) :
    Succ x y ↔ ∃ i, y i < x i ∧ ∀ j, i < j → x j = y j := by
  constructor
  · rintro ⟨_, i, ⟨_, hmax⟩, hlt⟩
    refine ⟨i, hlt, ?_⟩
    intro j hij
    by_contra hne
    have hji : j ≤ i := hmax hne
    exact absurd hji (not_le.mpr hij)
  · rintro ⟨i, hlt, h⟩
    have hne : x i ≠ y i := Nat.ne_of_gt hlt
    refine ⟨fun hxy => hne (by rw [hxy]), i, ⟨hne, ?_⟩, hlt⟩
    intro j hj
    by_contra hij
    exact hj (h j (not_le.mp hij))

theorem OMA.solution : type_of% @OMA.S_mo_374341.main := by
  intro K
  have trich : ∀ x y : Fin K → ℕ, x ≠ y → Succ x y ∨ Succ y x := by
    intro x y hne
    have hne' : (Finset.univ.filter (fun i => x i ≠ y i)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hne
      funext i
      by_contra hi
      have hmem : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by simp [hi]
      rw [h] at hmem
      simp at hmem
    obtain ⟨i, hmem, hle⟩ : ∃ i, i ∈ Finset.univ.filter (fun i => x i ≠ y i) ∧
        ∀ j, j ∈ Finset.univ.filter (fun i => x i ≠ y i) → j ≤ i :=
      ⟨_, Finset.max'_mem _ hne', fun j hj => Finset.le_max' _ j hj⟩
    rw [Finset.mem_filter] at hmem
    have hmax : ∀ j, i < j → x j = y j := by
      intro j hij
      by_contra hj
      have hji : j ≤ i := hle j (by simp [hj])
      exact absurd hji (not_le.mpr hij)
    rcases lt_or_gt_of_ne hmem.2 with h | h
    · right
      rw [OMA.succ_iff]
      exact ⟨i, h, fun j hij => (hmax j hij).symm⟩
    · left
      rw [OMA.succ_iff]
      exact ⟨i, h, hmax⟩
  have asymm : ∀ x y : Fin K → ℕ, Succ x y → Succ y x → False := by
    intro x y h1 h2
    rw [OMA.succ_iff] at h1 h2
    obtain ⟨i, hi, hi'⟩ := h1
    obtain ⟨k, hk, hk'⟩ := h2
    rcases lt_trichotomy i k with h | h | h
    · have h3 := hi' k h
      omega
    · subst h
      omega
    · have h3 := hk' i h
      omega
  have trans : ∀ x y z : Fin K → ℕ, Succ x y → Succ y z → Succ x z := by
    intro x y z h1 h2
    rw [OMA.succ_iff] at h1 h2 ⊢
    obtain ⟨i, hi, hi'⟩ := h1
    obtain ⟨k, hk, hk'⟩ := h2
    rcases lt_trichotomy i k with h | h | h
    · refine ⟨k, ?_, ?_⟩
      · have h3 := hi' k h
        omega
      · intro j hj
        rw [hi' j (lt_trans h hj), hk' j hj]
    · subst h
      refine ⟨i, by omega, ?_⟩
      intro j hj
      rw [hi' j hj, hk' j hj]
    · refine ⟨i, ?_, ?_⟩
      · have h3 := hk' i h
        omega
      · intro j hj
        rw [hi' j hj, hk' j (lt_trans h hj)]
  refine ⟨fun x => Or.inl rfl, ?_, ?_, ?_⟩
  · intro x y h1 h2
    by_contra hne
    rcases h1 with h1 | h1
    · exact hne h1
    rcases h2 with h2 | h2
    · exact hne h2.symm
    exact asymm x y h1 h2
  · intro x y z h1 h2
    rcases h1 with rfl | h1
    · exact h2
    rcases h2 with rfl | h2
    · exact Or.inr h1
    exact Or.inr (trans x y z h1 h2)
  · intro x y
    by_cases h : x = y
    · exact Or.inl (Or.inl h)
    rcases trich x y h with h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inr (Or.inr h')
