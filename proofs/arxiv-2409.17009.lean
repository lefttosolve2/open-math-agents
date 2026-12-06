import OMAStatements.S_arxiv_2409_17009

open OMA.S_arxiv_2409_17009

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_17009.main := by
  intro I hfin hupper hstab
  have hmax : ∀ m ∉ I, ∃ γ : ℕ, zPower m γ ∉ I ∧ (∀ δ, zPower m δ ∉ I → δ ≤ γ) := by
    intro m hm
    let S : Set ℕ := {δ : ℕ | zPower m δ ∉ I}
    have hSinj : Function.Injective (zPower m) := by
      intro δ₁ δ₂ heq
      have h2 := congrFun heq 2
      simp only [zPower, Pi.add_apply, Pi.single_eq_same] at h2
      omega
    have hSfin : S.Finite := hfin.preimage (Set.injOn_of_injective hSinj)
    have hSne : hSfin.toFinset.Nonempty := ⟨0, hSfin.mem_toFinset.mpr (by simpa [S, zPower] using hm)⟩
    refine ⟨hSfin.toFinset.max' hSne, ?_, ?_⟩
    · have := hSfin.toFinset.max'_mem hSne
      exact hSfin.mem_toFinset.mp this
    · intro δ hδ
      exact Finset.le_max' _ _ (hSfin.mem_toFinset.mpr hδ)
  refine ⟨hmax, ?_⟩
  intro m
  constructor
  · intro ⟨hm, hmul⟩
    refine ⟨m, 0, hm, by simp [zPower], hm, ?_⟩
    intro δ hδ
    by_contra hlt
    have h1 : 1 ≤ δ := by omega
    have hle : mulVar m 2 ≤ zPower m δ := by
      intro i
      fin_cases i <;> simp [mulVar, zPower, h1]
    exact hδ (hupper hle (hmul 2))
  · rintro ⟨m', γ, _, hmg, hm, hmax_γ⟩
    refine ⟨hm, ?_⟩
    have hm2 : mulVar m 2 ∈ I := by
      have hsucc : mulVar m 2 = zPower m' (γ + 1) := by
        rw [← hmg]
        ext i
        fin_cases i <;> simp [mulVar, zPower] <;> ring
      rw [hsucc]
      by_contra hnot
      have hle := hmax_γ (γ + 1) hnot
      omega
    intro i
    rcases lt_trichotomy i 2 with hi | rfl | hi
    · exact hstab m i 2 hi hm2
    · exact hm2
    · exact absurd hi (Fin.le_last i |>.not_gt)
