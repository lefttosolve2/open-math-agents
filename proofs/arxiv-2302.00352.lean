import OMAStatements.S_arxiv_2302_00352

open OMA.S_arxiv_2302_00352

private lemma flipOfCompl {V : Type} {G H : SimpleGraph V} {k : ℕ}
    (h : IsFlip G H k) : IsFlip Gᶜ H k := by
  classical
  obtain ⟨part, toggle, hsym, hAdj⟩ := h
  refine ⟨part, (fun i j ↦ ¬ toggle i j),
    ⟨fun i j h hj ↦ h (@Std.Symm.symm _ _ hsym j i hj)⟩, ?_⟩
  intro v w hne
  rw [hAdj v w hne, G.compl_adj, and_iff_right hne, not_not]
  tauto

private lemma restart {V : Type} {G J : SimpleGraph V} {k : ℕ} {r : ℕ∞}
    (h : ∀ v, Wins (fun H ↦ IsFlip G H k) r G v) :
    ∀ v, Wins (fun H ↦ IsFlip G H k) r J v := by
  intro v
  have hG : IsFlip G G k := by
    obtain ⟨H, hH⟩ : ∃ H, IsFlip G H k := by
      cases h v with
      | move _ _ H hH _ => exact ⟨H, hH⟩
    obtain ⟨part, _⟩ := hH
    exact ⟨part, (fun _ _ ↦ False), ⟨fun _ _ hf ↦ hf⟩, by simp⟩
  exact Wins.move J v G hG (fun w _ _ ↦ h w)

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352.main := by
  intro V _ G r
  unfold flipWidth
  apply congrArg sInf
  ext k
  have hLegal : (fun H ↦ IsFlip Gᶜ H k) = (fun H ↦ IsFlip G H k) := by
    funext H
    exact propext ⟨fun h ↦ by simpa only [compl_compl] using flipOfCompl h, flipOfCompl⟩
  change (∀ v, Wins (fun H ↦ IsFlip Gᶜ H k) r Gᶜ v) ↔
    ∀ v, Wins (fun H ↦ IsFlip G H k) r G v
  exact ⟨fun h ↦ by rw [← hLegal]; exact restart h,
    fun h ↦ by rw [hLegal]; exact restart h⟩
