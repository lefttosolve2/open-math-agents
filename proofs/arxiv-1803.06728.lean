import OMAStatements.S_arxiv_1803_06728

open OMA.S_arxiv_1803_06728

namespace OMA.P_arxiv_1803_06728

/-- The common in-neighbour of `hstep p` and `vstep p` other than `p`. -/
def Q (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + hdir p.2, p.2 + vdir p.1)

theorem hstep_inj {a b : ℤ × ℤ} (h : hstep a = hstep b) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [hstep, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h2
  simp only [Prod.mk.injEq, and_true]
  omega

theorem vstep_inj {a b : ℤ × ℤ} (h : vstep a = vstep b) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [vstep, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  simp only [Prod.mk.injEq, true_and]
  omega

theorem vstep_eq_hstep {a p : ℤ × ℤ} (h : vstep a = hstep p) : a = Q p := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨p1, p2⟩ := p
  simp only [vstep, hstep, Q, hdir, vdir, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  subst h1
  split_ifs at h2 ⊢ <;> omega

theorem hstep_eq_vstep {a p : ℤ × ℤ} (h : hstep a = vstep p) : a = Q p := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨p1, p2⟩ := p
  simp only [vstep, hstep, Q, hdir, vdir, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  subst h2
  split_ifs at h1 ⊢ <;> omega

theorem hstep_ne_vstep (p : ℤ × ℤ) : hstep p ≠ vstep p := by
  intro h
  simp only [vstep, hstep, hdir, Prod.mk.injEq] at h
  split_ifs at h <;> omega

end OMA.P_arxiv_1803_06728

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_06728.main := by
  intro n ω hstepω hinj ⟨i, hi, hiω⟩ ⟨j, hj, hjω⟩
  have key : hstep (ω n) = ω 0 ∨ vstep (ω n) = ω 0 := by
    by_contra H
    rw [not_or] at H
    obtain ⟨H1, H2⟩ := H
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := by
      rcases i with _ | i'
      · exact absurd hiω.symm H1
      · exact ⟨i', rfl⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
      rcases j with _ | j'
      · exact absurd hjω.symm H2
      · exact ⟨j', rfl⟩
    have hi' : ω i' = OMA.P_arxiv_1803_06728.Q (ω n) := by
      rcases hstepω i' (by omega) with h | h
      · rw [h] at hiω
        have := hinj i' (by omega) n le_rfl (OMA.P_arxiv_1803_06728.hstep_inj hiω)
        omega
      · rw [h] at hiω
        exact OMA.P_arxiv_1803_06728.vstep_eq_hstep hiω
    have hj' : ω j' = OMA.P_arxiv_1803_06728.Q (ω n) := by
      rcases hstepω j' (by omega) with h | h
      · rw [h] at hjω
        exact OMA.P_arxiv_1803_06728.hstep_eq_vstep hjω
      · rw [h] at hjω
        have := hinj j' (by omega) n le_rfl (OMA.P_arxiv_1803_06728.vstep_inj hjω)
        omega
    have := hinj i' (by omega) j' (by omega) (hi'.trans hj'.symm)
    subst this
    exact OMA.P_arxiv_1803_06728.hstep_ne_vstep (ω n) (hiω.symm.trans hjω)
  refine ⟨key, ?_⟩
  rcases key with h | h
  · rw [← h]
    simp only [hstep, hdir]
    split_ifs <;> simp
  · rw [← h]
    simp only [vstep, vdir]
    split_ifs <;> simp
