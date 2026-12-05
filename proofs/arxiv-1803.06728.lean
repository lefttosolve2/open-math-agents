import OMAStatements.S_arxiv_1803_06728
import Mathlib

open OMA.S_arxiv_1803_06728

theorem OMA.aux_h (a p : ℤ × ℤ) (h : hstep a = hstep p ∨ vstep a = hstep p) :
    a = p ∨ a = (p.1 + hdir p.2, p.2 + vdir p.1) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨p1, p2⟩ := p
  simp only [hstep, vstep, hdir, vdir, Prod.mk.injEq] at h ⊢
  split_ifs at h ⊢ <;> omega

theorem OMA.aux_v (a p : ℤ × ℤ) (h : hstep a = vstep p ∨ vstep a = vstep p) :
    a = p ∨ a = (p.1 + hdir p.2, p.2 + vdir p.1) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨p1, p2⟩ := p
  simp only [hstep, vstep, hdir, vdir, Prod.mk.injEq] at h ⊢
  split_ifs at h ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_06728.main := by
  intro n ω hst hinj ⟨i, hi, hih⟩ ⟨j, hj, hjv⟩
  have hne : hstep (ω n) ≠ vstep (ω n) := by
    intro h
    have h1 := congrArg Prod.fst h
    simp only [hstep, vstep, hdir] at h1
    split_ifs at h1 <;> omega
  have key : i = 0 ∨ j = 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨hi0, hj0⟩ := hcon
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h1 := hst i' (by omega)
    have h2 := hst j' (by omega)
    rw [hih] at h1
    rw [hjv] at h2
    have e1 := OMA.aux_h (ω i') (ω n) (h1.imp Eq.symm Eq.symm)
    have e2 := OMA.aux_v (ω j') (ω n) (h2.imp Eq.symm Eq.symm)
    have e1' : ω i' = ((ω n).1 + hdir (ω n).2, (ω n).2 + vdir (ω n).1) := by
      rcases e1 with e | e
      · exact absurd (hinj i' (by omega) n le_rfl e) (by omega)
      · exact e
    have e2' : ω j' = ((ω n).1 + hdir (ω n).2, (ω n).2 + vdir (ω n).1) := by
      rcases e2 with e | e
      · exact absurd (hinj j' (by omega) n le_rfl e) (by omega)
      · exact e
    have hij : i' = j' := hinj i' (by omega) j' (by omega) (e1'.trans e2'.symm)
    subst hij
    exact hne (hih.symm.trans hjv)
  rcases key with h0 | h0
  · subst h0
    refine ⟨Or.inl hih.symm, ?_⟩
    rw [hih]
    simp only [hstep, hdir]
    split_ifs <;> simp
  · subst h0
    refine ⟨Or.inr hjv.symm, ?_⟩
    rw [hjv]
    simp only [vstep, vdir]
    split_ifs <;> simp
