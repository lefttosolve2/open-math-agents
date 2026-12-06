import OMAStatements.S_arxiv_2611_19371

open OMA.S_arxiv_2611_19371

private lemma mem_rothe_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    toLex (i, j) ∈ rothe w ↔ toLex (i, w.symm j) ∈ inversions w := by
  simp [rothe, inversions, and_comm]

private lemma mem_inversions_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (i k : Fin n) :
    toLex (i, k) ∈ inversions w ↔ toLex (i, w k) ∈ rothe w := by
  simp [rothe, inversions, and_comm]

private lemma mono_after {n : ℕ} {w : Equiv.Perm (Fin n)} {q : Fin n}
    (hno : ∀ k₁ k₂ : Fin n, toLex (k₁, k₂) ∈ inversions w → k₁ ≤ q)
    {k₁ k₂ : Fin n} (hk₁ : q < k₁) (hk₂ : q < k₂) :
    k₁ ≤ k₂ ↔ w k₁ ≤ w k₂ := by
  constructor
  · intro hle
    by_contra! hlt
    have hklt : k₁ < k₂ := lt_of_le_of_ne hle (fun h => ne_of_lt hlt (congrArg w h).symm)
    exact not_lt_of_ge (hno k₁ k₂ ⟨hklt, hlt⟩) hk₁
  · intro hle
    by_contra! hlt
    have hwlt : w k₁ < w k₂ := lt_of_le_of_ne hle (fun h => ne_of_lt hlt (w.injective h).symm)
    exact not_lt_of_ge (hno k₂ k₁ ⟨hlt, hwlt⟩) hk₂

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  constructor
  · rintro ⟨hmem, hub⟩
    have hinv : toLex (q, w.symm p) ∈ inversions w := (mem_rothe_iff w q p).mp hmem
    have hno : ∀ k₁ k₂ : Fin n, toLex (k₁, k₂) ∈ inversions w → k₁ ≤ q := fun k₁ k₂ hk =>
      (Prod.Lex.toLex_le_toLex'.mp (hub ((mem_inversions_iff w k₁ k₂).mp hk))).1
    refine ⟨hinv, fun a ha => ?_⟩
    obtain ⟨⟨i, k⟩, rfl⟩ := toLex.surjective a
    have hr : toLex (i, w k) ∈ rothe w := (mem_inversions_iff w i k).mp ha
    obtain ⟨hiq, heq⟩ := Prod.Lex.toLex_le_toLex'.mp (hub hr)
    refine Prod.Lex.toLex_le_toLex'.mpr ⟨hiq, fun hi => ?_⟩
    subst hi
    exact (mono_after hno ha.1 hinv.1).mpr (by simpa using heq rfl)
  · rintro ⟨hinv, hub⟩
    have hmem : toLex (q, p) ∈ rothe w := (mem_rothe_iff w q p).mpr hinv
    have hno : ∀ k₁ k₂ : Fin n, toLex (k₁, k₂) ∈ inversions w → k₁ ≤ q := fun k₁ k₂ hk =>
      (Prod.Lex.toLex_le_toLex'.mp (hub hk)).1
    refine ⟨hmem, fun a ha => ?_⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective a
    have hi : toLex (i, w.symm j) ∈ inversions w := (mem_rothe_iff w i j).mp ha
    obtain ⟨hiq, heq⟩ := Prod.Lex.toLex_le_toLex'.mp (hub hi)
    refine Prod.Lex.toLex_le_toLex'.mpr ⟨hiq, fun hi' => ?_⟩
    subst hi'
    have hle := (mono_after hno hi.1 hinv.1).mp (heq rfl)
    simpa using hle
