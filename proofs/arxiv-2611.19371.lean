import OMAStatements.S_arxiv_2611_19371

-- Problem: Bumpless pipe dreams for involutions and shifted plane partitions
-- Upstream: formal-conjectures statements/arxiv-2611.19371.lean:0 (declaration OMA.S_arxiv_2611_19371.main)
-- Credit: @dogebi (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Marberg, Morales, Yu, Bumpless pipe dreams for involutions and shifted
-- plane partitions, Lemma 2.14: the lexicographically greatest cell (q, p)
-- of the Rothe diagram of w corresponds to the lexicographically greatest
-- inversion (q, w.symm p). Proof: the first-coordinate-preserving bijection
-- (i, j) maps to (i, w.symm j) sends Rothe cells to inversions; if (q, p)
-- is lex-greatest then w is pointwise increasing on rows after q (any drop
-- w k < w i with q < i < k would make (i, w k) a Rothe cell in a later row),
-- which is exactly what is needed to compare second coordinates within row q.

namespace OMA

open OMA.S_arxiv_2611_19371

private theorem fwd {n : ℕ} (w : Equiv.Perm (Fin n)) (q p : Fin n)
    (hmax : IsGreatest (rothe w) (toLex (q, p))) :
    IsGreatest (inversions w) (toLex (q, w.symm p)) := by
  have hmem : toLex (q, w.symm p) ∈ inversions w := by
    show q < w.symm p ∧ w (w.symm p) < w q
    exact ⟨hmax.1.2, by rw [Equiv.apply_symm_apply]; exact hmax.1.1⟩
  refine ⟨hmem, ?_⟩
  have hmono : ∀ i : Fin n, q < i → ∀ k : Fin n, i < k → w i < w k := by
    intro i hqi k hik
    by_contra hcon
    rcases lt_or_eq_of_le (not_lt.mp hcon) with hlt | heq
    · have hcell : toLex (i, w k) ∈ rothe w := by
        show w k < w i ∧ i < w.symm (w k)
        refine ⟨hlt, ?_⟩
        rw [Equiv.symm_apply_apply]
        exact hik
      have := hmax.2 hcell
      rw [Prod.Lex.toLex_le_toLex] at this
      rcases this with h1 | ⟨h1, h2⟩
      · exact absurd h1 (by omega : ¬ i < q)
      · exact absurd h1 (by omega : ¬ i = q)
    · exact absurd (w.injective heq) (by omega : ¬ k = i)
  set P := w.symm p with hP
  have hqP : q < P := hmax.1.2
  rintro ⟨i, k⟩ hainv
  obtain ⟨ha1, ha2⟩ := hainv
  have hcell : toLex (i, w k) ∈ rothe w := by
    show w k < w i ∧ i < w.symm (w k)
    rw [Equiv.symm_apply_apply]
    exact ⟨ha2, ha1⟩
  have hle := hmax.2 hcell
  rw [Prod.Lex.toLex_le_toLex] at hle
  rcases hle with h1 | ⟨h1, h2⟩
  · show toLex (i, k) ≤ toLex (q, P)
    rw [Prod.Lex.toLex_le_toLex]
    exact Or.inl h1
  · have hiq : i = q := h1
    show toLex (i, k) ≤ toLex (q, P)
    rw [Prod.Lex.toLex_le_toLex]
    refine Or.inr ⟨hiq, ?_⟩
    by_contra hcon
    have hgt : P < k := not_le.mp hcon
    have hwp : w P = p := Equiv.apply_symm_apply w p
    have hkgeq : q ≤ k := by
      by_contra hcon3
      have hc2 : i < w.symm (w k) := hcell.2
      rw [Equiv.symm_apply_apply] at hc2
      rw [hiq] at hc2
      omega
    have hwlt : w k ≤ p := h2
    have hkey : w P < w k := hmono P (by omega) k (by omega)
    rw [hwp] at hkey
    omega

private theorem bwd {n : ℕ} (w : Equiv.Perm (Fin n)) (q p : Fin n)
    (hmax : IsGreatest (inversions w) (toLex (q, w.symm p))) :
    IsGreatest (rothe w) (toLex (q, p)) := by
  have hmem : toLex (q, p) ∈ rothe w := by
    obtain ⟨ha, hb⟩ := hmax.1
    simp only [ofLex_toLex] at ha hb
    show p < w q ∧ q < w.symm p
    rw [Equiv.apply_symm_apply] at hb
    exact ⟨hb, ha⟩
  refine ⟨hmem, ?_⟩
  have hmono : ∀ i : Fin n, q < i → ∀ k : Fin n, i < k → w i < w k := by
    intro i hqi k hik
    by_contra hcon
    rcases lt_or_eq_of_le (not_lt.mp hcon) with hlt | heq
    · have hcell : toLex (i, k) ∈ inversions w := by
        show i < k ∧ w k < w i
        exact ⟨hik, hlt⟩
      have := hmax.2 hcell
      rw [Prod.Lex.toLex_le_toLex] at this
      rcases this with h1 | ⟨h1, h2⟩
      · exact absurd h1 (by omega : ¬ i < q)
      · exact absurd h1 (by omega : ¬ i = q)
    · exact absurd (w.injective heq) (by omega : ¬ k = i)
  set P := w.symm p with hP
  have hqP : q < P := hmax.1.1
  have hwp : w P = p := Equiv.apply_symm_apply w p
  rintro ⟨i, j⟩ hcell
  obtain ⟨hc1, hc2⟩ := hcell
  have hinv : toLex (i, w.symm j) ∈ inversions w := by
    show i < w.symm j ∧ w (w.symm j) < w i
    rw [Equiv.apply_symm_apply]
    exact ⟨hc2, hc1⟩
  have hle := hmax.2 hinv
  rw [Prod.Lex.toLex_le_toLex] at hle
  rcases hle with h1 | ⟨h1, h2⟩
  · show toLex (i, j) ≤ toLex (q, p)
    rw [Prod.Lex.toLex_le_toLex]
    exact Or.inl h1
  · have hiq : i = q := h1
    show toLex (i, j) ≤ toLex (q, p)
    rw [Prod.Lex.toLex_le_toLex]
    refine Or.inr ⟨hiq, ?_⟩
    have hJgt : q < w.symm j := hiq ▸ hc2
    have hJle : w.symm j ≤ P := h2
    have hJW : w (w.symm j) = j := Equiv.apply_symm_apply w j
    have hkey : w (w.symm j) ≤ w P := by
      rcases lt_or_eq_of_le hJle with hlt | heq
      · exact (hmono (w.symm j) hJgt P hlt).le
      · rw [heq]
    rw [hJW, hwp] at hkey
    exact hkey

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  exact Iff.intro (fwd w q p) (bwd w q p)

end OMA
