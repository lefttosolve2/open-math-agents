import OMAStatements.S_arxiv_2611_19371
import Mathlib

/-!
Cells (i, j) of the Rothe diagram correspond to inversions (i, w⁻¹ j). If q is the largest row
carrying an inversion, w is strictly increasing on the indices above q, which makes the
correspondence order preserving inside row q; this gives both directions.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  have hall : ∀ (P : Fin n ×ₗ Fin n → Prop), (∀ i j, P (toLex (i, j))) → ∀ a, P a :=
    fun P h a => h (ofLex a).1 (ofLex a).2
  have hle : ∀ a b c d : Fin n, toLex (a, b) ≤ toLex (c, d) ↔ a < c ∨ a = c ∧ b ≤ d :=
    fun _ _ _ _ => Prod.Lex.toLex_le_toLex
  have hK : (∀ i k, toLex (i, k) ∈ OMA.S_arxiv_2611_19371.inversions w → i ≤ q) →
      ∀ x y : Fin n, q < x → x < y → w x < w y := by
    intro hrow x y hqx hxy
    rcases lt_or_gt_of_ne (w.injective.ne (ne_of_lt hxy)) with h | h
    · exact h
    · exact absurd (hrow x y ⟨hxy, h⟩) (not_le.mpr hqx)
  constructor
  · rintro ⟨hR, ub⟩
    have hR' : p < w q ∧ q < w.symm p := hR
    have hrow : ∀ i k, toLex (i, k) ∈ OMA.S_arxiv_2611_19371.inversions w →
        i < q ∨ i = q ∧ w k ≤ p := by
      intro i k hik
      have hik' : i < k ∧ w k < w i := hik
      have hmem : toLex (i, w k) ∈ OMA.S_arxiv_2611_19371.rothe w :=
        show w k < w i ∧ i < w.symm (w k) by
          rw [Equiv.symm_apply_apply]; exact ⟨hik'.2, hik'.1⟩
      exact (hle _ _ _ _).mp (ub hmem)
    have hrow' : ∀ i k, toLex (i, k) ∈ OMA.S_arxiv_2611_19371.inversions w → i ≤ q := by
      intro i k hik
      rcases hrow i k hik with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    refine ⟨show q < w.symm p ∧ w (w.symm p) < w q by
      rw [Equiv.apply_symm_apply]; exact ⟨hR'.2, hR'.1⟩, ?_⟩
    refine hall _ ?_
    intro i k hik
    rw [hle]
    rcases hrow i k hik with h | ⟨h, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      by_contra hc
      have := hK hrow' _ _ hR'.2 (not_le.mp hc)
      rw [Equiv.apply_symm_apply] at this
      exact absurd h2 (not_le.mpr this)
  · rintro ⟨hI, ub⟩
    have hI' : q < w.symm p ∧ w (w.symm p) < w q := hI
    rw [Equiv.apply_symm_apply] at hI'
    have hrow' : ∀ i k, toLex (i, k) ∈ OMA.S_arxiv_2611_19371.inversions w → i ≤ q := by
      intro i k hik
      rcases (hle _ _ _ _).mp (ub hik) with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    refine ⟨show p < w q ∧ q < w.symm p from ⟨hI'.2, hI'.1⟩, ?_⟩
    refine hall _ ?_
    intro i j hij
    have hij' : j < w i ∧ i < w.symm j := hij
    have hmem : toLex (i, w.symm j) ∈ OMA.S_arxiv_2611_19371.inversions w :=
      show i < w.symm j ∧ w (w.symm j) < w i by
        rw [Equiv.apply_symm_apply]; exact ⟨hij'.2, hij'.1⟩
    rw [hle]
    rcases (hle _ _ _ _).mp (ub hmem) with h | ⟨h, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases h2.eq_or_lt with h3 | h3
      · exact (w.symm.injective h3).le
      · have := hK hrow' _ _ (h ▸ hij'.2) h3
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
        exact this.le
