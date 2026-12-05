import OMAStatements.S_arxiv_2611_19371
import Mathlib

-- Problem: Bumpless pipe dreams for involutions and shifted plane partitions
-- Upstream: formal-conjectures statements/arxiv-2611.19371.lean:0 (declaration OMA.S_arxiv_2611_19371.main)
-- Credit: @jerry102039 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2611_19371

/-!
Lemma 2.14 of Marberg, Morales and Yu (arXiv:2611.19371): the lexicographically greatest
cell of the Rothe diagram of `w` corresponds to the lexicographically greatest inversion
of `w`. The pointwise bijection `(i, j) ↦ (i, w.symm j)` between the Rothe diagram and the
inversion set preserves first coordinates, and above the largest first coordinate the
permutation is strictly increasing, so the bijection carries the lex-greatest element to
the lex-greatest element.
-/

/-- Above the largest first coordinate of the inversion set, the permutation is strictly
increasing: otherwise such a pair would be an inversion with a larger first coordinate. -/
lemma arxiv2611_incrAbove {n : ℕ} (w : Equiv.Perm (Fin n)) (q : Fin n)
    (hmax : ∀ (i j : Fin n), i < j → w j < w i → i ≤ q) :
    ∀ {k₁ k₂ : Fin n}, q < k₁ → k₁ < k₂ → w k₁ < w k₂ := by
  intro k₁ k₂ hq h
  by_contra hnot
  have hle : w k₂ ≤ w k₁ := le_of_not_gt hnot
  have hne : w k₂ ≠ w k₁ := by
    intro heq
    have := w.injective heq
    omega
  have hlt : w k₂ < w k₁ := lt_of_le_of_ne hle hne
  have := hmax k₁ k₂ h hlt
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  -- componentwise membership characterizations
  have mem_rothe {i j : Fin n} : toLex (i, j) ∈ rothe w ↔ j < w i ∧ i < w.symm j := by
    simp [rothe]
  have mem_inv {i j : Fin n} : toLex (i, j) ∈ inversions w ↔ i < j ∧ w j < w i := by
    simp [inversions]
  have le_toLex {i j q' p' : Fin n} :
      toLex (i, j) ≤ toLex (q', p') ↔ i < q' ∨ (i = q' ∧ j ≤ p') :=
    Prod.Lex.toLex_le_toLex
  simp only [IsGreatest]
  constructor
  · -- forward direction: greatest Rothe cell (q,p)  ↦  greatest inversion (q, w.symm p)
    rintro ⟨hmem, hmax⟩
    have hmax' : ∀ (x : Fin n ×ₗ Fin n), x ∈ rothe w → x ≤ toLex (q, p) := hmax
    have hqp : p < w q ∧ q < w.symm p := (mem_rothe (i := q) (j := p)).mp hmem
    -- q is the largest first coordinate of the inversion set
    have qmax_inv : ∀ (i j : Fin n), toLex (i, j) ∈ inversions w → i ≤ q := by
      intro i j hij
      have hro : toLex (i, w j) ∈ rothe w := by
        rw [mem_rothe]
        have := (mem_inv (i := i) (j := j)).mp hij
        exact ⟨this.2, by rw [w.symm_apply_apply]; exact this.1⟩
      have := hmax' _ hro
      rw [le_toLex] at this
      omega
    have qmax_comp : ∀ (i j : Fin n), i < j → w j < w i → i ≤ q :=
      fun i j hij hwj => qmax_inv i j ((mem_inv (i := i) (j := j)).mpr ⟨hij, hwj⟩)
    constructor
    · -- membership on the inversion side
      rw [mem_inv]
      exact ⟨hqp.2, by rw [w.apply_symm_apply]; exact hqp.1⟩
    · -- maximality on the inversion side
      intro y hy
      have hgoal : ∀ (i j : Fin n), toLex (i, j) ∈ inversions w →
          toLex (i, j) ≤ toLex (q, w.symm p) := by
        intro i j hij
        have := (mem_inv (i := i) (j := j)).mp hij
        -- (i, w j) ∈ rothe, so it is ≤lex (q, p)
        have hro : toLex (i, w j) ∈ rothe w := by
          rw [mem_rothe]
          exact ⟨this.2, by rw [w.symm_apply_apply]; exact this.1⟩
        have hle := hmax' _ hro
        rw [le_toLex] at hle
        rw [le_toLex]
        rcases hle with hi | hi
        · exact Or.inl hi
        · -- i = q and w j ≤ p; show j ≤ w.symm p
          refine Or.inr ⟨hi.1, ?_⟩
          have hwj : w j ≤ p := hi.2
          by_contra hnot
          push_neg at hnot
          have hB : w (w.symm p) < w j :=
            arxiv2611_incrAbove w q qmax_comp hqp.2 hnot
          have : p < w j := by rwa [w.apply_symm_apply] at hB
          omega
      exact hgoal (ofLex y).1 (ofLex y).2 (by simpa using hy)
  · -- backward direction: greatest inversion (q, w.symm p)  ↦  greatest Rothe cell (q,p)
    rintro ⟨hmem, hmax⟩
    have hmax' : ∀ (x : Fin n ×ₗ Fin n), x ∈ inversions w → x ≤ toLex (q, w.symm p) := hmax
    have hqp : q < w.symm p ∧ p < w q := by
      have := (mem_inv (i := q) (j := w.symm p)).mp hmem
      exact ⟨this.1, by rw [w.apply_symm_apply] at this; exact this.2⟩
    -- q is the largest first coordinate of the inversion set
    have qmax_inv : ∀ (i j : Fin n), toLex (i, j) ∈ inversions w → i ≤ q := by
      intro i j hij
      have := hmax' _ hij
      rw [le_toLex] at this
      omega
    have qmax_comp : ∀ (i j : Fin n), i < j → w j < w i → i ≤ q :=
      fun i j hij hwj => qmax_inv i j ((mem_inv (i := i) (j := j)).mpr ⟨hij, hwj⟩)
    constructor
    · -- membership on the Rothe side
      rw [mem_rothe]
      exact ⟨hqp.2, hqp.1⟩
    · -- maximality on the Rothe side
      intro y hy
      have hgoal : ∀ (i j : Fin n), toLex (i, j) ∈ rothe w →
          toLex (i, j) ≤ toLex (q, p) := by
        intro i j hij
        have := (mem_rothe (i := i) (j := j)).mp hij
        -- (i, w.symm j) ∈ inversions, so it is ≤lex (q, w.symm p)
        have hin : toLex (i, w.symm j) ∈ inversions w := by
          rw [mem_inv]
          exact ⟨this.2, by rw [w.apply_symm_apply]; exact this.1⟩
        have hle := hmax' _ hin
        rw [le_toLex] at hle
        rw [le_toLex]
        rcases hle with hi | hi
        · exact Or.inl hi
        · -- i = q and w.symm j ≤ w.symm p; show j ≤ p using monotonicity above q
          refine Or.inr ⟨hi.1, ?_⟩
          have hk : q < w.symm j := by rw [← hi.1]; exact this.2
          have hkl : w.symm j ≤ w.symm p := hi.2
          have hB : w (w.symm j) ≤ w (w.symm p) := by
            rcases eq_or_lt_of_le hkl with h | h
            · exact le_of_eq (congrArg w h)
            · exact le_of_lt (arxiv2611_incrAbove w q qmax_comp hk h)
          rwa [w.apply_symm_apply, w.apply_symm_apply] at hB
      exact hgoal (ofLex y).1 (ofLex y).2 (by simpa using hy)