import OMAStatements.S_arxiv_2107_09775
import Mathlib

lemma oma2107_step {E : Type*} [SeminormedAddCommGroup E] (A : E → E) (S : Set E)
    (hS : Set.MapsTo A S S) (lam : ℝ)
    (flare : ∀ x ∈ S, lam * ‖A x‖ ≤ max ‖A (A x)‖ ‖x‖) (y : E) (hy : y ∈ S) (j : ℕ) :
    lam * ‖A^[j + 1] y‖ ≤ max ‖A^[j + 2] y‖ ‖A^[j] y‖ := by
  have hf := flare (A^[j] y) (hS.iterate j hy)
  rw [← Function.iterate_succ_apply' A j y, ← Function.iterate_succ_apply' A (j + 1) y] at hf
  exact hf

lemma oma2107_inc {E : Type*} [SeminormedAddCommGroup E] (A : E → E) (S : Set E)
    (hS : Set.MapsTo A S S) (lam : ℝ) (hlam : 1 < lam)
    (flare : ∀ x ∈ S, lam * ‖A x‖ ≤ max ‖A (A x)‖ ‖x‖) (y : E) (hy : y ∈ S)
    (h0 : lam * ‖y‖ ≤ ‖A y‖) :
    ∀ j : ℕ, lam * ‖A^[j] y‖ ≤ ‖A^[j + 1] y‖ ∧ lam ^ j * ‖y‖ ≤ ‖A^[j] y‖ := by
  intro j
  induction j with
  | zero => exact ⟨by simpa using h0, by simp⟩
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hn0 := norm_nonneg (A^[j] y)
    have hn1 := norm_nonneg (A^[j + 1] y)
    have hn2 := norm_nonneg (A^[j + 2] y)
    refine ⟨?_, ?_⟩
    · rcases le_max_iff.1 (oma2107_step A S hS lam flare y hy j) with h | h
      · exact h
      · have : ‖A^[j + 1] y‖ ≤ 0 := by nlinarith
        nlinarith
    · rw [pow_succ]
      nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_09775.main := by
  intro E _ A S hS lam hlam flare x hx
  have hdec : ∀ i : ℕ, lam * ‖A^[i + 1] x‖ ≤ ‖A^[i] x‖ →
      lam ^ (i + 1) * ‖A^[i + 1] x‖ ≤ ‖x‖ := by
    intro i
    induction i with
    | zero => intro h; simpa using h
    | succ i ih =>
      intro h
      have hn0 := norm_nonneg (A^[i] x)
      have hn1 := norm_nonneg (A^[i + 1] x)
      have hn2 := norm_nonneg (A^[i + 2] x)
      have hlp : 0 < lam ^ (i + 1) := by positivity
      rcases le_max_iff.1 (oma2107_step A S hS lam flare x hx i) with h' | h'
      · have : ‖A^[i + 2] x‖ ≤ 0 := by nlinarith
        have h2 : ‖A^[i + 2] x‖ = 0 := le_antisymm this hn2
        rw [h2, mul_zero]
        exact norm_nonneg _
      · have := ih h'
        rw [pow_succ]
        nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro j hj h
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h
    exact hdec i h
  · intro j _ h
    exact (oma2107_inc A S hS lam hlam flare x hx h j).2
  · intro n hn
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    by_cases hc : lam * ‖A^[i + 1] x‖ ≤ ‖A^[i] x‖
    · exact (hdec i hc).trans (le_max_right _ _)
    · push_neg at hc
      have hup : lam * ‖A^[i + 1] x‖ ≤ ‖A^[i + 2] x‖ := by
        rcases le_max_iff.1 (oma2107_step A S hS lam flare x hx i) with h' | h'
        · exact h'
        · exact absurd h' (not_le.2 hc)
      have hy : A^[i + 1] x ∈ S := hS.iterate (i + 1) hx
      have h0 : lam * ‖A^[i + 1] x‖ ≤ ‖A (A^[i + 1] x)‖ := by
        rw [← Function.iterate_succ_apply' A (i + 1) x]
        exact hup
      have := (oma2107_inc A S hS lam hlam flare _ hy h0 (i + 1)).2
      rw [← Function.iterate_add_apply, show i + 1 + (i + 1) = 2 * (i + 1) by ring] at this
      exact this.trans (le_max_left _ _)
