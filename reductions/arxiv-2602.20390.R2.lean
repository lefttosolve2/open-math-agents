import OMAStatements.S_arxiv_2602_20390
import Mathlib

/-!
Chen, Edelman and Urschel identify the candidate by its degree-61 polynomial.
Separate its isolation and realization from the upper bound. Any strict violation
of the upper bound persists on a rational matrix with unique pivots. On that
countable family the test uses only rational arithmetic and the polynomial sign.
-/

namespace OMA.R_arxiv_2602_20390_R2
open OMA.S_arxiv_2602_20390

def H1 : Prop :=
  ∃ g : ℝ, g ∈ Set.Ioo (4132517078632472854 / 1000000000000000000)
    (4132517078632472855 / 1000000000000000000) ∧ pivotPolynomial g = 0 ∧
    (∀ x ∈ Set.Icc (4 : ℝ) 5, pivotPolynomial x = 0 → x = g) ∧
    ∀ x : ℝ, g < x → x ≤ 5 → 0 < pivotPolynomial x

def H2 : Prop :=
  ∀ (A : Fin 5 → Stage) (r : ℝ), CompletePivoting A → r < growth A →
    ∃ B : Fin 5 → Stage, CompletePivoting B ∧
      (∀ k i j : Fin 5, ∃ q : ℚ, B k i j = q) ∧
      (∀ k i j : Fin 5, k ≤ i → k ≤ j → (i ≠ k ∨ j ≠ k) → |B k i j| < |B k k k|) ∧
      r < growth B

def H3 : Prop :=
  ∃ A : Fin 5 → Stage, CompletePivoting A ∧ growth A ∈ Set.Icc (4 : ℝ) 5 ∧
    pivotPolynomial (growth A) = 0

def H4 : Prop :=
  ∀ B : Fin 5 → Stage, CompletePivoting B →
    (∀ k i j : Fin 5, ∃ q : ℚ, B k i j = q) →
    (∀ k i j : Fin 5, k ≤ i → k ≤ j → (i ≠ k ∨ j ≠ k) → |B k i j| < |B k k k|) →
    (4132517078632472854 / 1000000000000000000 : ℝ) < growth B →
    growth B ≤ 5 ∧ pivotPolynomial (growth B) ≤ 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2602_20390.main := by
  intro h1 h2 h3 h4
  obtain ⟨g,hg,hz,hu,hpos⟩ := h1
  have hg4 : (4 : ℝ) < g := lt_trans (by norm_num) hg.1
  have hg5 : g < (5 : ℝ) := lt_trans hg.2 (by norm_num)
  obtain ⟨A,hA,hbox,hroot⟩ := h3
  refine ⟨g,⟨hg4.le,hg5.le⟩,hz,hu,⟨⟨A,hA,(hu _ hbox hroot).symm⟩,?_⟩⟩
  intro a ha
  obtain ⟨C,hC,rfl⟩ := ha
  by_contra! hc
  obtain ⟨B,hB,hq,hs,hgB⟩ := h2 C g hC hc
  obtain ⟨h5,hneg⟩ := h4 B hB hq hs (hg.1.trans hgB)
  exact (not_lt_of_ge hneg) (hpos _ hgB h5)
end OMA.R_arxiv_2602_20390_R2
