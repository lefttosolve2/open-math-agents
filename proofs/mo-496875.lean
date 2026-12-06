import OMAStatements.S_mo_496875
import Mathlib

namespace OMA.S_mo_496875

lemma lit_bounds {V : Type} {v : V → ℝ} (hv : IsValuation v) (l : Literal V) :
    0 ≤ evalLiteral v l ∧ evalLiteral v l ≤ 1 := by
  cases l with
  | pos p => exact hv p
  | neg q => simp only [evalLiteral, lukNeg]; constructor <;> linarith [hv q]

lemma sum_nonneg' {V : Type} {v : V → ℝ} (hv : IsValuation v) (c : Clause V) :
    0 ≤ clauseLinearSum v c := by
  induction c with
  | nil => simp [clauseLinearSum]
  | cons l c ih =>
    simp only [clauseLinearSum, List.map_cons, List.sum_cons] at ih ⊢
    linarith [(lit_bounds hv l).1]

lemma clause_eq {V : Type} {v : V → ℝ} (hv : IsValuation v) (c : Clause V) :
    evalClause v c = min 1 (clauseLinearSum v c) := by
  induction c with
  | nil => simp [evalClause, clauseLinearSum]
  | cons l c ih =>
    have h1 := (lit_bounds hv l).1
    have h2 := sum_nonneg' hv c
    simp only [evalClause, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [lukOplus, clauseLinearSum, List.map_cons, List.sum_cons]
    simp only [clauseLinearSum] at h2
    rcases le_total 1 (List.map (evalLiteral v) c).sum with h | h
    · rw [min_eq_left h, min_eq_left (by linarith), min_eq_left (by linarith)]
    · rw [min_eq_right h]

lemma clause_bounds {V : Type} {v : V → ℝ} (hv : IsValuation v) (c : Clause V) :
    0 ≤ evalClause v c ∧ evalClause v c ≤ 1 := by
  rw [clause_eq hv]
  exact ⟨le_min zero_le_one (sum_nonneg' hv c), min_le_left _ _⟩

lemma conj_eq {V : Type} {v : V → ℝ} (hv : IsValuation v) :
    ∀ {r : ℕ} (cs : Fin r → Clause V),
      evalConj v cs = max 0 ((∑ j, evalClause v (cs j)) - ((r : ℝ) - 1)) := by
  intro r
  induction r with
  | zero => intro cs; simp [evalConj]
  | succ r ih =>
    intro cs
    rw [evalConj, ih, Fin.sum_univ_succ]
    have hb := clause_bounds hv (cs 0)
    simp only [lukOdot]
    push_cast
    rcases le_total ((∑ j : Fin r, evalClause v (cs j.succ)) - ((r : ℝ) - 1)) 0 with h | h
    · rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [max_eq_right h]; congr 1; ring

end OMA.S_mo_496875

open OMA.S_mo_496875 in
theorem OMA.solution : type_of% @OMA.S_mo_496875.main := by
  intro V r cs
  constructor
  · rintro ⟨v, hv, hpos⟩
    rw [conj_eq hv] at hpos
    refine ⟨v, fun j => evalClause v (cs j), hv, fun j => clause_bounds hv (cs j),
      fun j => ?_, ?_⟩
    · show evalClause v (cs j) ≤ _
      rw [clause_eq hv]; exact min_le_right _ _
    · by_contra h
      push_neg at h
      rw [max_eq_left h] at hpos
      exact lt_irrefl _ hpos
  · rintro ⟨x, y, hx, hy, hyx, hsum⟩
    refine ⟨x, hx, ?_⟩
    rw [conj_eq hx]
    have : ∑ j, y j ≤ ∑ j, evalClause x (cs j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [clause_eq hx]
      exact le_min (hy j).2 (hyx j)
    exact lt_max_of_lt_right (by linarith)

