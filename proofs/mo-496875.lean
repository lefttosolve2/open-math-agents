import OMAStatements.S_mo_496875

namespace Mo496875Proof

open OMA.S_mo_496875

private lemma evalLiteral_bounds {V : Type} {v : V → ℝ} (hv : IsValuation v) (l : Literal V) :
    0 ≤ evalLiteral v l ∧ evalLiteral v l ≤ 1 := by
  cases l with
  | pos p => exact hv p
  | neg q =>
    have hq := hv q
    unfold evalLiteral lukNeg
    constructor <;> linarith

private lemma clauseLinearSum_nonneg {V : Type} {v : V → ℝ} (hv : IsValuation v) (c : Clause V) :
    0 ≤ clauseLinearSum v c := by
  induction c with
  | nil => simp [clauseLinearSum]
  | cons l ls ih =>
    have hl : 0 ≤ evalLiteral v l := (evalLiteral_bounds hv l).1
    have hcons : clauseLinearSum v (l :: ls) = evalLiteral v l + clauseLinearSum v ls := by
      simp [clauseLinearSum]
    rw [hcons]
    linarith

private lemma evalClause_eq_min {V : Type} {v : V → ℝ} (hv : IsValuation v) (c : Clause V) :
    evalClause v c = min 1 (clauseLinearSum v c) := by
  induction c with
  | nil =>
    simp [evalClause, clauseLinearSum, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
  | cons l ls ih =>
    have hl : 0 ≤ evalLiteral v l := (evalLiteral_bounds hv l).1
    have h1 : evalClause v (l :: ls) = lukOplus (evalLiteral v l) (evalClause v ls) := rfl
    have h2 : clauseLinearSum v (l :: ls) = evalLiteral v l + clauseLinearSum v ls := by
      simp [clauseLinearSum]
    rw [h1, h2, ih]
    unfold lukOplus
    by_cases h : clauseLinearSum v ls ≤ 1
    · rw [min_eq_right h]
    · push_neg at h
      rw [min_eq_left (le_of_lt h), min_eq_left (by linarith), min_eq_left (by linarith)]

private lemma evalClause_bounds {V : Type} {v : V → ℝ} (hv : IsValuation v) (c : Clause V) :
    0 ≤ evalClause v c ∧ evalClause v c ≤ 1 := by
  rw [evalClause_eq_min hv c]
  exact ⟨le_min zero_le_one (clauseLinearSum_nonneg hv c), min_le_left 1 _⟩

private lemma evalConj_eq_max {V : Type} :
    ∀ {r : ℕ} {v : V → ℝ} (_hv : IsValuation v) (cs : Fin r → Clause V),
      evalConj v cs = max 0 ((∑ j : Fin r, evalClause v (cs j)) - ((r : ℝ) - 1))
  | 0, v, _, cs => by
    simp only [evalConj, Fin.sum_univ_zero, Nat.cast_zero]
    norm_num
  | r + 1, v, hv, cs => by
    have ha : evalClause v (cs 0) ≤ 1 := (evalClause_bounds hv (cs 0)).2
    have ih := evalConj_eq_max hv (fun i : Fin r => cs i.succ)
    rw [evalConj, ih, Fin.sum_univ_succ, Nat.cast_add, Nat.cast_one]
    unfold lukOdot
    by_cases hS : 0 ≤ (∑ i : Fin r, evalClause v (cs i.succ)) - ((r : ℝ) - 1)
    · rw [max_eq_right hS]
      congr 1
      ring
    · push_neg at hS
      rw [max_eq_left (le_of_lt hS), max_eq_left (by linarith), max_eq_left (by linarith)]

end Mo496875Proof

open OMA.S_mo_496875 in
theorem OMA.solution : type_of% @OMA.S_mo_496875.main := by
  intro V r cs
  constructor
  · rintro ⟨v, hv, hpos⟩
    refine ⟨v, fun j => evalClause v (cs j), hv,
      fun j => Mo496875Proof.evalClause_bounds hv (cs j), ?_, ?_⟩
    · intro j
      dsimp only
      rw [Mo496875Proof.evalClause_eq_min hv (cs j)]
      exact min_le_right 1 (clauseLinearSum v (cs j))
    · dsimp only
      rw [Mo496875Proof.evalConj_eq_max hv cs] at hpos
      by_contra hle
      push_neg at hle
      rw [max_eq_left hle] at hpos
      exact lt_irrefl 0 hpos
  · rintro ⟨x, y, hx, hy, hlin, hsum⟩
    refine ⟨x, hx, ?_⟩
    rw [Mo496875Proof.evalConj_eq_max hx cs]
    have hle : ∀ j : Fin r, y j ≤ evalClause x (cs j) := by
      intro j
      rw [Mo496875Proof.evalClause_eq_min hx (cs j)]
      exact le_min (hy j).2 (hlin j)
    have hsum_le : ∑ j : Fin r, y j ≤ ∑ j : Fin r, evalClause x (cs j) :=
      Finset.sum_le_sum (fun j _ => hle j)
    have hgt : 0 < (∑ j : Fin r, evalClause x (cs j)) - ((r : ℝ) - 1) := by
      linarith
    exact lt_of_lt_of_le hgt (le_max_right 0 _)
