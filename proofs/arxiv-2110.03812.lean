import OMAStatements.S_arxiv_2110_03812
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Complementarity spectrum does not determine a digraph

We exhibit two nonisomorphic loopless digraphs on two vertices -- the empty digraph
and the digraph with a single directed edge `0 -> 1` -- and show that both have
complementarity spectrum `{0}`.
-/

open OMA.S_arxiv_2110_03812

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_03812.main := by
  let D : Digraph 2 := fun _ _ => false
  let E : Digraph 2 := fun i j => i == 0 && j == 1
  refine ⟨2, D, E, ?_, ?_, ?_, ?_⟩
  · intro i
    rfl
  · intro i
    fin_cases i <;> rfl
  · rintro ⟨e, he⟩
    have h := he (e.symm 0) (e.symm 1)
    simp [D, E] at h
  · ext lam
    constructor
    · rintro ⟨x, hx0, hxnn, hslack, horth⟩
      have hlam : lam = 0 := by
        simp only [rowSlack, D, Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte,
          add_zero, zero_sub] at horth
        have hsum : lam * (x 0 ^ 2 + x 1 ^ 2) = 0 := by
          linear_combination -horth
        have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
          by_contra hle
          have h0 : x 0 = 0 := by nlinarith
          have h1 : x 1 = 0 := by nlinarith
          apply hx0
          funext i
          fin_cases i <;> assumption
        rcases mul_eq_zero.mp hsum with rfl | hsq
        · rfl
        · linarith
      subst hlam
      refine ⟨fun i => if i = 1 then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro h
        have h1 := congr_fun h 1
        norm_num at h1
      · intro i
        fin_cases i <;> norm_num
      · intro i
        fin_cases i <;> simp [rowSlack, E]
      · simp [rowSlack, E, Fin.sum_univ_two]
    · rintro ⟨x, hx0, hxnn, hslack, horth⟩
      have hlam : lam = 0 := by
        have hs0 := hslack 0
        have hs1 := hslack 1
        have hx0nn := hxnn 0
        have hx1nn := hxnn 1
        simp only [rowSlack, E, Fin.sum_univ_two] at hs0 hs1 horth
        norm_num at hs0 hs1 horth
        have ht0 : 0 ≤ x 0 * (x 1 - lam * x 0) := mul_nonneg hx0nn (sub_nonneg.mpr hs0)
        have ht1 : 0 ≤ x 1 * -(lam * x 1) := mul_nonneg hx1nn (neg_nonneg.mpr hs1)
        have h00 : x 0 * (x 1 - lam * x 0) = 0 := by linarith
        have h11 : x 1 * -(lam * x 1) = 0 := by linarith
        by_cases h1 : x 1 = 0
        · have h0 : x 0 ≠ 0 := by
            intro h0
            apply hx0
            funext i
            fin_cases i <;> assumption
          have hmul : lam * (x 0 * x 0) = 0 := by
            rw [h1] at h00
            linear_combination -h00
          rcases mul_eq_zero.mp hmul with rfl | hsq
          · rfl
          · exact absurd hsq (mul_ne_zero h0 h0)
        · have hmul : lam * (x 1 * x 1) = 0 := by
            linear_combination -h11
          rcases mul_eq_zero.mp hmul with rfl | hsq
          · rfl
          · exact absurd hsq (mul_ne_zero h1 h1)
      subst hlam
      refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro h
        have h0 := congr_fun h 0
        norm_num at h0
      · intro i
        fin_cases i <;> norm_num
      · intro i
        fin_cases i <;> simp [rowSlack, D]
      · simp [rowSlack, D]
