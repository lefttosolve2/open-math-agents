import OMAStatements.S_arxiv_2611_10311
import Mathlib

/-!
# arxiv-2611.10311: monotonicity of a family of Collatz-type maps

AI-assisted (Claude). Credit @timlantin.

Source: https://arxiv.org/abs/2611.10311, Lemma 2.2 (Oleg Vasilyev).

Proof sketch.
* `run` is monotone in the set: induction on `m`; if `m + 1 ∈ S` then also `m + 1 ∈ S'`,
  and otherwise the left side is `0`.
* `oddStep`: both sides share the factor `(3 x + 1) / 2 ^ (m + 1)`, and
  `3 ^ run S m ≤ 3 ^ run S' m`.
* `step`: case on the valuation `v`. The only case where the two branches differ is
  `v ∉ S`, `v ∈ S'`, `v ≠ 0`, where `x / 2 ^ v ≤ x / 2 ≤ 3 x / 2`.
-/

open OMA.S_arxiv_2611_10311 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_10311.main := by
  intro S S' hSS
  have hrun : ∀ m, run S m ≤ run S' m := by
    intro m
    induction m with
    | zero => simp [run]
    | succ m ih =>
      simp only [run]
      by_cases h : m + 1 ∈ S
      · rw [if_pos h, if_pos (hSS h)]
        omega
      · rw [if_neg h]
        exact Nat.zero_le _
  refine ⟨hrun, ?_, ?_⟩
  · intro x _ _
    simp only [oddStep]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hrun _))
  · intro x _
    simp only [step]
    by_cases h0 : valuation x = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      by_cases hS : valuation x ∈ S
      · rw [if_pos hS, if_pos (hSS hS)]
      · rw [if_neg hS]
        by_cases hS' : valuation x ∈ S'
        · rw [if_pos hS']
          unfold oddPart
          calc x / 2 ^ valuation x ≤ x / 2 :=
                Nat.div_le_div_left (Nat.le_self_pow h0 2) (by norm_num)
            _ ≤ 3 * x / 2 := Nat.div_le_div_right (by omega)
        · rw [if_neg hS']
