import OMAStatements.S_mo_318806
import Mathlib

/-!
A deterministic jump at time 1 into the state `true`: the transition
matrix from s to t sends every state to `true` when s < 1 ≤ t and is the
identity otherwise. Entries are 0 or 1, rows sum to 1, Chapman-Kolmogorov
holds by a case split on the positions of s, u, t relative to 1, and
t ↦ P 0 t false true is the indicator of [1, ∞), discontinuous at 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  refine ⟨fun s t i j => if ¬ (1:ℝ) ≤ s ∧ 1 ≤ t then (if j = true then 1 else 0)
    else (if i = j then 1 else 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j
    dsimp only
    split_ifs <;> norm_num
  · intro s t _ i
    simp only [Fintype.sum_bool]
    cases i <;> split_ifs <;> simp_all
  · intro t i j
    have h : ¬ (¬ (1:ℝ) ≤ t ∧ 1 ≤ t) := fun h => h.1 h.2
    simp only [h, if_false]
  · intro s u t hsu hut i j
    simp only [Fintype.sum_bool]
    by_cases h1 : (1:ℝ) ≤ s <;> by_cases h2 : (1:ℝ) ≤ u <;> by_cases h3 : (1:ℝ) ≤ t <;>
      cases i <;> cases j <;> simp [h1, h2, h3] <;> linarith
  · intro hc
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hd⟩ := hc (1/2) (by norm_num)
    have hx : dist (1 - δ/2) (1:ℝ) < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h1 : ¬ (1:ℝ) ≤ 1 - δ/2 := fun h => by linarith
    have key := hd hx
    simp [h1, Real.dist_eq] at key
    norm_num at key
