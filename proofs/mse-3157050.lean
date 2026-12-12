import OMAStatements.S_mse_3157050
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3157050.main := by
  intro x α hx hα hS
  obtain ⟨S, hS⟩ := hS
  obtain ⟨B, hB⟩ := hx
  have hmono : Monotone (fun n => x n - ∑ k ∈ Finset.range n, α k) := by
    refine monotone_nat_of_le_succ (fun n => ?_)
    simp only [Finset.sum_range_succ]
    linarith [hα n]
  have hbb : BddBelow (Set.range (fun n => ∑ k ∈ Finset.range n, α k)) := by
    first
      | exact hS.bddBelow_range
      | exact (hS.cauchySeq.isBounded_range).bddBelow
  obtain ⟨m, hm⟩ := hbb
  have hbdd : BddAbove (Set.range (fun n => x n - ∑ k ∈ Finset.range n, α k)) := by
    refine ⟨B - m, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : x n ≤ B := hB ⟨n, rfl⟩
    have h2 : m ≤ ∑ k ∈ Finset.range n, α k := hm ⟨n, rfl⟩
    show x n - ∑ k ∈ Finset.range n, α k ≤ B - m
    linarith
  have hy := tendsto_atTop_ciSup hmono hbdd
  refine ⟨_, (hy.add hS).congr (fun n => ?_)⟩
  simp
