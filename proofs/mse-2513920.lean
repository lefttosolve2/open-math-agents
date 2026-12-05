import OMAStatements.S_mse_2513920
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2513920.main := by
  intro n F hne hd
  classical
  have h1 : (F.biUnion id).card = ∑ s ∈ F, s.card := by
    first | exact Finset.card_biUnion hd | exact Finset.card_biUnion (fun x hx y hy hxy => hd hx hy hxy)
  have h2 : (F.biUnion id).card ≤ n := by simpa using Finset.card_le_univ (F.biUnion id)
  have h3 : F.card ≤ ∑ s ∈ F, s.card := by
    calc F.card = ∑ s ∈ F, 1 := by simp
      _ ≤ ∑ s ∈ F, s.card := Finset.sum_le_sum (fun s hs => Finset.card_pos.mpr (hne s hs))
  omega
