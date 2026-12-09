import OMAStatements.S_mo_369652
import Mathlib

-- Problem: mo-369652
-- Upstream: https://mathoverflow.net/questions/369652
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux369652
open OMA.S_mo_369652

theorem adj_iff (u v : ℤ × ℤ) : tilingGraph.Adj u v ↔ v ∈ neighbors u := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  simp only [tilingGraph, upwardEdge, neighbors]
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega

theorem edist_two (r v : ℤ × ℤ) (hv : v ∈ (neighbors r).biUnion neighbors) :
    tilingGraph.edist r v = 2 ↔ (v ≠ r ∧ v ∉ neighbors r) := by
  obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.1 hv
  have h1 : tilingGraph.Adj r w := (adj_iff r w).2 hw
  have h2 : tilingGraph.Adj w v := (adj_iff w v).2 hvw
  have hle : tilingGraph.edist r v ≤ 2 := by
    have := SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
    simpa using this
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl; simp at h
    · intro hm
      have := SimpleGraph.edist_eq_one_iff_adj.2 ((adj_iff r v).2 hm)
      rw [h] at this; exact absurd this (by decide)
  · rintro ⟨hne, hnm⟩
    have h0 : tilingGraph.edist r v ≠ 0 := by
      rw [Ne, SimpleGraph.edist_eq_zero_iff]; exact fun e => hne e.symm
    have h1' : tilingGraph.edist r v ≠ 1 := by
      rw [Ne, SimpleGraph.edist_eq_one_iff_adj, adj_iff]; exact hnm
    have hfin : tilingGraph.edist r v ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hfin
    rw [← hn] at hle h0 h1' ⊢
    have : n ≤ 2 := by exact_mod_cast hle
    interval_cases n
    · exact absurd rfl h0
    · exact absurd rfl h1'
    · rfl

end OMA.Aux369652

open OMA.Aux369652 OMA.S_mo_369652 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369652.main) := by
  intro h
  have h0 := h (0, 0)
  have hval : proposedDistanceTwo 5 1 faceSizes = 12 := by
    simp [proposedDistanceTwo, faceSizes, Fin.sum_univ_five]
  have hshell : secondShell (0, 0) = ((neighbors (0, 0)).biUnion neighbors).filter
      (fun v => v ≠ (0, 0) ∧ v ∉ neighbors (0, 0)) := by
    unfold secondShell
    exact Finset.filter_congr (fun v hv => edist_two (0, 0) v hv)
  have hcard : (((neighbors (0, 0)).biUnion neighbors).filter
      (fun v => v ≠ ((0 : ℤ), (0 : ℤ)) ∧ v ∉ neighbors (0, 0))).card = 10 := by
    decide +kernel
  rw [hshell, hcard, hval] at h0
  norm_num at h0
