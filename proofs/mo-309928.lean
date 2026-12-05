import OMAStatements.S_mo_309928
import Mathlib

open Metric

theorem OMA.solution : type_of% @OMA.S_mo_309928.main := by
  intro X _ _ T _ p ε hε
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y : X => ball y (ε / 2)) fun y _ => ball_mem_nhds y (half_pos hε)
  refine ⟨t.card, fun x => ?_⟩
  choose f hft hfb using fun i : ℕ => by simpa using ht (Set.mem_univ (T^[i * p] x))
  obtain ⟨i, hi, j, hj, hij, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (t.card + 1)) (by simp) fun i _ => hft i
  simp only [Finset.mem_range] at hi hj
  wlog h : i < j generalizing i j
  · exact this j i hij.symm hf.symm hj hi (by omega)
  refine ⟨j - i, i * p, by omega, by omega, by rw [mul_comm]; exact Nat.mul_le_mul_left p (by omega), ?_⟩
  rw [mul_comm p, ← add_mul, Nat.add_sub_cancel' h.le]
  have h1 := hfb i
  have h2 := hfb j
  rw [hf] at h1
  linarith [dist_triangle_right (T^[j * p] x) (T^[i * p] x) (f j)]
