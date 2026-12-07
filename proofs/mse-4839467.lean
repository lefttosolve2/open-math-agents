import OMAStatements.S_mse_4839467
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4839467.main := by
  intro a L hz h
  by_contra hL
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually (eventually_ne_nhds hL))
  obtain ⟨n, hn, h0⟩ := hz N
  exact hN n hn h0
