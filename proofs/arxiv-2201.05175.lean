import OMAStatements.S_arxiv_2201_05175
import Mathlib

open OMA.S_arxiv_2201_05175 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175.main := by
  intro σ n j hS hA i
  have a0 := hA i
  have am := hA (i - 1)
  have ap := hA (i + 1)
  rw [sub_add_cancel] at am
  have s0 := hS i
  have sp := hS (i + 1)
  simp only [update, add_sub_cancel_right]
  obtain ⟨a01, a02, a03⟩ := a0
  obtain ⟨am1, am2, am3⟩ := am
  obtain ⟨ap1, ap2, ap3⟩ := ap
  obtain ⟨s01, s02, s03⟩ := s0
  obtain ⟨sp1, sp2, sp3⟩ := sp
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : n i ≤ 1
    · have := a02 h
      have := am3 h
      omega
    · omega
  · by_cases h : n i ≤ 1
    · have := a02 h
      have := am3 h
      omega
    · by_cases h' : n (i + 1) ≤ 1
      · have := ap2 h'
        have := a03 h'
        omega
      · omega
  · rw [← s03, ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    omega
