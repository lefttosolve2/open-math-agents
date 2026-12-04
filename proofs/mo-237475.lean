import OMAStatements.S_mo_237475
import Mathlib

open OMA.S_mo_237475 in
theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; ext i; fin_cases i <;> simp [bracket] <;> ring
  · intro q a b; ext i; fin_cases i <;> simp [bracket] <;> ring
  · intro a b; ext i; fin_cases i <;> simp [bracket] <;> ring
  · intro a b c; ext i; fin_cases i <;> simp [bracket]
  · refine ⟨Pi.single 0 1, Pi.single 1 1, ?_⟩
    intro h
    have := congrFun h 2
    simp [bracket] at this
  · intro a b c; simp [pairing]; ring
  · intro q a b; simp [pairing]; ring
  · intro a b; simp [pairing]; ring
  · intro a b c; simp [pairing, bracket]; ring
  · intro a b ha hb
    obtain ⟨ha3, ha4, ha5⟩ := ha
    obtain ⟨hb3, hb4, hb5⟩ := hb
    refine ⟨?_, ?_, ?_⟩ <;> simp [bracket, ha3, ha4, ha5, hb3, hb4, hb5]
  · intro a b ha hb
    obtain ⟨ha3, ha4, ha5⟩ := ha
    obtain ⟨hb3, hb4, hb5⟩ := hb
    refine ⟨?_, ?_, ?_⟩ <;> simp [bracket, ha3, ha4, ha5, hb3, hb4, hb5]
  · intro a
    refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5], ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;> simp
    · refine ⟨?_, ?_, ?_⟩ <;> simp
    · ext i; fin_cases i <;> simp
  · intro a ⟨⟨h3, h4, h5⟩, ⟨h0, h1, h2⟩⟩
    ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
  · intro a
    constructor
    · intro h
      have e0 := h ![1, 0, 0, 0, 0, 0] ⟨by simp, by simp, by simp⟩
      have e1 := h ![0, 1, 0, 0, 0, 0] ⟨by simp, by simp, by simp⟩
      have e2 := h ![0, 0, 1, 0, 0, 0] ⟨by simp, by simp, by simp⟩
      simp [pairing] at e0 e1 e2
      exact ⟨e0, e1, e2⟩
    · intro ⟨h3, h4, h5⟩ b ⟨hb3, hb4, hb5⟩
      simp [pairing, h3, h4, h5, hb3, hb4, hb5]
  · intro a
    constructor
    · intro h
      have e0 := h ![0, 0, 0, 1, 0, 0] ⟨by simp, by simp, by simp⟩
      have e1 := h ![0, 0, 0, 0, 1, 0] ⟨by simp, by simp, by simp⟩
      have e2 := h ![0, 0, 0, 0, 0, 1] ⟨by simp, by simp, by simp⟩
      simp [pairing] at e0 e1 e2
      exact ⟨e0, e1, e2⟩
    · intro ⟨h0, h1, h2⟩ b ⟨hb0, hb1, hb2⟩
      simp [pairing, h0, h1, h2, hb0, hb1, hb2]
