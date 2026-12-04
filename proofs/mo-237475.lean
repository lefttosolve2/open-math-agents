import OMAStatements.S_mo_237475
import Mathlib

open OMA.S_mo_237475

theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
  refine ⟨fun a b c => ?_, fun q a b => ?_, fun a b => ?_, fun a b c => ?_, ?_, fun a b c => ?_,
    fun q a b => ?_, fun a b => ?_, fun a b c => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_,
    fun a => ?_, fun a ⟨h1, h2⟩ => ?_, fun a => ?_, fun a => ?_⟩
  · ext i; fin_cases i <;> simp [bracket] <;> ring
  · ext i; fin_cases i <;> simp [bracket] <;> ring
  · ext i; fin_cases i <;> simp [bracket] <;> ring
  · ext i; fin_cases i <;> simp [bracket]
  · refine ⟨Pi.single 0 1, Pi.single 1 1, fun h => ?_⟩
    have := congrFun h 2
    simp [bracket] at this
  · simp [pairing]; ring
  · simp [pairing]; ring
  · simp [pairing]; ring
  · simp [pairing, bracket]; ring
  · obtain ⟨a3, a4, a5⟩ := ha; obtain ⟨b3, b4, b5⟩ := hb
    simp [Left, bracket, a3, a4, a5, b3, b4, b5]
  · obtain ⟨a0, a1, a2⟩ := ha; obtain ⟨b0, b1, b2⟩ := hb
    simp [Right, bracket, a0, a1, a2, b0, b1, b2]
  · refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5], by simp [Left], by simp [Right], ?_⟩
    ext i; fin_cases i <;> simp
  · obtain ⟨h3, h4, h5⟩ := h1; obtain ⟨h0, h1', h2'⟩ := h2
    ext i; fin_cases i <;> simp [*]
  · constructor
    · intro h
      have e3 := h ![1, 0, 0, 0, 0, 0] (by simp [Left])
      have e4 := h ![0, 1, 0, 0, 0, 0] (by simp [Left])
      have e5 := h ![0, 0, 1, 0, 0, 0] (by simp [Left])
      simp [pairing] at e3 e4 e5
      exact ⟨e3, e4, e5⟩
    · rintro ⟨h3, h4, h5⟩ b ⟨b3, b4, b5⟩
      simp [pairing, h3, h4, h5, b3, b4, b5]
  · constructor
    · intro h
      have e0 := h ![0, 0, 0, 1, 0, 0] (by simp [Right])
      have e1 := h ![0, 0, 0, 0, 1, 0] (by simp [Right])
      have e2 := h ![0, 0, 0, 0, 0, 1] (by simp [Right])
      simp [pairing] at e0 e1 e2
      exact ⟨e0, e1, e2⟩
    · rintro ⟨h0, h1, h2⟩ b ⟨b0, b1, b2⟩
      simp [pairing, h0, h1, h2, b0, b1, b2]
