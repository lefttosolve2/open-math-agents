import OMAStatements.S_mo_237475
import Mathlib

/-!
All fifteen items are explicit identities on `Fin 6 → ℚ`: vector identities are checked
componentwise, pairing identities by `ring`, and the isotropy statements by testing against
the standard basis vectors of the relevant summand.
-/

open OMA.S_mo_237475 in
theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    funext i
    fin_cases i <;> simp [bracket] <;> ring
  · intro q a b
    funext i
    fin_cases i <;> simp [bracket] <;> ring
  · intro a b
    funext i
    fin_cases i <;> simp [bracket]
  · intro a b c
    funext i
    fin_cases i <;> simp [bracket]
  · refine ⟨![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], fun h => ?_⟩
    have h2 := congrFun h 2
    simp [bracket] at h2
  · intro a b c
    simp only [pairing, Pi.add_apply]
    ring
  · intro q a b
    simp only [pairing, Pi.smul_apply, smul_eq_mul]
    ring
  · intro a b
    unfold pairing
    ring
  · intro a b c
    simp [pairing, bracket]
    ring
  · intro a b ha hb
    obtain ⟨_, _, a5⟩ := ha
    obtain ⟨_, _, b5⟩ := hb
    show bracket a b 3 = 0 ∧ bracket a b 4 = 0 ∧ bracket a b 5 = 0
    exact ⟨by simp [bracket, a5, b5], by simp [bracket, a5, b5], by simp [bracket]⟩
  · intro a b ha hb
    obtain ⟨a0, _, _⟩ := ha
    obtain ⟨b0, _, _⟩ := hb
    show bracket a b 0 = 0 ∧ bracket a b 1 = 0 ∧ bracket a b 2 = 0
    exact ⟨by simp [bracket], by simp [bracket], by simp [bracket, a0, b0]⟩
  · intro a
    refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5], ?_, ?_, ?_⟩
    · simp [Left]
    · simp [Right]
    · funext i
      fin_cases i <;> simp
  · intro a h
    obtain ⟨⟨h3, h4, h5⟩, ⟨h0, h1, h2⟩⟩ := h
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · intro a
    constructor
    · intro h
      have e3 := h ![1, 0, 0, 0, 0, 0] (by simp [Left])
      have e4 := h ![0, 1, 0, 0, 0, 0] (by simp [Left])
      have e5 := h ![0, 0, 1, 0, 0, 0] (by simp [Left])
      simp [pairing] at e3 e4 e5
      exact (show a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 from ⟨e3, e4, e5⟩)
    · intro ha b hb
      obtain ⟨a3, a4, a5⟩ := ha
      obtain ⟨b3, b4, b5⟩ := hb
      simp [pairing, a3, a4, a5, b3, b4, b5]
  · intro a
    constructor
    · intro h
      have e0 := h ![0, 0, 0, 1, 0, 0] (by simp [Right])
      have e1 := h ![0, 0, 0, 0, 1, 0] (by simp [Right])
      have e2 := h ![0, 0, 0, 0, 0, 1] (by simp [Right])
      simp [pairing] at e0 e1 e2
      exact (show a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 from ⟨e0, e1, e2⟩)
    · intro ha b hb
      obtain ⟨a0, a1, a2⟩ := ha
      obtain ⟨b0, b1, b2⟩ := hb
      simp [pairing, a0, a1, a2, b0, b1, b2]
