import OMAStatements.S_mo_237475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    ext i
    fin_cases i <;> simp [OMA.S_mo_237475.bracket] <;> ring
  · intro q a b
    ext i
    fin_cases i <;> simp [OMA.S_mo_237475.bracket] <;> ring
  · intro a b
    ext i
    fin_cases i <;> simp [OMA.S_mo_237475.bracket]
  · intro a b c
    ext i
    fin_cases i <;> simp [OMA.S_mo_237475.bracket]
  · refine ⟨![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ?_⟩
    intro h
    have h2 := congrFun h 2
    simp [OMA.S_mo_237475.bracket] at h2
  · intro a b c
    simp only [OMA.S_mo_237475.pairing, Pi.add_apply]
    ring
  · intro q a b
    simp only [OMA.S_mo_237475.pairing, Pi.smul_apply, smul_eq_mul]
    ring
  · intro a b
    simp only [OMA.S_mo_237475.pairing]
    ring
  · intro a b c
    simp [OMA.S_mo_237475.pairing, OMA.S_mo_237475.bracket]
    ring
  · rintro a b ⟨h3, h4, h5⟩ ⟨k3, k4, k5⟩
    simp [OMA.S_mo_237475.Left, OMA.S_mo_237475.bracket, h5, k5]
  · rintro a b ⟨h0, h1, h2⟩ ⟨k0, k1, k2⟩
    simp [OMA.S_mo_237475.Right, OMA.S_mo_237475.bracket, h0, h1, k0, k1]
  · intro a
    refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5], ?_, ?_, ?_⟩
    · simp [OMA.S_mo_237475.Left]
    · simp [OMA.S_mo_237475.Right]
    · ext i
      fin_cases i <;> simp
  · rintro a ⟨⟨h3, h4, h5⟩, ⟨h0, h1, h2⟩⟩
    ext i
    fin_cases i <;> simp [*]
  · intro a
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have h1 := h ![1, 0, 0, 0, 0, 0] (by simp [OMA.S_mo_237475.Left])
        simpa [OMA.S_mo_237475.pairing] using h1
      · have h1 := h ![0, 1, 0, 0, 0, 0] (by simp [OMA.S_mo_237475.Left])
        simpa [OMA.S_mo_237475.pairing] using h1
      · have h1 := h ![0, 0, 1, 0, 0, 0] (by simp [OMA.S_mo_237475.Left])
        simpa [OMA.S_mo_237475.pairing] using h1
    · rintro ⟨h3, h4, h5⟩ b ⟨k3, k4, k5⟩
      simp [OMA.S_mo_237475.pairing, h3, h4, h5, k3, k4, k5]
  · intro a
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have h1 := h ![0, 0, 0, 1, 0, 0] (by simp [OMA.S_mo_237475.Right])
        simpa [OMA.S_mo_237475.pairing] using h1
      · have h1 := h ![0, 0, 0, 0, 1, 0] (by simp [OMA.S_mo_237475.Right])
        simpa [OMA.S_mo_237475.pairing] using h1
      · have h1 := h ![0, 0, 0, 0, 0, 1] (by simp [OMA.S_mo_237475.Right])
        simpa [OMA.S_mo_237475.pairing] using h1
    · rintro ⟨h0, h1, h2⟩ b ⟨k0, k1, k2⟩
      simp [OMA.S_mo_237475.pairing, h0, h1, h2, k0, k1, k2]
