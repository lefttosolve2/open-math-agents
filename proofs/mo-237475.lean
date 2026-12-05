import OMAStatements.S_mo_237475

-- Proof against a statement another account has sent (pull request 151771); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237475.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
  open OMA.S_mo_237475 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; funext i; fin_cases i <;> simp [bracket] <;> ring
  · intro q a b; funext i; fin_cases i <;> simp [bracket] <;> ring
  · intro a b; funext i; fin_cases i <;> simp [bracket] <;> ring
  · intro a b c; funext i; fin_cases i <;> simp [bracket]
  · refine ⟨Pi.single 0 1, Pi.single 1 1, ?_⟩
    intro h
    have := congrFun h 2
    simp [bracket] at this
  · intro a b c; simp [pairing]; ring
  · intro q a b; simp [pairing]; ring
  · intro a b; simp [pairing]; ring
  · intro a b c; simp [pairing, bracket]; ring
  · intro a b ha hb; obtain ⟨h3, h4, h5⟩ := ha; obtain ⟨g3, g4, g5⟩ := hb
    simp [Left, bracket, h5, g5]
  · intro a b ha hb; obtain ⟨h3, h4, h5⟩ := ha; obtain ⟨g3, g4, g5⟩ := hb
    simp [Right, bracket, h3, h4, g3, g4]
  · intro a
    refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5], ?_, ?_, ?_⟩
    · simp [Left]
    · simp [Right]
    · funext i; fin_cases i <;> simp
  · intro a h; obtain ⟨⟨h3, h4, h5⟩, ⟨h0, h1, h2⟩⟩ := h
    funext i; fin_cases i <;> simp [*]
  · intro a
    constructor
    · intro h
      have e0 := h (Pi.single 0 1) (by simp [Left])
      have e1 := h (Pi.single 1 1) (by simp [Left])
      have e2 := h (Pi.single 2 1) (by simp [Left])
      simp [pairing] at e0 e1 e2
      exact ⟨e0, e1, e2⟩
    · intro ha b hb
      obtain ⟨h3, h4, h5⟩ := ha
      obtain ⟨g3, g4, g5⟩ := hb
      simp [pairing, h3, h4, h5, g3, g4, g5]
  · intro a
    constructor
    · intro h
      have e0 := h (Pi.single 3 1) (by simp [Right])
      have e1 := h (Pi.single 4 1) (by simp [Right])
      have e2 := h (Pi.single 5 1) (by simp [Right])
      simp [pairing] at e0 e1 e2
      exact ⟨e0, e1, e2⟩
    · intro ha b hb
      obtain ⟨h3, h4, h5⟩ := ha
      obtain ⟨g3, g4, g5⟩ := hb
      simp [pairing, h3, h4, h5, g3, g4, g5]
