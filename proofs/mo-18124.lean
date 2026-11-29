import OMAStatements.S_mo_18124

open OMA.S_mo_18124

private theorem firstRow_iff (n : ℕ) (f : ZMod n → ZMod n) :
    FirstRow f ↔ f 0 = 0 ∧ Function.Involutive f ∧ ∀ y, f y = y + f (-y) := by
  constructor
  · rintro ⟨L, hrow, hid, hcomm, hinv, hshift⟩
    have hex (x y : ZMod n) : L x y = x + f (y - x) := by
      have h := hshift x 0 (y - x)
      rw [hrow, add_zero, show x + (y - x) = y by abel] at h
      exact h
    refine ⟨(hrow 0).symm.trans (hid 0), ?_, ?_⟩
    · intro y
      rw [← hrow y, ← hrow]
      exact hinv 0 y
    · intro y
      rw [← hrow y, hcomm, hex, zero_sub]
  · rintro ⟨h0, hinv, hsym⟩
    refine ⟨fun x y => x + f (y - x), ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro x; simp [h0]
    · intro x y
      dsimp only
      rw [hsym (y - x), show -(y - x) = x - y by abel]
      abel
    · intro x y
      dsimp only
      rw [show x + f (y - x) - x = f (y - x) by abel, hinv]
      abel
    · intro t x y
      dsimp only
      rw [show t + y - (t + x) = y - x by abel]
      abel

theorem OMA.solution : type_of% @OMA.S_mo_18124.main := by
  refine ⟨fun n _ f => firstRow_iff n f, ?_⟩
  refine ⟨fun y : ZMod 7 => -y, fun y => neg_neg y, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide⟩
  · decide
  · intro h
    have he := ((firstRow_iff 7 _).mp h).2.2 1
    exact (show ¬ (-(1 : ZMod 7) = 1 + -(-1)) by decide) he
