import OMAStatements.S_mo_237475
open OMA.S_mo_237475
namespace OMAAux_S_mo_237475

theorem main_aux : (∀ a b c : D, bracket (a + b) c = bracket a c + bracket b c) ∧
  (∀ (q : ℚ) (a b : D), bracket (q • a) b = q • bracket a b) ∧
  (∀ a b : D, bracket a b = -bracket b a) ∧
  (∀ a b c : D, bracket a (bracket b c) = 0) ∧
  (∃ a b : D, bracket a b ≠ 0) ∧
  (∀ a b c : D, pairing (a + b) c = pairing a c + pairing b c) ∧
  (∀ (q : ℚ) (a b : D), pairing (q • a) b = q * pairing a b) ∧
  (∀ a b : D, pairing a b = pairing b a) ∧
  (∀ a b c : D, pairing (bracket a b) c = pairing a (bracket b c)) ∧
  (∀ a b : D, Left a → Left b → Left (bracket a b)) ∧
  (∀ a b : D, Right a → Right b → Right (bracket a b)) ∧
  (∀ a : D, ∃ b c : D, Left b ∧ Right c ∧ a = b + c) ∧
  (∀ a : D, Left a ∧ Right a → a = 0) ∧
  (∀ a : D, (∀ b : D, Left b → pairing a b = 0) ↔ Left a) ∧
  (∀ a : D, (∀ b : D, Right b → pairing a b = 0) ↔ Right a)  := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    ext i; fin_cases i <;> simp [bracket] <;> ring
  · intro q a b
    ext i; fin_cases i <;> simp [bracket] <;> ring
  · intro a b
    ext i; fin_cases i <;> simp [bracket] <;> ring
  · intro a b c
    ext i; fin_cases i <;> simp [bracket]
  · refine ⟨![1,0,0,0,0,0], ![0,1,0,0,0,0], fun h => ?_⟩
    have := congrFun h 2
    simp [bracket] at this
  · intro a b c
    simp [pairing]; ring
  · intro q a b
    simp [pairing]; ring
  · intro a b
    simp [pairing]; ring
  · intro a b c
    simp [pairing, bracket]; ring
  · intro a b ha hb
    obtain ⟨a3, a4, a5⟩ := ha
    obtain ⟨b3, b4, b5⟩ := hb
    refine ⟨?_, ?_, ?_⟩ <;> simp [bracket, a3, a4, a5, b3, b4, b5]
  · intro a b ha hb
    obtain ⟨a0, a1, a2⟩ := ha
    obtain ⟨b0, b1, b2⟩ := hb
    refine ⟨?_, ?_, ?_⟩ <;> simp [bracket, a0, a1, a2, b0, b1, b2]
  · intro a
    refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp
  · rintro a ⟨⟨h3, h4, h5⟩, ⟨h0, h1, h2⟩⟩
    ext i; fin_cases i <;> assumption
  · intro a
    constructor
    · intro h
      have h0 := h ![1,0,0,0,0,0] ⟨rfl, rfl, rfl⟩
      have h1 := h ![0,1,0,0,0,0] ⟨rfl, rfl, rfl⟩
      have h2 := h ![0,0,1,0,0,0] ⟨rfl, rfl, rfl⟩
      simp [pairing] at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨a3, a4, a5⟩ b ⟨b3, b4, b5⟩
      simp [pairing, a3, a4, a5, b3, b4, b5]
  · intro a
    constructor
    · intro h
      have h0 := h ![0,0,0,1,0,0] ⟨rfl, rfl, rfl⟩
      have h1 := h ![0,0,0,0,1,0] ⟨rfl, rfl, rfl⟩
      have h2 := h ![0,0,0,0,0,1] ⟨rfl, rfl, rfl⟩
      simp [pairing] at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨a0, a1, a2⟩ b ⟨b0, b1, b2⟩
      simp [pairing, a0, a1, a2, b0, b1, b2]
end OMAAux_S_mo_237475

theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by exact @OMAAux_S_mo_237475.main_aux
