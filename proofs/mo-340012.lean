import OMAStatements.S_mo_340012
import Mathlib



open OMA.S_mo_340012

theorem OMA.solution : type_of% @OMA.S_mo_340012.main := by
  intro L _ γ r a0 a1 b0 b1 h2 hr hr0
  have h2r : (2 * r : L) ≠ 0 := mul_ne_zero h2 hr0
  constructor
  · intro x0 y0 x1 y1 hE0 hE1
    unfold aE bE at hE0
    unfold aE1 bE1 at hE1
    constructor
    · unfold Wset
      constructor
      · rw [← hr]
        field_simp [h2, hr0, h2r]
        ring_nf
        rw [hE0, hE1]
        ring
      · rw [← hr]
        field_simp [h2, hr0, h2r]
        ring_nf
        rw [hE0, hE1]
        ring
    · dsimp only
      constructor
      · field_simp [h2, hr0, h2r]; ring
      constructor
      · field_simp [h2, hr0, h2r]; ring
      constructor
      · field_simp [h2, hr0, h2r]; ring
      · field_simp [h2, hr0, h2r]; ring
  · intro u0 u1 v0 v1 hW
    rcases hW with ⟨hW1, hW2⟩
    rw [← hr] at hW1 hW2
    constructor
    · unfold Eset aE bE
      linear_combination hW1 + r * hW2
    · constructor
      · unfold Eset aE1 bE1
        linear_combination hW1 - r * hW2
      · dsimp only
        constructor
        · field_simp [h2, hr0, h2r]; ring
        constructor
        · field_simp [h2, hr0, h2r]; ring
        constructor
        · field_simp [h2, hr0, h2r]; ring
        · field_simp [h2, hr0, h2r]; ring
