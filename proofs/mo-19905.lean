import OMAStatements.S_mo_19905
import Mathlib

open OMA.S_mo_19905

theorem OMA.solution : type_of% @OMA.S_mo_19905.main := by
  intro p hp hsum c r
  constructor
  · rintro ⟨g, b, ⟨hgn, hbn, hbal, hrel⟩, hbc⟩
    refine ⟨?_, ?_⟩
    · have hc := hrel c
      linarith
    · intro i
      have hc := hrel c
      have hi := hrel i
      have hbi := hbn i
      linarith
  · rintro ⟨hupper, hlower⟩
    let δ : ℝ := p c - r
    let g : ℝ := 4 * δ
    let b : Fin 4 → ℝ := fun i => p i - δ
    have htotal : (∑ i : Fin 4, b i) = 1 - 4 * δ := by
      calc
        (∑ i : Fin 4, b i) = ∑ i : Fin 4, (p i - δ) := rfl
        _ = (∑ i : Fin 4, p i) - (∑ i : Fin 4, δ) :=
          by rw [Finset.sum_sub_distrib]
        _ = 1 - 4 * δ := by simp [hsum]
    refine ⟨g, b, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [g, δ]
        linarith
      · intro i
        dsimp [b, δ]
        linarith [hlower i]
      · rw [htotal]
        dsimp [g]
        ring
      · intro i
        dsimp [b, g]
        ring
    · dsimp [b, δ]
      ring
