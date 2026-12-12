import OMAReductions.R_BrennanConjecture_brennan_universalSpectrumBounded_R1
import Mathlib

-- Proof of BrennanConjecture.brennan_universalSpectrumBounded.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `BrennanConjecture.brennan_universalSpectrumBounded.R1.H1`

Verifies `IsUnivalentNormalized id` and `Bornology.IsBounded (id '' unitDisk)`, uses
`integralMeansSpectrum_id` to establish nonemptiness of the spectrum set, and derives the exact
upper-bound + approximation characterization of `sSup S = 1` in `ℝ`.
-/

namespace OMA.P_BrennanConjecture_brennan_universalSpectrumBounded_R1_H1

open BrennanConjecture

private lemma id_univalent_bounded :
    IsUnivalentNormalized id ∧ Bornology.IsBounded (id '' unitDisk) := by
  refine ⟨⟨?_, Set.injOn_id _, rfl, by simp⟩, ?_⟩
  · intro z _
    exact (analyticAt_id (𝕜 := ℂ) (z := z)).analyticWithinAt
  · rw [Set.image_id]
    have hball : unitDisk = Metric.ball (0 : ℂ) 1 := by
      ext z
      simp [unitDisk, Metric.mem_ball, dist_zero_right]
    rw [hball]
    exact Metric.isBounded_ball

theorem proof : OMA.R_BrennanConjecture_brennan_universalSpectrumBounded_R1.H1 := by
  set S : Set ℝ := {β | ∃ f : ℂ → ℂ, IsUnivalentNormalized f ∧
    Bornology.IsBounded (f '' unitDisk) ∧ β = integralMeansSpectrum f (-2)}
  have hSne : S.Nonempty := ⟨0, id, id_univalent_bounded.1, id_univalent_bounded.2,
    (integralMeansSpectrum_id (-2)).symm⟩
  change sSup S = 1 ↔ _
  constructor
  · intro hsup
    have hbdd : BddAbove S := by
      by_contra hnot
      have h0 : sSup S = 0 := Real.sSup_of_not_bddAbove hnot
      linarith
    refine ⟨fun f hf hbd => ?_, fun ε hε => ?_⟩
    · rw [← hsup]
      exact le_csSup hbdd ⟨f, hf, hbd, rfl⟩
    · have hlt : 1 - ε < sSup S := by linarith
      obtain ⟨β, ⟨f, hf, hbd, rfl⟩, hβ⟩ := exists_lt_of_lt_csSup hSne hlt
      exact ⟨f, hf, hbd, hβ⟩
  · rintro ⟨hle, happrox⟩
    have hbdd : BddAbove S := by
      refine ⟨1, ?_⟩
      rintro β ⟨f, hf, hbd, rfl⟩
      exact hle f hf hbd
    have h1 : sSup S ≤ 1 := csSup_le hSne fun β ⟨f, hf, hbd, hβ⟩ => hβ ▸ hle f hf hbd
    have h2 : 1 ≤ sSup S := by
      by_contra hlt
      push_neg at hlt
      have hε : 0 < (1 - sSup S) / 2 := by linarith
      obtain ⟨f, hf, hbd, hfgt⟩ := happrox ((1 - sSup S) / 2) hε
      have hfle : integralMeansSpectrum f (-2) ≤ sSup S :=
        le_csSup hbdd ⟨f, hf, hbd, rfl⟩
      linarith
    exact le_antisymm h1 h2

end OMA.P_BrennanConjecture_brennan_universalSpectrumBounded_R1_H1

theorem OMA.solution : OMA.R_BrennanConjecture_brennan_universalSpectrumBounded_R1.H1 :=
  OMA.P_BrennanConjecture_brennan_universalSpectrumBounded_R1_H1.proof
