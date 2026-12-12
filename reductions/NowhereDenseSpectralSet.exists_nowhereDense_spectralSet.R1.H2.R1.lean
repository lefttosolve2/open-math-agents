import OMAReductions.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R1
import Mathlib

/-!
Reduction of `NowhereDenseSpectralSet.exists_nowhereDense_spectralSet.R1.H2` (the planar
tile-implies-spectral direction) by proving unconditionally that any measurable set of positive
Lebesgue measure is nonempty (`Ω.Nonempty`), then splitting bounded planar tiles (`H1`) from
unbounded finite-measure planar tiles (`H2`).
-/

namespace OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R1_H2_R1

open MeasureTheory Set

private lemma nonempty_of_volume_pos {Ω : Set (Fin 2 → ℝ)} (hpos : 0 < volume Ω) :
    Ω.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, measure_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Bounded planar tiles of positive finite measure are spectral. -/
def H1 : Prop :=
  ∀ Ω : Set (Fin 2 → ℝ), MeasurableSet Ω → Ω.Nonempty → Bornology.IsBounded Ω →
    0 < volume Ω → volume Ω ≠ ⊤ → tilesByTranslation Ω → isSpectral Ω

/-- Unbounded planar tiles of positive finite measure are spectral. -/
def H2 : Prop :=
  ∀ Ω : Set (Fin 2 → ℝ), MeasurableSet Ω → Ω.Nonempty → ¬ Bornology.IsBounded Ω →
    0 < volume Ω → volume Ω ≠ ⊤ → tilesByTranslation Ω → isSpectral Ω

theorem main : H1 → H2 →
    OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R1.H2 := by
  intro h1 h2 Ω hmeas hpos hfin htile
  have hne := nonempty_of_volume_pos hpos
  by_cases hbd : Bornology.IsBounded Ω
  · exact h1 Ω hmeas hne hbd hpos hfin htile
  · exact h2 Ω hmeas hne hbd hpos hfin htile

end OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R1_H2_R1
