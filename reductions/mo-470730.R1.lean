import OMAStatements.S_mo_470730

-- Reduction mo-470730.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_470730_R1

open OMA.S_mo_470730

def H1 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (hMeas : ∀ s, Measurable (W s))
    (t : ℝ≥0) (ε L x₀ : ℝ) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (a b : ℝ → ℝ → ℝ)
    (ha : Continuous fun p : ℝ × ℝ ↦ a p.1 p.2)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (hDiff : ∀ s ∈ Icc 0 (t : ℝ), ∀ x, |a s x - b s x| ≤ ε)
    (hLipA : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |a s y - a s x| ≤ L * |y - x|)
    (hLipB : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (X Y : Ω → ℝ → ℝ)
    (hX : AdditiveSolution a W X t x₀) (hY : AdditiveSolution b W Y t x₀), MeasurableSet (hitsBy X t \ hitsBy Y t)

def H2 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (hMeas : ∀ s, Measurable (W s))
    (t : ℝ≥0) (ε L x₀ : ℝ) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (a b : ℝ → ℝ → ℝ)
    (ha : Continuous fun p : ℝ × ℝ ↦ a p.1 p.2)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (hDiff : ∀ s ∈ Icc 0 (t : ℝ), ∀ x, |a s x - b s x| ≤ ε)
    (hLipA : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |a s y - a s x| ≤ L * |y - x|)
    (hLipB : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (X Y : Ω → ℝ → ℝ)
    (hX : AdditiveSolution a W X t x₀) (hY : AdditiveSolution b W Y t x₀), μ.real (hitsBy X t \ hitsBy Y t) ≤ normalShiftGap (ε * Real.sqrt (t : ℝ))

def H3 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (hMeas : ∀ s, Measurable (W s))
    (t : ℝ≥0) (ε L x₀ : ℝ) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (a b : ℝ → ℝ → ℝ)
    (ha : Continuous fun p : ℝ × ℝ ↦ a p.1 p.2)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (hDiff : ∀ s ∈ Icc 0 (t : ℝ), ∀ x, |a s x - b s x| ≤ ε)
    (hLipA : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |a s y - a s x| ≤ L * |y - x|)
    (hLipB : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (X Y : Ω → ℝ → ℝ)
    (hX : AdditiveSolution a W X t x₀) (hY : AdditiveSolution b W Y t x₀), normalShiftGap (ε * Real.sqrt (t : ℝ)) ≤
        ε * Real.sqrt (t : ℝ) / Real.sqrt (2 * Real.pi)

def H4 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (hMeas : ∀ s, Measurable (W s))
    (t : ℝ≥0) (ε L x₀ : ℝ) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (a b : ℝ → ℝ → ℝ)
    (ha : Continuous fun p : ℝ × ℝ ↦ a p.1 p.2)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (hDiff : ∀ s ∈ Icc 0 (t : ℝ), ∀ x, |a s x - b s x| ≤ ε)
    (hLipA : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |a s y - a s x| ≤ L * |y - x|)
    (hLipB : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (X Y : Ω → ℝ → ℝ)
    (hX : AdditiveSolution a W X t x₀) (hY : AdditiveSolution b W Y t x₀), ∀ T : ℝ≥0, t ≤ T →
        μ.real (hitsBy X t \ hitsBy Y t) ≤ ε * Real.sqrt (T : ℝ) / Real.sqrt (2 * Real.pi)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_470730.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_470730_R1
