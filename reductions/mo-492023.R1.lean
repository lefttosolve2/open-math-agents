import OMAStatements.S_mo_492023

-- Reduction mo-492023.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_492023_R1

open OMA.S_mo_492023

def H1 : Prop := (∀ (f : ℝ → ℝ) (hf : Monotone f),
      (∀ t, ContinuousWithinAt f (Iic t) t) →
      Function.leftLim (through f hf) = f ∧
      (∀ s t : ℝ, s ≤ t →
        ((through f hf).measure (Ico s t)).toReal = f t - f s ∧
        ((through f hf).measure (Icc s t)).toReal = through f hf t - f s) ∧
      (∀ s : ℝ, ((through f hf).measure {s}).toReal = through f hf s - f s))

def H2 : Prop := (∀ g : StieltjesFunction ℝ,
      (∀ t : ℝ, ContinuousWithinAt (Function.leftLim g) (Iic t) t) ∧
      through (Function.leftLim g) g.mono.leftLim = g)

def H3 : Prop := (∀ (g : StieltjesFunction ℝ) (baseline : ℝ),
      (g + StieltjesFunction.const ℝ baseline).measure = g.measure)

def H4 : Prop := (∀ {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ m) (X : ℝ → Ω → ℝ),
      Adapted 𝓕 X → (∀ ω, Monotone fun t => X t ω) →
      Adapted 𝓕 (fun t ω => Function.leftLim (fun u => X u ω) t)) ∧ (∀ {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ m) [𝓕.IsRightContinuous]
      (X : ℝ → Ω → ℝ), Adapted 𝓕 X → (∀ ω, Monotone fun t => X t ω) →
      Adapted 𝓕 (fun t ω => Function.rightLim (fun u => X u ω) t)) ∧ (∃ (𝓕 : Filtration ℝ (⊤ : MeasurableSpace Bool)) (X : ℝ → Bool → ℝ),
      Adapted 𝓕 X ∧ (∀ ω, Monotone fun t => X t ω) ∧
      (∀ ω t, ContinuousWithinAt (fun u => X u ω) (Iic t) t) ∧
      ¬ Adapted 𝓕 (fun t ω => Function.rightLim (fun u => X u ω) t))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_492023.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_492023_R1
