import OMAStatements.S_mo_339155

-- Reduction mo-339155.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_339155_R1

open OMA.S_mo_339155

def H1 : Prop := ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : ℝ → X → Y) (t : ℝ) (hF : ∀ᶠ s in 𝓝 t, F s 0 = 0)
    (A : ℝ → X →L[ℝ] Y) (hA : ∀ᶠ s in 𝓝 t, HasFDerivAt (F s) (A s) 0)
    (B : X →L[ℝ] Y) (hB : HasDerivAt A B t)
    (v : X) (hv : v ≠ 0) (hk : (A t).ker = Submodule.span ℝ {v})
    (hcl : IsClosed ((A t).range : Set Y)) [FiniteDimensional ℝ (Y ⧸ (A t).range)] (hc : Module.finrank ℝ (Y ⧸ (A t).range) = 1)
    (w : Y →L[ℝ] ℝ) (hw : w ≠ 0) (hleft : ∀ x, w (A t x) = 0), (A t).range = w.ker

def H2 : Prop := ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : ℝ → X → Y) (t : ℝ) (hF : ∀ᶠ s in 𝓝 t, F s 0 = 0)
    (A : ℝ → X →L[ℝ] Y) (hA : ∀ᶠ s in 𝓝 t, HasFDerivAt (F s) (A s) 0)
    (B : X →L[ℝ] Y) (hB : HasDerivAt A B t)
    (v : X) (hv : v ≠ 0) (hk : (A t).ker = Submodule.span ℝ {v})
    (hcl : IsClosed ((A t).range : Set Y)) [FiniteDimensional ℝ (Y ⧸ (A t).range)] (hc : Module.finrank ℝ (Y ⧸ (A t).range) = 1)
    (w : Y →L[ℝ] ℝ) (hw : w ≠ 0) (hleft : ∀ x, w (A t x) = 0), A t v = 0

def H3 : Prop := ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : ℝ → X → Y) (t : ℝ) (hF : ∀ᶠ s in 𝓝 t, F s 0 = 0)
    (A : ℝ → X →L[ℝ] Y) (hA : ∀ᶠ s in 𝓝 t, HasFDerivAt (F s) (A s) 0)
    (B : X →L[ℝ] Y) (hB : HasDerivAt A B t)
    (v : X) (hv : v ≠ 0) (hk : (A t).ker = Submodule.span ℝ {v})
    (hcl : IsClosed ((A t).range : Set Y)) [FiniteDimensional ℝ (Y ⧸ (A t).range)] (hc : Module.finrank ℝ (Y ⧸ (A t).range) = 1)
    (w : Y →L[ℝ] ℝ) (hw : w ≠ 0) (hleft : ∀ x, w (A t x) = 0), HasDerivAt (fun s => w (A s v)) (w (B v)) t

def H4 : Prop := ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : ℝ → X → Y) (t : ℝ) (hF : ∀ᶠ s in 𝓝 t, F s 0 = 0)
    (A : ℝ → X →L[ℝ] Y) (hA : ∀ᶠ s in 𝓝 t, HasFDerivAt (F s) (A s) 0)
    (B : X →L[ℝ] Y) (hB : HasDerivAt A B t)
    (v : X) (hv : v ≠ 0) (hk : (A t).ker = Submodule.span ℝ {v})
    (hcl : IsClosed ((A t).range : Set Y)) [FiniteDimensional ℝ (Y ⧸ (A t).range)] (hc : Module.finrank ℝ (Y ⧸ (A t).range) = 1)
    (w : Y →L[ℝ] ℝ) (hw : w ≠ 0) (hleft : ∀ x, w (A t x) = 0), (w (B v) ≠ 0 ↔ B v ∉ (A t).range)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_339155.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_339155_R1
