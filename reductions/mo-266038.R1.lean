import OMAStatements.S_mo_266038

-- Reduction mo-266038.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_266038_R1

open OMA.S_mo_266038

def H1 : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I]
    (k : Matrix I I ℝ) (w : I → I → ℝ) (lam : ℝ) (Λ : ℝ≥0), (∀ i j, i ≠ j → 0 ≤ k i j) → 0 < Λ → (∀ i, exitRate k i ≤ Λ) →
    (∀ i j, 0 ≤ clockTransition k Λ i j)

def H2 : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I]
    (k : Matrix I I ℝ) (w : I → I → ℝ) (lam : ℝ) (Λ : ℝ≥0), (∀ i, ∑ j, clockTransition k Λ i j = 1)

def H3 : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I]
    (k : Matrix I I ℝ) (w : I → I → ℝ) (lam : ℝ) (Λ : ℝ≥0), (∀ n i, ∑ s : Fin n → I, pathProbability (clockTransition k Λ) n i s = 1)

def H4 : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I]
    (k : Matrix I I ℝ) (w : I → I → ℝ) (lam : ℝ) (Λ : ℝ≥0), (∀ (f : I → ℝ) n,
      stepExpectation (clockTransition k Λ) w lam f n =
        (tiltedStep (clockTransition k Λ) w lam)^n *ᵥ f) ∧ (∀ (f : I → ℝ) (t : ℝ≥0),
      Integrable (stepExpectation (clockTransition k Λ) w lam f) (poissonMeasure (Λ*t)) ∧
      pathExpectation (clockTransition k Λ) w lam f (Λ*t) =
        exp ((t : ℝ) • tiltedGenerator k w lam) *ᵥ f) ∧ (∀ (f : I → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ exp (s • tiltedGenerator k w lam) *ᵥ f)
        (tiltedGenerator k w lam *ᵥ (exp (t • tiltedGenerator k w lam) *ᵥ f)) t) ∧ (∀ (g : I → ℝ) i,
      (tiltedGenerator k w lam *ᵥ g) i =
        ∑ j ∈ Finset.univ.erase i,
          (k i j * Real.exp (-lam*w i j) * g j - k i j * g i)) ∧ (∀ f : I → ℝ, pathExpectation (clockTransition k Λ) w lam f 0 = f)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_266038.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_266038_R1
