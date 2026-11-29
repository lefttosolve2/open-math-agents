import OMAReductions.R_Erdos962_erdos_962_R1
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter
namespace OMA.R_Erdos962_erdos_962_R1_H2_R1

/- Test only dyadic interval starts, with a natural-number bound. -/
def H2 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ᶠ j : ℕ in atTop, ∀ r : ℕ,
  Erdos962.Erdos962Prop (2^j) r →
  4^(d+2) * (Nat.log 2 r + 1)^(2*d) ≤ j^(d+2)

/- Extend the dyadic estimate by monotonicity and convert it to real logarithms. -/
def H1 : Prop := ∀ P : ℕ → ℕ → Prop,
  (∀ r, Monotone (fun n => P n r)) →
  (∀ d : ℕ, 1 ≤ d → ∀ᶠ j : ℕ in atTop, ∀ r : ℕ,
    P (2^j) r → 4^(d+2) * (Nat.log 2 r + 1)^(2*d) ≤ j^(d+2)) →
  ∀ d : ℕ, 1 ≤ d → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, P n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ)/2 + 1/(d : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos962_erdos_962_R1.H2 := by
  intro h₁ h₂
  exact h₁ Erdos962.Erdos962Prop
    (fun r x y hxy ⟨m, hm, h⟩ => ⟨m, hm.trans hxy, h⟩) h₂

end OMA.R_Erdos962_erdos_962_R1_H2_R1
