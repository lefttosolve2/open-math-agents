import OMAReductions.R_oeis_a285493_R1
import Mathlib
namespace OMA.R_oeis_a285493_R1_H1_R1

open OMA.S_oeis_a285493
def H1 : Prop := ∀ a : ℕ → ℕ, Spec a → Set.MapsTo a {n | 0 < n} {k | 0 < k}
def H2 : Prop := ∀ a : ℕ → ℕ, Spec a → Set.InjOn a {n | 0 < n}
theorem main : H1 → H2 → OMA.R_oeis_a285493_R1.H1 := by
  intro h1 h2 a ha
  exact ⟨h1 a ha, h2 a ha⟩
end OMA.R_oeis_a285493_R1_H1_R1
