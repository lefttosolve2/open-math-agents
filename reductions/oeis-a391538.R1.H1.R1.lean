import OMAReductions.R_oeis_a391538_R1
import Mathlib
namespace OMA.R_oeis_a391538_R1_H1_R1
open OMA.S_oeis_a391538
def H1 : Prop := ∀ n : ℕ, 4 < n → n = 5 → (n + n * (n - 1) / 6) ∈ {t : ℕ | CanForce t (Finset.Icc 1 n) (fun _ => 0)}
def H2 : Prop := ∀ n : ℕ, 4 < n → n ≠ 5 → (n + n * (n - 1) / 6) ∈ {t : ℕ | CanForce t (Finset.Icc 1 n) (fun _ => 0)}
theorem main : H1 → H2 → OMA.R_oeis_a391538_R1.H1 := by
  intro h1 h2 n h4
  by_cases h : n = 5
  · exact h1 n h4 h
  · exact h2 n h4 h
end OMA.R_oeis_a391538_R1_H1_R1
