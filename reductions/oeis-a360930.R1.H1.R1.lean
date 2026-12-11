import OMAReductions.R_oeis_a360930_R1
import Mathlib
namespace OMA.R_oeis_a360930_R1_H1_R1
open OMA.S_oeis_a360930
def H1 : Prop := ¬ Expressible 772277
def H2 : Prop := ∀ n : ℕ, n % 2 = 1 → 772277 < n → n ≤ 772299 → Expressible n
theorem main : H1 → H2 → OMA.R_oeis_a360930_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a360930_R1_H1_R1
