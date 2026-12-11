import OMAReductions.R_oeis_a257314_R1
import Mathlib
namespace OMA.R_oeis_a257314_R1_H1_R1

open OMA.S_oeis_a257314
def H1 : Prop := ∀ n ≥ 1, Nat.Prime (a n - 16)
def H2 : Prop := Set.InjOn (fun n => a n - 16) (Set.Ici 1)
theorem main : H1 → H2 → OMA.R_oeis_a257314_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a257314_R1_H1_R1
