import OMAReductions.R_oeis_a360931_R1
import Mathlib
namespace OMA.R_oeis_a360931_R1_H1_R1
open OMA.S_oeis_a360931
def H1 : Prop := Set.MapsTo a {n | 1 ≤ n} {m | 2 ≤ m}
def H2 : Prop := Set.InjOn a {n | 1 ≤ n}
def H3 : Prop := Set.SurjOn a {n | 1 ≤ n} {m | 2 ≤ m}
theorem main : H1 → H2 → H3 → OMA.R_oeis_a360931_R1.H1 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩
end OMA.R_oeis_a360931_R1_H1_R1
