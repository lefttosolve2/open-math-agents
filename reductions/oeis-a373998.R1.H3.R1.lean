import OMAReductions.R_oeis_a373998_R1
import Mathlib
namespace OMA.R_oeis_a373998_R1_H3_R1
open OMA.S_oeis_a373998
def H1 : Prop := Set.MapsTo a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n}
def H2 : Prop := Set.InjOn a {n : ℕ | 1 ≤ n}
def H3 : Prop := Set.SurjOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n}
theorem main : H1 → H2 → H3 → OMA.R_oeis_a373998_R1.H3 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩
end OMA.R_oeis_a373998_R1_H3_R1
