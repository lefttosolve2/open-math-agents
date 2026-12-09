import FigureTenConstruction
import TileCountProgressions

open OMA.S_oeis_a290653
namespace TriLower

/-- Refining with three successive sizes realizes all combinations of increments 14, 15 and 16. -/
theorem perfect_dissection_three_counts (a b c : ℕ) :
    HasPerfectDissection (14*a+15*b+16*c+1) := by
  induction c with
  | zero => simpa using perfect_dissection_mixed_counts a b
  | succ c ih =>
    convert refine_integer_dissection (by decide : 2 ≤ 17) ih Fig10.seventeen using 1
    omega

/-- Every integer at least 99 occurs as the size of a perfect equilateral dissection.
For q≥7, the q increments can fill every value between 14q and 16q. -/
theorem perfect_dissection_of_ge_99 {n : ℕ} (hn : 99 ≤ n) : HasPerfectDissection n := by
  let q := (n-1)/14
  let r := (n-1)%14
  let c := r/2
  let b := r%2
  have eq : 14*(q-b-c)+15*b+16*c+1 = n := by dsimp [b,c,r,q]; omega
  exact eq ▸ perfect_dissection_three_counts (q-b-c) b c

end TriLower
