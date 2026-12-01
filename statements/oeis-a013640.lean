import Mathlib

namespace OMA.S_oeis_a013640

/-- A013640: f-vector of a 20-dimensional simplicial polytope giving a
counterexample to the unimodality conjecture for f-vectors of simplicial
polytopes.  The OEIS entry lists `f_{-1} = 1` (the empty face) at index -1;
since `a` is defined on `Nat`, `a n` here denotes the OEIS term `a(n) = f_n`
for `n >= 0`. -/
def a : ℕ → ℕ
  | 0 => 4203045807626
  | 1 => 84060916163336
  | 2 => 798578704207074
  | 3 => 4791472253296106
  | 4 => 20363758019368323
  | 5 => 65164051780016980
  | 6 => 162910744316489788
  | 7 => 325834059588060117
  | 8 => 529707205213463823
  | 9 => 709935971390166248
  | 10 => 805494832051588614
  | 11 => 821976324224631043
  | 12 => 821976324224611712
  | 13 => 822000129478641948
  | 14 => 747383755288236256
  | 15 => 546761228419958342
  | 16 => 293715859557026466
  | 17 => 106920718330384544
  | 18 => 23458617733909980
  | 19 => 2345861773390998
  | _ => 0

/-- The unimodality conjecture fails for this f-vector:
`a(11) > a(12) < a(13)` (a strict local minimum inside the vector). -/
theorem main : a 12 < a 11 ∧ a 12 < a 13 := by
  sorry

end OMA.S_oeis_a013640
