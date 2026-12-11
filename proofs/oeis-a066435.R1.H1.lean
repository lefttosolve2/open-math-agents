import OMAReductions.R_oeis_a066435_R1
import Mathlib

namespace OMA.P89A066435q

set_option maxRecDepth 200000 in
theorem chk : ∀ n ∈ ({3, 9, 15, 21} : Finset ℕ), ∀ k ≤ 300, 1 ≤ k →
    ArithmeticFunction.sigma 1 (n + k) ≠ ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 1 k := by
  decide +kernel

end OMA.P89A066435q

open OMA.P89A066435q in
theorem OMA.solution : OMA.R_oeis_a066435_R1.H1 := by
  intro n hn k hk hhi hh
  exact chk n hn k hhi hk hh
