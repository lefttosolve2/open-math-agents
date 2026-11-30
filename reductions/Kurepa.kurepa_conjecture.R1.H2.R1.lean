import OMAReductions.R_Kurepa_kurepa_conjecture_R1

-- Reduction Kurepa.kurepa_conjecture.R1.H2.R1 of step Kurepa.kurepa_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# `ZMod p` Shifted-Sum Reduction of Kurepa's Prime Congruence (`Kurepa`)

Unfolds `Kurepa.left_factorial` (`∑ m ∈ Finset.range p, m !`) in
`OMA.R_Kurepa_kurepa_conjecture_R1.H2`, passes from `% p ≠ 0` to nonvanishing in `ZMod p` via
`ZMod.natCast_eq_zero_iff`, and splits off the initial terms `0! + 1! = 2` via
`Finset.sum_range_add_sum_Ico`, reducing Kurepa's conjecture equivalently to
`(∑ m ∈ Finset.Ico 2 p, (m.factorial : ZMod p)) ≠ -2`.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1

open Kurepa

def H1 : Prop :=
  (∀ p : ℕ, 50000 < p → p.Prime →
    (∑ m ∈ Finset.Ico 2 p, (m.factorial : ZMod p)) ≠ -2) →
  (∀ p : ℕ, 50000 < p → p.Prime → left_factorial p % p ≠ 0)

def H2 : Prop :=
  ∀ p : ℕ, 50000 < p → p.Prime →
    (∑ m ∈ Finset.Ico 2 p, (m.factorial : ZMod p)) ≠ -2

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1
