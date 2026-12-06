import OMAReductions.R_oeis_a203526_R1_H2_R2

namespace OMA.R_oeis_a203526_R1_H2_R2_H2_R1

open Finset
open OMA.S_oeis_a203526 (d f)

def H1 : Prop :=
  ∀ n p : ℕ, 50 < n → n ≤ 60 → p.Prime → 2 < p → n < p ^ 2 → p < n →
    let s := (Icc 1 n).filter fun i ↦ ¬p ∣ f i
    2 * (d n).factorization p ≤ ∑ i ∈ s, (s.filter fun j ↦ p ∣ f i + f j).card

def H2 : Prop :=
  ∀ n p : ℕ, 60 < n → p.Prime → 2 < p → n < p ^ 2 → p < n →
    let s := (Icc 1 n).filter fun i ↦ ¬p ∣ f i
    2 * (d n).factorization p ≤ ∑ i ∈ s, (s.filter fun j ↦ p ∣ f i + f j).card

theorem main : H1 → H2 → OMA.R_oeis_a203526_R1_H2_R2.H2 := by
  intro finite tail n p hn hp hp2 hsq hpn
  rcases le_or_gt n 60 with h | h
  · exact finite n p hn h hp hp2 hsq hpn
  · exact tail n p h hp hp2 hsq hpn

end OMA.R_oeis_a203526_R1_H2_R2_H2_R1
