import OMAReductions.R_oeis_a066888_R1

namespace A066888Finite

open OMA.S_oeis_a066888

/-- A prime in the interval between the n-th and (n+1)-st triangular numbers
for each index in the finite range. -/
private def intervalPrime : ℕ → ℕ
  | 1 => 2
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 17
  | 6 => 23
  | 7 => 29
  | 8 => 37
  | 9 => 47
  | 10 => 59
  | 11 => 67
  | 12 => 79
  | 13 => 97
  | 14 => 107
  | 15 => 127
  | 16 => 137
  | 17 => 157
  | 18 => 173
  | 19 => 191
  | 20 => 211
  | 21 => 233
  | 22 => 257
  | 23 => 277
  | 24 => 307
  | 25 => 331
  | 26 => 353
  | 27 => 379
  | 28 => 409
  | 29 => 439
  | 30 => 467
  | 31 => 499
  | 32 => 541
  | 33 => 563
  | 34 => 599
  | 35 => 631
  | 36 => 673
  | 37 => 709
  | 38 => 743
  | 39 => 787
  | 40 => 821
  | _ => 2

private theorem intervalPrime_spec (n : ℕ) (hn : 0 < n) (hN : n ≤ 40) :
    T n < intervalPrime n ∧ intervalPrime n ≤ T (n + 1) ∧ (intervalPrime n).Prime := by
  interval_cases n <;> norm_num [intervalPrime, T]

end A066888Finite

theorem OMA.solution : OMA.R_oeis_a066888_R1.H1 := by
  intro n hN hn
  obtain ⟨hl, hu, hp⟩ := A066888Finite.intervalPrime_spec n hn hN
  unfold OMA.S_oeis_a066888.a
  exact Finset.card_pos.mpr
    ⟨A066888Finite.intervalPrime n, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl, hu⟩, hp⟩⟩
