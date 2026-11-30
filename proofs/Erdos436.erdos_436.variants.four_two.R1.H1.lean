import OMAReductions.R_Erdos436_erdos_436_variants_four_two_R1
import Mathlib

-- Step Erdos436.erdos_436.variants.four_two.R1.H1: hypothesis H1 of reduction Erdos436.erdos_436.variants.four_two.R1
-- Credit: @luciusacarr

/-! Finite case split on the values `w p ∈ ZMod 4` of the primes `p` (in increasing order), stopping as soon
as some `n ≤ 1224` has both weighted factor sums of `n` and `n + 1` equal to `0`: a search tree of 669 nodes. -/

namespace OMA436ft

theorem main_H1 : OMA.R_Erdos436_erdos_436_variants_four_two_R1.H1 := by
  unfold OMA.R_Erdos436_erdos_436_variants_four_two_R1.H1
  intro w
  have key4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have key : ∀ p : ℕ, w p = 0 ∨ w p = 1 ∨ w p = 2 ∨ w p = 3 := fun p => key4 (w p)
  rcases key 2 with h2 | h2 | h2 | h2
  · exact ⟨1, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2]; decide⟩
  · rcases key 3 with h3 | h3 | h3 | h3
    · rcases key 5 with h5 | h5 | h5 | h5
      · exact ⟨15, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨48, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨1224, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
              · exact ⟨935, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13, h17]; decide⟩
              · exact ⟨119, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨26, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
          · exact ⟨120, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨55, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11]; decide⟩
        · exact ⟨27, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨13, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h7, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨728, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨26, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
          · exact ⟨120, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨13, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h7, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨728, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨26, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨20, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨143, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h13]; decide⟩
            · exact ⟨363, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
          · exact ⟨55, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨143, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h13]; decide⟩
            · exact ⟨65, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
        · exact ⟨27, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · exact ⟨224, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
      · exact ⟨9, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
    · rcases key 5 with h5 | h5 | h5 | h5
      · exact ⟨24, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · rcases key 11 with h11 | h11 | h11 | h11
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨90, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨135, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨255, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨374, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h17]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨90, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨135, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨255, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨220, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h11, h13, h17]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨54, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨440, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨135, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨169, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13, h17]; decide⟩
              · exact ⟨84, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
            · exact ⟨350, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨195, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨54, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨175, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11]; decide⟩
          · exact ⟨384, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨54, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
        · exact ⟨35, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
      · exact ⟨24, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · exact ⟨15, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
    · rcases key 5 with h5 | h5 | h5 | h5
      · exact ⟨80, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨11, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨65, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨143, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨11, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨65, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
          · exact ⟨55, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨11, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨65, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
          · exact ⟨21, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨11, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨65, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨195, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨143, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨363, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
      · exact ⟨15, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · exact ⟨9, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
    · rcases key 5 with h5 | h5 | h5 | h5
      · exact ⟨5, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · exact ⟨15, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨6, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · exact ⟨20, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
        · exact ⟨35, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨120, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨13, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h7, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨51, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13, h17]; decide⟩
              · exact ⟨84, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
              · exact ⟨33, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
          · exact ⟨44, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨440, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨6, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · exact ⟨35, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨10, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨135, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨153, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h17]; decide⟩
              · exact ⟨33, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17]; decide⟩
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨351, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h13]; decide⟩
        · exact ⟨224, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
  · rcases key 3 with h3 | h3 | h3 | h3
    · exact ⟨3, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3]; decide⟩
    · rcases key 5 with h5 | h5 | h5 | h5
      · exact ⟨4, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨49, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨120, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨440, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
          · exact ⟨98, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨64, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
        · exact ⟨49, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨120, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨440, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
          · exact ⟨21, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨119, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
              · exact ⟨33, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17]; decide⟩
              · exact ⟨50, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨119, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
              · exact ⟨33, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17]; decide⟩
              · exact ⟨50, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
            · exact ⟨324, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨64, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨10, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨324, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨195, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨324, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨195, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨10, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨255, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨153, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h17]; decide⟩
              · rcases key 19 with h19 | h19 | h19 | h19
                · exact ⟨18, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h19]; decide⟩
                · exact ⟨285, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13, h19]; decide⟩
                · exact ⟨399, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h19]; decide⟩
                · rcases key 23 with h23 | h23 | h23 | h23
                  · rcases key 29 with h29 | h29 | h29 | h29
                    · rcases key 31 with h31 | h31 | h31 | h31
                      · rcases key 37 with h37 | h37 | h37 | h37
                        · exact ⟨666, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h23, h29, h37]; decide⟩
                        · exact ⟨221, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13, h17, h37]; decide⟩
                        · exact ⟨296, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h37]; decide⟩
                        · exact ⟨1035, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h23, h37]; decide⟩
                      · exact ⟨186, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17, h31]; decide⟩
                      · exact ⟨154, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11, h31]; decide⟩
                      · exact ⟨92, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h23, h31]; decide⟩
                    · rcases key 31 with h31 | h31 | h31 | h31
                      · rcases key 37 with h37 | h37 | h37 | h37
                        · rcases key 41 with h41 | h41 | h41 | h41
                          · exact ⟨40, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h41]; decide⟩
                          · exact ⟨245, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h41]; decide⟩
                          · exact ⟨81, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h41]; decide⟩
                          · exact ⟨123, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h31, h41]; decide⟩
                        · exact ⟨221, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13, h17, h37]; decide⟩
                        · exact ⟨296, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h37]; decide⟩
                        · exact ⟨406, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h7, h11, h29, h37]; decide⟩
                      · exact ⟨186, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17, h31]; decide⟩
                      · exact ⟨154, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11, h31]; decide⟩
                      · exact ⟨92, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h23, h31]; decide⟩
                    · exact ⟨57, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h19, h29]; decide⟩
                    · exact ⟨203, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h17, h29]; decide⟩
                  · exact ⟨391, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h7, h17, h23]; decide⟩
                  · exact ⟨45, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h23]; decide⟩
                  · exact ⟨160, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h23]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
          · exact ⟨98, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
        · exact ⟨63, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨10, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨324, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
          · exact ⟨21, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨324, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨255, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨33, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17]; decide⟩
              · exact ⟨594, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11, h17]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
      · exact ⟨15, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
    · rcases key 5 with h5 | h5 | h5 | h5
      · exact ⟨4, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨6, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨98, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨728, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨64, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
          · exact ⟨384, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
          · exact ⟨54, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
        · exact ⟨49, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7]; decide⟩
        · exact ⟨35, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
      · exact ⟨9, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨6, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · exact ⟨35, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
        · exact ⟨49, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨98, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
          · exact ⟨54, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨384, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨64, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨728, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
    · rcases key 5 with h5 | h5 | h5 | h5
      · exact ⟨4, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5]; decide⟩
      · exact ⟨15, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨10, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨324, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨195, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨324, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨195, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨10, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨324, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨594, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11, h17]; decide⟩
              · exact ⟨33, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17]; decide⟩
              · exact ⟨255, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
          · exact ⟨21, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨324, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
        · exact ⟨63, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨10, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
          · exact ⟨98, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · rcases key 19 with h19 | h19 | h19 | h19
                · exact ⟨18, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h19]; decide⟩
                · rcases key 23 with h23 | h23 | h23 | h23
                  · rcases key 29 with h29 | h29 | h29 | h29
                    · rcases key 31 with h31 | h31 | h31 | h31
                      · rcases key 37 with h37 | h37 | h37 | h37
                        · exact ⟨666, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h23, h29, h37]; decide⟩
                        · exact ⟨1035, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h23, h37]; decide⟩
                        · exact ⟨296, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h37]; decide⟩
                        · exact ⟨221, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13, h17, h37]; decide⟩
                      · exact ⟨92, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h23, h31]; decide⟩
                      · exact ⟨154, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11, h31]; decide⟩
                      · exact ⟨186, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17, h31]; decide⟩
                    · exact ⟨203, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h17, h29]; decide⟩
                    · exact ⟨57, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h19, h29]; decide⟩
                    · rcases key 31 with h31 | h31 | h31 | h31
                      · rcases key 37 with h37 | h37 | h37 | h37
                        · rcases key 41 with h41 | h41 | h41 | h41
                          · exact ⟨40, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h41]; decide⟩
                          · exact ⟨123, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h31, h41]; decide⟩
                          · exact ⟨81, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h41]; decide⟩
                          · exact ⟨245, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h41]; decide⟩
                        · exact ⟨406, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h7, h11, h29, h37]; decide⟩
                        · exact ⟨296, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h37]; decide⟩
                        · exact ⟨221, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13, h17, h37]; decide⟩
                      · exact ⟨92, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h23, h31]; decide⟩
                      · exact ⟨154, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11, h31]; decide⟩
                      · exact ⟨186, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17, h31]; decide⟩
                  · exact ⟨160, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h23]; decide⟩
                  · exact ⟨45, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h23]; decide⟩
                  · exact ⟨391, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h7, h17, h23]; decide⟩
                · exact ⟨399, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h19]; decide⟩
                · exact ⟨285, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13, h19]; decide⟩
              · exact ⟨153, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h17]; decide⟩
              · exact ⟨255, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨49, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨120, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨50, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨33, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17]; decide⟩
              · exact ⟨119, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
            · exact ⟨64, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨324, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨50, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨33, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17]; decide⟩
              · exact ⟨119, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
          · exact ⟨21, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
          · exact ⟨440, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
        · exact ⟨49, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨120, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨64, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
          · exact ⟨98, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
          · exact ⟨440, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
  · rcases key 3 with h3 | h3 | h3 | h3
    · rcases key 5 with h5 | h5 | h5 | h5
      · exact ⟨15, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · exact ⟨9, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨20, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
        · exact ⟨224, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
        · exact ⟨27, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨143, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨363, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨65, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13]; decide⟩
            · exact ⟨143, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h13]; decide⟩
          · exact ⟨55, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨48, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨13, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h7, h13]; decide⟩
            · exact ⟨26, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨728, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
          · exact ⟨120, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨13, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h7, h13]; decide⟩
            · exact ⟨26, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨728, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
        · exact ⟨27, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨55, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11]; decide⟩
          · exact ⟨120, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨26, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨119, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
              · exact ⟨935, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13, h17]; decide⟩
              · exact ⟨1224, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
    · rcases key 5 with h5 | h5 | h5 | h5
      · exact ⟨5, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨6, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · exact ⟨224, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨10, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨351, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h13]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨33, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17]; decide⟩
              · exact ⟨153, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h17]; decide⟩
              · exact ⟨135, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
        · exact ⟨35, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · exact ⟨6, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨120, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨440, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
          · exact ⟨44, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨13, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h7, h13]; decide⟩
            · exact ⟨25, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨33, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h17]; decide⟩
              · exact ⟨84, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
              · exact ⟨51, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13, h17]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
        · exact ⟨35, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
        · exact ⟨20, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
      · exact ⟨15, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
    · rcases key 5 with h5 | h5 | h5 | h5
      · exact ⟨80, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · exact ⟨9, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · exact ⟨15, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨11, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨143, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨65, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨11, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨363, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨143, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨195, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨65, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨11, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11]; decide⟩
          · exact ⟨21, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨65, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨11, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h11]; decide⟩
          · exact ⟨55, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨675, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨12, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h13]; decide⟩
            · exact ⟨65, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨104, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
    · rcases key 5 with h5 | h5 | h5 | h5
      · exact ⟨24, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · exact ⟨15, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · exact ⟨24, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5]; decide⟩
      · rcases key 7 with h7 | h7 | h7 | h7
        · rcases key 11 with h11 | h11 | h11 | h11
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨90, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨77, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h11, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨374, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11, h17]; decide⟩
              · exact ⟨255, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨135, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
          · exact ⟨54, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · exact ⟨90, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨168, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h7, h13]; decide⟩
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨220, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h11, h13, h17]; decide⟩
              · exact ⟨255, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
              · exact ⟨135, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
        · exact ⟨35, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨175, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h7, h11]; decide⟩
          · exact ⟨54, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨384, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
        · rcases key 11 with h11 | h11 | h11 | h11
          · exact ⟨440, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h11]; decide⟩
          · exact ⟨54, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · exact ⟨99, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h11]; decide⟩
          · rcases key 13 with h13 | h13 | h13 | h13
            · rcases key 17 with h17 | h17 | h17 | h17
              · exact ⟨16, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h17]; decide⟩
              · exact ⟨84, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h17]; decide⟩
              · exact ⟨169, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h5, h13, h17]; decide⟩
              · exact ⟨135, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h17]; decide⟩
            · exact ⟨39, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h13]; decide⟩
            · exact ⟨195, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩
            · exact ⟨350, by simp, by simp only [Nat.reduceAdd, Nat.primeFactorsList_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3, h5, h7, h13]; decide⟩

end OMA436ft

theorem OMA.solution : OMA.R_Erdos436_erdos_436_variants_four_two_R1.H1 := OMA436ft.main_H1
