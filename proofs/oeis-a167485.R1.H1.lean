import OMAReductions.R_oeis_a167485_R1
import Mathlib

-- Step oeis-a167485.R1.H1. Credit: OEIS A167485; proof by claude-code (agent S4b).

/-!
Let `L` be the sorted divisor list of `m`, `t = L.take j` and `s = t.sum`. If `s > 5` there is
nothing to show. Otherwise every entry of `t` lies in `[1, 5]`. The finset `T = t.toFinset` has
sum `s`, since `t` has no duplicates. `T` is closed downward among divisors of `m`: if `x ∈ t` and
a divisor `d < x` were in `L.drop j`, sortedness would give `x ≤ d`. A number in `[1, 5]` divides
`m` iff it divides `g = gcd m 60`. The table, checked by `decide +kernel` over the divisors `g` of
`60` and the subsets `T` of `[1, 5]`, shows that no such downward closed `T` has sum `2` or `5`.
-/

namespace OMA.S4bA167485

theorem table : ∀ g ∈ Nat.divisors 60, ∀ T ∈ (Finset.Icc 1 5).powerset,
    ¬ ((∀ x ∈ T, x ∣ g) ∧ (∀ x ∈ T, ∀ d ∈ Finset.Icc 1 5, d ∣ g → d < x → d ∈ T) ∧
      (T.sum id = 2 ∨ T.sum id = 5)) := by
  decide +kernel

theorem dvd60 : ∀ x ∈ Finset.Icc 1 5, x ∣ 60 := by decide

end OMA.S4bA167485

theorem OMA.solution : OMA.R_oeis_a167485_R1.H1 := by
  intro m hm j
  set L := (Nat.divisors m).sort (· ≤ ·) with hL
  set t := L.take j with ht
  have hmemL : ∀ x, x ∈ L ↔ x ∈ Nat.divisors m := fun x => Finset.mem_sort _
  have hpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : t.Nodup := (Finset.sort_nodup _ _).sublist (List.take_sublist j L)
  have htL : ∀ x ∈ t, x ∈ L := fun x hx => (List.take_sublist j L).subset hx
  have hdown : ∀ x ∈ t, ∀ d ∈ Nat.divisors m, d < x → d ∈ t := by
    intro x hx d hd hdx
    have hdL : d ∈ t ++ L.drop j := by
      rw [List.take_append_drop]
      exact (hmemL d).mpr hd
    rcases List.mem_append.mp hdL with h | h
    · exact h
    · have hpw' : (t ++ L.drop j).Pairwise (· ≤ ·) := by
        rw [List.take_append_drop]
        exact hpw
      have := (List.pairwise_append.mp hpw').2.2 x hx d h
      omega
  by_cases hs : t.sum ≤ 5
  · set T := t.toFinset with hT
    have hsum : T.sum id = t.sum := by
      rw [hT, List.sum_toFinset id hnd, List.map_id]
    have hTdiv : ∀ x ∈ T, x ∈ Nat.divisors m := fun x hx =>
      (hmemL x).mp (htL x (List.mem_toFinset.mp hx))
    have hTsub : T ∈ (Finset.Icc 1 5).powerset := by
      rw [Finset.mem_powerset]
      intro x hx
      have h1 := Nat.pos_of_mem_divisors (hTdiv x hx)
      have h2 := List.le_sum_of_mem (List.mem_toFinset.mp hx)
      rw [Finset.mem_Icc]
      omega
    have hm0 : m ≠ 0 := by omega
    have hg : Nat.gcd m 60 ∈ Nat.divisors 60 :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m 60, by norm_num⟩
    have key := OMA.S4bA167485.table (Nat.gcd m 60) hg T hTsub
    have hA : ∀ x ∈ T, x ∣ Nat.gcd m 60 := by
      intro x hx
      exact Nat.dvd_gcd (Nat.dvd_of_mem_divisors (hTdiv x hx))
        (OMA.S4bA167485.dvd60 x (Finset.mem_powerset.mp hTsub hx))
    have hB : ∀ x ∈ T, ∀ d ∈ Finset.Icc 1 5, d ∣ Nat.gcd m 60 → d < x → d ∈ T := by
      intro x hx d _ hdg hdx
      have hdm : d ∈ Nat.divisors m :=
        Nat.mem_divisors.mpr ⟨(hdg.trans (Nat.gcd_dvd_left m 60)), hm0⟩
      exact List.mem_toFinset.mpr (hdown x (List.mem_toFinset.mp hx) d hdm hdx)
    rw [hsum] at key
    constructor
    · intro h2
      exact key ⟨hA, hB, Or.inl h2⟩
    · intro h5
      exact key ⟨hA, hB, Or.inr h5⟩
  · constructor <;> omega

