import OMAStatements.S_oeis_a349998
import Mathlib.NumberTheory.PrimeCounting

-- Reduction of the 42 proposed strict records to finite comparisons and one prime-rank bound.
-- Credit: @mariebks
namespace OMA.R_oeis_a349998_R1
open OMA.S_oeis_a349998

/-- All comparisons within the finite prefix, including a common upper bound on its records. -/
def H1 : Prop :=
  ∀ k ∈ ({5, 9, 14, 17, 23, 26, 30, 42, 49, 55, 56, 80, 85, 89, 119,
      137, 143, 149, 156, 174, 178, 188, 194, 200, 207, 219, 228, 247,
      261, 263, 279, 297, 327, 335, 356, 425, 433, 451, 485, 506, 536,
      600} : Finset ℕ), cnt k ≤ 78 ∧
    ∀ j : ℕ, k < j → j ≤ 600 → cnt k < cnt j

/-- Beyond the prefix, the 79th prime above the lower square lies below the next square. -/
def H2 : Prop :=
  ∀ j : ℕ, 600 < j →
    Nat.nth Nat.Prime (Nat.primeCounting (j ^ 2) + 78) < (j + 1) ^ 2

open scoped Nat.Prime

/-- Having at least 79 primes between consecutive squares is exactly an
order-statistic bound for the prime of rank `π(j²)+78`. -/
theorem seventyNine_le_cnt_iff_nth_prime_lt (j : ℕ) (hj : 2 ≤ j) :
    79 ≤ cnt j ↔
      Nat.nth Nat.Prime (Nat.primeCounting (j^2) + 78) < (j+1)^2 := by
  let L := j^2
  let U := (j+1)^2
  have hLU : L < U := by dsimp [L,U]; nlinarith
  have hL : ¬ L.Prime := by
    dsimp [L]
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
  have hU : ¬ U.Prime := by
    dsimp [U]
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
  have hsub : Nat.primesLE L ⊆ Nat.primesBelow U := by
    intro p hp
    rw [Nat.mem_primesBelow]
    have hp' := Nat.mem_primesLE.mp hp
    exact ⟨hp'.1.trans_lt hLU, hp'.2⟩
  have hfinset :
      (Finset.Icc L U).filter Nat.Prime =
        Nat.primesBelow U \ Nat.primesLE L := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff,
      Nat.mem_primesBelow, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hLp,hpU⟩,hpp⟩
      exact ⟨⟨lt_of_le_of_ne hpU (fun e => hU (e ▸ hpp)),hpp⟩,
        fun hpL => hL (le_antisymm hpL.1 hLp ▸ hpp)⟩
    · rintro ⟨⟨hpU,hpp⟩,hpL⟩
      exact ⟨⟨(not_le.mp fun h => hpL ⟨h,hpp⟩).le,hpU.le⟩,hpp⟩
  have hcnt : cnt j = Nat.primeCounting' U - Nat.primeCounting L := by
    unfold cnt
    change ((Finset.Icc L U).filter Nat.Prime).card = _
    rw [hfinset, Finset.card_sdiff_of_subset hsub,
      Nat.primesBelow_card_eq_primeCounting',
      Nat.primesLE_card_eq_primeCounting]
  have hcount : Nat.primeCounting L ≤ Nat.primeCounting' U := by
    rw [← Nat.primesLE_card_eq_primeCounting,
      ← Nat.primesBelow_card_eq_primeCounting']
    exact Finset.card_le_card hsub
  rw [hcnt]
  change 79 ≤ Nat.primeCounting' U - Nat.primeCounting L ↔
    Nat.nth Nat.Prime (Nat.primeCounting L + 78) < U
  rw [← Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime]
  change 79 ≤ Nat.primeCounting' U - Nat.primeCounting L ↔
    Nat.primeCounting L + 78 < Nat.primeCounting' U
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349998.main := by
  intro finite tail k hk j hkj
  obtain ⟨bound, within⟩ := finite k hk
  by_cases hj : j ≤ 600
  · exact within j hkj hj
  · have large := (seventyNine_le_cnt_iff_nth_prime_lt j (by omega)).mpr (tail j (by omega))
    omega

end OMA.R_oeis_a349998_R1
