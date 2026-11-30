import OMAReductions.R_oeis_a256855_R2
import Mathlib

/-! Bit zero starts as the empty sum. Each shift by a nonnegative summand preserves
a witness; taking the union allows any of the summands. The three certificates
check bits 0 through 1000 using 0 ≤ x, y ≤ 26 and −26 ≤ z ≤ 26. -/

namespace PentagonalCover

private def addTerms (term : ℕ → ℤ) (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | count + 1 => (if 0 ≤ term count then bits <<< (term count).toNat else 0) |||
      addTerms term bits count

private theorem addTerms_sound {term : ℕ → ℤ} {bits index count : ℕ}
    (hit : (addTerms term bits count).testBit index = true) :
    ∃ place < count, ∃ rest : ℕ, (index : ℤ) = term place + (rest : ℤ) ∧ bits.testBit rest = true := by
  induction count with
  | zero => simp [addTerms] at hit
  | succ count smaller =>
    rw [addTerms, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with atPlace | earlier
    · by_cases nonneg : 0 ≤ term count
      · rw [if_pos nonneg, Nat.testBit_shiftLeft, Bool.and_eq_true] at atPlace
        have fits : (term count).toNat ≤ index := of_decide_eq_true atPlace.1
        have castValue : ((term count).toNat : ℤ) = term count := Int.toNat_of_nonneg nonneg
        exact ⟨count, by omega, index - (term count).toNat, by omega, atPlace.2⟩
      · simp [nonneg] at atPlace
    · obtain ⟨place, below, rest, equation, bit⟩ := smaller earlier
      exact ⟨place, by omega, rest, equation, bit⟩

private def cover (first second third : ℕ → ℤ) : ℕ :=
  addTerms first (addTerms second (addTerms third 1 53) 27) 27

private theorem cover_sound {first second third : ℕ → ℤ} {index : ℕ}
    (bounded : index ≤ 1000) (certificate : cover first second third % 2 ^ 1001 = 2 ^ 1001 - 1) :
    ∃ firstIndex secondIndex thirdIndex : ℕ,
      (index : ℤ) = first firstIndex + second secondIndex + third thirdIndex := by
  have small : index < 1001 := by omega
  have below : decide (index < 1001) = true := decide_eq_true small
  have bit := congrArg (fun mask : ℕ => mask.testBit index) certificate
  have hit : (cover first second third).testBit index = true := by
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, below, Bool.true_and] using bit
  obtain ⟨firstIndex, _, remainder, firstEq, firstBit⟩ := addTerms_sound hit
  obtain ⟨secondIndex, _, last, secondEq, secondBit⟩ := addTerms_sound firstBit
  obtain ⟨thirdIndex, _, rest, thirdEq, singletonBit⟩ := addTerms_sound secondBit
  have restZero : rest = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp singletonBit
  exact ⟨firstIndex, secondIndex, thirdIndex, by omega⟩

private def signed (slot : ℕ) : ℤ := (slot : ℤ) - 26

private def minus (value : ℤ) : ℤ := value * (3 * value - 1)

private def plus (value : ℤ) : ℤ := value * (3 * value + 1)

private def weighted (place : ℕ) : ℤ := 3 * (place : ℤ) * (3 * (place : ℤ) + 1) / 2

set_option maxHeartbeats 2000000 in
private theorem first_mask : cover (fun place => minus place / 2) (fun place => plus place / 2)
    (fun slot => plus (signed slot)) % 2 ^ 1001 = 2 ^ 1001 - 1 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem second_mask : cover (fun place => minus place / 2) (fun place => minus place)
    (fun slot => plus (signed slot) / 2) % 2 ^ 1001 = 2 ^ 1001 - 1 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem third_mask : cover (fun place => plus place / 2) weighted
    (fun slot => plus (signed slot) / 2) % 2 ^ 1001 = 2 ^ 1001 - 1 := by decide +kernel

end PentagonalCover

open PentagonalCover

theorem OMA.solution : OMA.R_oeis_a256855_R2.H1 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro index bounded
  · obtain ⟨first, second, third, eqn⟩ := cover_sound bounded first_mask
    exact ⟨first, second, signed third, eqn⟩
  · obtain ⟨first, second, third, eqn⟩ := cover_sound bounded second_mask
    exact ⟨first, second, signed third, eqn⟩
  · obtain ⟨first, second, third, eqn⟩ := cover_sound bounded third_mask
    exact ⟨first, second, signed third, eqn⟩
