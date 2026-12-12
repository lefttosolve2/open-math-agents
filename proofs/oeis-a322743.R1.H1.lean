import OMAReductions.R_oeis_a322743_R1

/-!
# Prime single-bit complements of even integers

Paolo P. Lava introduced OEIS A322743. Chai Wah Wu gave the parity argument
and the last-digit conjecture. The OMA statement credits Sudharsan Rajendiran,
and @chaselario contributed the reduction. The equality case below determines
both flipped bits.
-/

namespace EvenBitComplements

open Finset OMA.S_oeis_a322743

def bits (x : ℕ) : Finset ℕ :=
  (range (Nat.digits 2 x).length).filter fun i => (x ^^^ 2 ^ i).Prime

theorem positive_value {x i : ℕ} (he : Even x) (hi : 0 < i) (hp : (x ^^^ 2 ^ i).Prime) :
    x ^^^ 2 ^ i = 2 := by
  apply hp.even_iff.mp
  rw [Nat.even_iff, Nat.xor_mod_two_eq, Nat.add_mod, Nat.even_iff.mp he]
  have hdiv : 2 ∣ (2 : ℕ) ^ i := dvd_pow_self 2 (by omega)
  simp [Nat.mod_eq_zero_of_dvd hdiv]

theorem positive_unique {x : ℕ} (he : Even x) : ((bits x).erase 0).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨i0, hi⟩ := mem_erase.mp hi
  obtain ⟨j0, hj⟩ := mem_erase.mp hj
  have same := (positive_value he (Nat.pos_of_ne_zero i0) (mem_filter.mp hi).2).trans
    (positive_value he (Nat.pos_of_ne_zero j0) (mem_filter.mp hj).2).symm
  have poweq : (2 : ℕ) ^ i = 2 ^ j := by
    simpa [Nat.xor_xor_cancel_left] using congrArg (fun q => x ^^^ q) same
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne poweq)
  · exact h
  · exact False.elim ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne poweq.symm)

theorem even_bound {x : ℕ} (he : Even x) : flipPrimes x ≤ 2 := by
  change (bits x).card ≤ 2
  have unique := positive_unique he
  by_cases hz : 0 ∈ bits x
  · have := card_erase_of_mem hz
    omega
  · rw [erase_eq_of_notMem hz] at unique
    omega

theorem xor_two_power {i : ℕ} (hi : 2 ≤ i) : (2 : ℕ) ^^^ 2 ^ i = 2 ^ i + 2 := by
  have hdiv : 4 ∣ (2 : ℕ) ^ i := (pow_dvd_pow (2 : ℕ) hi : 2 ^ 2 ∣ 2 ^ i)
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  have hq : ((2 : ℕ) ^^^ 2 ^ i) / 4 = (2 ^ i) / 4 := by
    change (_ ^^^ _) / 2 ^ 2 = _
    rw [Nat.xor_div_two_pow]
    simp
  have hr : ((2 : ℕ) ^^^ 2 ^ i) % 4 = 2 := by
    change (_ ^^^ _) % 2 ^ 2 = _
    rw [Nat.xor_mod_two_pow]
    norm_num [hmod]
  omega

theorem exactly_two {x : ℕ} (hx : 2 < x) (he : Even x) :
    flipPrimes x = 2 ↔ ∃ i : ℕ, 2 ≤ i ∧ x = 2 ^ i + 2 ∧ (2 ^ i + 3).Prime := by
  change (bits x).card = 2 ↔ _
  constructor
  · intro hcard
    have unique := positive_unique he
    have hz : 0 ∈ bits x := by
      by_contra hn
      rw [erase_eq_of_notMem hn] at unique
      omega
    have := card_erase_of_mem hz
    have positive : 0 < ((bits x).erase 0).card := by omega
    obtain ⟨i, hi⟩ := card_pos.mp positive
    obtain ⟨i0, hi⟩ := mem_erase.mp hi
    have value := positive_value he (Nat.pos_of_ne_zero i0) (mem_filter.mp hi).2
    have xbit : x = (2 : ℕ) ^^^ 2 ^ i := by
      have cancel := congrArg (fun k => k ^^^ 2 ^ i) value
      simpa [Nat.xor_xor_cancel_right] using cancel
    have i2 : 2 ≤ i := by
      by_contra! hn
      have e : i = 1 := by omega
      subst i
      norm_num at xbit
      omega
    have form := xbit.trans (xor_two_power i2)
    have prime := (mem_filter.mp hz).2
    rw [pow_zero, Nat.xor_one_of_even he, form] at prime
    exact ⟨i, i2, form, prime⟩
  · rintro ⟨i, i2, form, prime⟩
    have il : i < (Nat.digits 2 x).length := by
      by_contra! hh
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
      have := Nat.lt_base_pow_length_digits (m := x) (by decide : 1 < 2)
      omega
    have zero_mem : 0 ∈ bits x := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by omega), ?_⟩
      rw [pow_zero, Nat.xor_one_of_even he, form]
      exact prime
    have bit_mem : i ∈ bits x := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr il, ?_⟩
      rw [form, ← xor_two_power i2, Nat.xor_xor_cancel_right]
      exact Nat.prime_two
    have subset : ({0, i} : Finset ℕ) ⊆ bits x := by
      intro j hj
      rcases mem_insert.mp hj with h | h
      · simpa [h] using zero_mem
      · simpa [mem_singleton.mp h] using bit_mem
    have lower := card_le_card subset
    rw [card_pair (by omega : 0 ≠ i)] at lower
    exact le_antisymm (even_bound he) lower

end EvenBitComplements

theorem OMA.solution : OMA.R_oeis_a322743_R1.H1 := fun _ _ he => EvenBitComplements.even_bound he
