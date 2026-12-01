import OMAReductions.R_oeis_a090680_R1
import Mathlib
import Mathlib.Tactic.IntervalCases

/-!
Every `2 <= n <= 100` has a prime strictly between `n` and `n + A033677 n`.
For each `n` the value of the noncomputable `A033677 n` is pinned by an
`sInf` sandwich (`A033677_eq`), the divisor minimality being a `decide`
check over `Nat.divisors n`; the prime witness then closes by `decide`.
Witnesses computed on 30 Nov 2026; the largest prime needed is 101.
-/

open OMA.S_oeis_a090680

namespace OMA.A090680

lemma A033677_eq (n d : ℕ) (hn : 2 ≤ n) (hd : d ∣ n) (hdd : n ≤ d * d)
    (hmin : ∀ e ∈ Nat.divisors n, e < d → e * e < n) : A033677 n = d := by
  have hn0 : n ≠ 0 := by omega
  have hne : ({d : ℕ | d ∣ n ∧ n ≤ d * d} : Set ℕ).Nonempty :=
    ⟨n, dvd_refl n, by nlinarith [Nat.le_mul_self n]⟩
  have hbdd : BddBelow ({d : ℕ | d ∣ n ∧ n ≤ d * d} : Set ℕ) :=
    ⟨0, fun _ _ => Nat.zero_le _⟩
  have hmem : (d : ℕ) ∈ {d : ℕ | d ∣ n ∧ n ≤ d * d} := ⟨hd, hdd⟩
  have h1 : sInf {d : ℕ | d ∣ n ∧ n ≤ d * d} ≤ d := csInf_le hbdd hmem
  have h2 : d ≤ sInf {d : ℕ | d ∣ n ∧ n ≤ d * d} :=
    le_csInf hne fun e he => by
      have he0 : e ≠ 0 := by
        rcases Nat.eq_zero_or_pos e with h | h
        · rw [h] at he
          obtain ⟨c, hc⟩ := he.1
          omega
        · omega
      have hmem' : e ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨he.1, hn0⟩
      by_contra hlt
      have hsq : e * e < n := hmin e hmem' (by omega)
      exact Nat.lt_irrefl (e * e) (Nat.lt_of_lt_of_le hsq he.2)
  exact le_antisymm h1 h2

end OMA.A090680

theorem OMA.solution : OMA.R_oeis_a090680_R1.H1 := by
  intro n hn0 hn1
  interval_cases n
  · exact ⟨3, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 2) (d := 2) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨5, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 3) (d := 3) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨5, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 4) (d := 2) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨7, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 5) (d := 5) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨7, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 6) (d := 3) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨11, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 7) (d := 7) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨11, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 8) (d := 4) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨11, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 9) (d := 3) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨11, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 10) (d := 5) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨13, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 11) (d := 11) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨13, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 12) (d := 4) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨17, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 13) (d := 13) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨17, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 14) (d := 7) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨17, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 15) (d := 5) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨17, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 16) (d := 4) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨19, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 17) (d := 17) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨19, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 18) (d := 6) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨23, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 19) (d := 19) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨23, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 20) (d := 5) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨23, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 21) (d := 7) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨23, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 22) (d := 11) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨29, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 23) (d := 23) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨29, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 24) (d := 6) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨29, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 25) (d := 5) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨29, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 26) (d := 13) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨29, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 27) (d := 9) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨29, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 28) (d := 7) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨31, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 29) (d := 29) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨31, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 30) (d := 6) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨37, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 31) (d := 31) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨37, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 32) (d := 8) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨37, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 33) (d := 11) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨37, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 34) (d := 17) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨37, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 35) (d := 7) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨37, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 36) (d := 6) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨41, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 37) (d := 37) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨41, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 38) (d := 19) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨41, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 39) (d := 13) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨41, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 40) (d := 8) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨43, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 41) (d := 41) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨43, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 42) (d := 7) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨47, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 43) (d := 43) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨47, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 44) (d := 11) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨47, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 45) (d := 9) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨47, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 46) (d := 23) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨53, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 47) (d := 47) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨53, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 48) (d := 8) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨53, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 49) (d := 7) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨53, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 50) (d := 10) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨53, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 51) (d := 17) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨53, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 52) (d := 13) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨59, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 53) (d := 53) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨59, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 54) (d := 9) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨59, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 55) (d := 11) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨59, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 56) (d := 8) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨59, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 57) (d := 19) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨59, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 58) (d := 29) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨61, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 59) (d := 59) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨61, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 60) (d := 10) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨67, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 61) (d := 61) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨67, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 62) (d := 31) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨67, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 63) (d := 9) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨67, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 64) (d := 8) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨67, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 65) (d := 13) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨67, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 66) (d := 11) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨71, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 67) (d := 67) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨71, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 68) (d := 17) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨71, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 69) (d := 23) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨71, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 70) (d := 10) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨73, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 71) (d := 71) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨73, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 72) (d := 9) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨79, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 73) (d := 73) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨79, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 74) (d := 37) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨79, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 75) (d := 15) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨79, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 76) (d := 19) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨79, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 77) (d := 11) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨79, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 78) (d := 13) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨83, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 79) (d := 79) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨83, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 80) (d := 10) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨83, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 81) (d := 9) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨83, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 82) (d := 41) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨89, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 83) (d := 83) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨89, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 84) (d := 12) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨89, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 85) (d := 17) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨89, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 86) (d := 43) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨89, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 87) (d := 29) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨89, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 88) (d := 11) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨97, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 89) (d := 89) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨97, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 90) (d := 10) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨97, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 91) (d := 13) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨97, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 92) (d := 23) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨97, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 93) (d := 31) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨97, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 94) (d := 47) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨97, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 95) (d := 19) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨97, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 96) (d := 12) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨101, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 97) (d := 97) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨101, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 98) (d := 14) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨101, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 99) (d := 11) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩

  · exact ⟨101, by decide, by omega, by
      rw [OMA.A090680.A033677_eq (n := 100) (d := 10) (by omega) (by decide)
        (by nlinarith) (by decide)]
      decide⟩
