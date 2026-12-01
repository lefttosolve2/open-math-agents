import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R3
import Mathlib

/-!
# Four exclusions for the exponent of two in unitary perfect numbers

The balance-equation argument follows @ReSparkOS's proofs for `k = 443` and `k = 449`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R3.H3 := by
  refine ⟨0, ?_⟩
  rintro n hn hrepeat ⟨k, hk, hclass⟩
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hprime := Nat.prime_of_mem_primeFactors hr
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hle =>
      hr3 ((hrepeat r).mp ⟨hprime, hr2, (hprime.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3 : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hrepeat 3).mpr rfl).2.2
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  obtain ⟨hP, hbalance⟩ := kernel_balance_one hn h3mem (by decide) hsimple
  have hK := prime_dvd_prime_pow (e := n.factorization 3) Nat.prime_three
  obtain ⟨fromSucc, fromPower, uniqueSucc, _, _, noSquareSucc, _, _⟩ :=
    facts hP hK hbalance
  have outsideThree {q : ℕ} (hq : q ≠ 3) : q ∉ ({3} : Finset ℕ) :=
    fun h => hq (Finset.mem_singleton.mp h)
  have rootDvd {d q : ℕ} (hd : n.factorization 2 % (2 * d) = d)
      (hq : (2 : ZMod q) ^ d + 1 = 0) : q ∣ 2 ^ n.factorization 2 + 1 := by
    have hdvd : q ∣ 2 ^ d + 1 := (ZMod.natCast_eq_zero_iff (2 ^ d + 1) q).mp (by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hq)
    exact hdvd.trans (two_pow_add_one_dvd_of_odd_mul hd)
  rw [← Nat.factorization_def n Nat.prime_two] at hclass
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · have hp := fromPower 164449 (by norm_num) (by decide) (outsideThree (by decide))
      (rootDvd (d := 4568) hclass (by reduce_mod_char))
    exact noSquareSucc 5 (by norm_num) (by decide) (outsideThree (by decide))
      164449 hp (by norm_num)
  · have hp := fromPower 16180193 (by norm_num) (by decide) (outsideThree (by decide))
      (rootDvd (d := 4856) hclass (by reduce_mod_char))
    have hq := fromSucc 2696699 (by norm_num) (by decide) (outsideThree (by decide))
      16180193 hp (by norm_num)
    exact noSquareSucc 5 (by norm_num) (by decide) (outsideThree (by decide))
      2696699 hq (by norm_num)
  · have hp := fromPower 39233 (by norm_num) (by decide) (outsideThree (by decide))
      (rootDvd (d := 4904) hclass (by reduce_mod_char))
    have h13 := fromSucc 13 (by norm_num) (by decide) (outsideThree (by decide))
      39233 hp (by norm_num)
    have h503 := fromSucc 503 (by norm_num) (by decide) (outsideThree (by decide))
      39233 hp (by norm_num)
    have heq := uniqueSucc 7 (by norm_num) (by decide) (outsideThree (by decide))
      13 h13 503 h503 (by norm_num) (by norm_num)
    exact (by decide : (13 : ℕ) ≠ 503) heq
  · have hp := fromPower 2522977 (by norm_num) (by decide) (outsideThree (by decide))
      (rootDvd (d := 5128) hclass (by reduce_mod_char))
    have hq := fromSucc 1261489 (by norm_num) (by decide) (outsideThree (by decide))
      2522977 hp (by norm_num)
    have hr := fromSucc 1249 (by norm_num) (by decide) (outsideThree (by decide))
      1261489 hq (by norm_num)
    exact noSquareSucc 5 (by norm_num) (by decide) (outsideThree (by decide))
      1249 hr (by norm_num)
