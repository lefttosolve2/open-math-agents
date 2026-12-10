import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H2_R41
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

lemma epos {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p := by
  have h : p ∈ n.factorization.support := by
    rw [Nat.support_factorization]; exact hp
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPm := Nat.mem_primeFactors.mp hP
  have hPprime : P.Prime := hPm.1
  have hPdvd : P ∣ n := hPm.2.1
  have hprod := prod_eq_two_mul hn
  have hPprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hPdvd 2
  obtain ⟨r, hrS, hrdiv⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two] at hrdiv
    rwa [add_comm] at hrdiv
  · right
    refine ⟨r, hrS, hr2, ?_, hrdiv⟩
    have hrprime : r.Prime := (Nat.mem_primeFactors.mp hrS).1
    have he1 : 1 ≤ n.factorization r := epos hrS
    by_contra hlt
    have heq : n.factorization r = 1 := by omega
    rw [heq, pow_one] at hrdiv
    have hrge : 3 ≤ r := by
      have h := hrprime.two_le
      omega
    have hrle : r ≤ P := hmax r hrS
    have hrne : r ≠ P := by
      intro h
      rw [h] at hrdiv
      obtain ⟨k, hk⟩ := hrdiv
      rcases k with _ | k
      · simp at hk
      · rw [Nat.mul_succ] at hk
        have h1 : P ∣ 1 := ⟨k, by omega⟩
        have hle := Nat.le_of_dvd one_pos h1
        have hge := hPprime.two_le
        omega
    have hPeq : P = r + 1 := by
      have hle1 : r + 1 ≤ P := by omega
      have hle2 : P ≤ 1 + r := Nat.le_of_dvd (by omega) hrdiv
      omega
    have hPodd : Odd P := hPprime.odd_of_ne_two (by omega)
    have hrodd : Odd r := hrprime.odd_of_ne_two hr2
    obtain ⟨a, ha⟩ := hPodd
    obtain ⟨b, hb⟩ := hrodd
    omega
