import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1
import Mathlib

/-
For the cyclic Frobenius kernel criterion in Kourovka 20.51, a prime kernel is
always sufficient. A composite kernel forces its odd complement order `d` to
satisfy `5 * d + 4 ≤ t`. The finite certificate covers all primes through 5000.
The two remaining cases ask only for small complements when every prime kernel
has been ruled out.
-/

namespace OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1_H1_R1

private theorem prime_kernel {t d : ℕ} (h : (d * (t - d) + 1).Prime) :
    ∀ r : ℕ, r.Prime → r ∣ d * (t - d) + 1 → d ∣ r - 1 := by
  intro r hr hdiv
  have eq := ((Nat.dvd_prime h).mp hdiv).resolve_left hr.ne_one
  rw [eq, Nat.add_sub_cancel]
  exact dvd_mul_right d (t - d)

/-- A composite admissible kernel has two prime factors at least `2 * d + 1`,
counting multiplicity. -/
theorem composite_complement_bound {t d : ℕ} (ht : Odd t) (hd : Odd d)
    (hd₁ : 1 < d) (hdt : d < t) (hc : ¬ (d * (t - d) + 1).Prime)
    (hres : ∀ r : ℕ, r.Prime → r ∣ d * (t - d) + 1 → d ∣ r - 1) :
    5 * d + 4 ≤ t := by
  let N := d * (t - d) + 1
  have hn : 1 < N := by
    dsimp only [N]
    have := Nat.mul_pos (show 0 < d by omega) (show 0 < t - d by omega)
    omega
  have heven : Even (t - d) := (Nat.even_sub' hdt.le).2 ⟨fun _ => hd, fun _ => ht⟩
  have hodd : Odd N := (heven.mul_left d).add_one
  have factor_bound (r : ℕ) (hr : r.Prime) (hrN : r ∣ N) : 2 * d + 1 ≤ r := by
    have hodd_r : Odd r := by
      apply hr.odd_of_ne_two
      rintro rfl
      rw [Nat.odd_iff] at hodd
      have hmod := Nat.mod_eq_zero_of_dvd hrN
      omega
    obtain ⟨k, hk⟩ := hres r hr hrN
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k
      · simp at hk
        have := hr.two_le
        omega
      · simp at hk
        rw [Nat.odd_iff] at hd hodd_r
        omega
    have hmul := Nat.mul_le_mul_left d hk2
    rw [Nat.mul_comm d 2] at hmul
    omega
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrN : r ∣ N := Nat.minFac_dvd N
  obtain ⟨m, hm⟩ := Nat.minFac_dvd N
  have hm₁ : m ≠ 1 := by
    rintro rfl
    have hc' : ¬ N.Prime := hc
    rw [hm, mul_one] at hc'
    exact hc' hr
  have hm₀ : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm
  let s := m.minFac
  have hs : s.Prime := Nat.minFac_prime hm₁
  have hsm : s ∣ m := Nat.minFac_dvd m
  have hsN : s ∣ N := by
    rw [hm]
    exact hsm.mul_left r
  have hprod : (2 * d + 1) * (2 * d + 1) ≤ N := by
    rw [hm]
    exact Nat.mul_le_mul (factor_bound r hr hrN)
      ((factor_bound s hs hsN).trans (Nat.le_of_dvd hm₀ hsm))
  have hmul : d * (4 * d + 4) ≤ d * (t - d) := by
    dsimp only [N] at hprod
    nlinarith only [hprod]
  have := Nat.le_of_mul_le_mul_left hmul (show 0 < d by omega)
  omega

private def primeFlag (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n.minFac = n)

private theorem primeFlag_eq_true (n : ℕ) : primeFlag n = true ↔ n.Prime := by
  simp only [primeFlag, decide_eq_true_eq, Nat.prime_def_minFac]

private def verifySmall (t : ℕ) : Bool :=
  decide (t ≤ 3) || !primeFlag t ||
    (List.range 18).any fun j =>
      let d := 2 * j + 3
      decide (d < t) && primeFlag (d * (t - d) + 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem finite_certificate (block : Fin 20) :
    (List.range 256).all (fun i => verifySmall (256 * block.val + i)) = true := by
  fin_cases block <;> decide +kernel

private theorem finite_case {t : ℕ} (ht : t.Prime) (hgt : 3 < t) (hle : t ≤ 5000) :
    ∃ d : ℕ, 1 < d ∧ Odd d ∧ d < t ∧ (d * (t - d) + 1).Prime := by
  have hblock := finite_certificate ⟨t / 256, by omega⟩
  have hi := List.all_eq_true.mp hblock (t % 256) (List.mem_range.mpr (by omega))
  change verifySmall (256 * (t / 256) + t % 256) = true at hi
  rw [Nat.div_add_mod] at hi
  have notPrime (n : ℕ) : (!primeFlag n) = true ↔ ¬ n.Prime := by
    rw [Bool.not_eq_true', ← not_iff_not.mpr (primeFlag_eq_true n), Bool.not_eq_true]
  simp only [verifySmall, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, List.mem_range, notPrime, primeFlag_eq_true] at hi
  rcases hi with (h | h) | ⟨j, _, hlt, hp⟩
  · omega
  · exact (h ht).elim
  · refine ⟨2 * j + 3, by omega, ⟨j + 1, by omega⟩, hlt, hp⟩

/-- In the `1 mod 3` class, search for a small complement only when every
possible prime kernel fails. -/
def H1 : Prop :=
  ∀ t : ℕ, t.Prime → 5000 < t → t % 3 = 1 →
    (∀ d : ℕ, 1 < d → Odd d → d < t → ¬ (d * (t - d) + 1).Prime) →
    ∃ d : ℕ, 1 < d ∧ Odd d ∧ 5 * d + 4 ≤ t ∧
      ∀ r : ℕ, r.Prime → r ∣ d * (t - d) + 1 → d ∣ r - 1

/-- The corresponding small-complement search in the `2 mod 3` class. -/
def H2 : Prop :=
  ∀ t : ℕ, t.Prime → 5000 < t → t % 3 = 2 →
    (∀ d : ℕ, 1 < d → Odd d → d < t → ¬ (d * (t - d) + 1).Prime) →
    ∃ d : ℕ, 1 < d ∧ Odd d ∧ 5 * d + 4 ≤ t ∧
      ∀ r : ℕ, r.Prime → r ∣ d * (t - d) + 1 → d ∣ r - 1

theorem main : H1 → H2 → OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1.H1 := by
  intro caseOne caseTwo t ht hgt
  by_cases hle : t ≤ 5000
  · obtain ⟨d, hd, ho, hdt, hp⟩ := finite_case ht hgt hle
    exact ⟨d, hd, ho, hdt, prime_kernel hp⟩
  by_cases hprime : ∃ d : ℕ, 1 < d ∧ Odd d ∧ d < t ∧ (d * (t - d) + 1).Prime
  · obtain ⟨d, hd, ho, hdt, hp⟩ := hprime
    exact ⟨d, hd, ho, hdt, prime_kernel hp⟩
  have noPrime (d : ℕ) (hd : 1 < d) (ho : Odd d) (hdt : d < t) :
      ¬ (d * (t - d) + 1).Prime := fun hp => hprime ⟨d, hd, ho, hdt, hp⟩
  have hmod : t % 3 ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime ht).mp (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
  have solve : ∃ d : ℕ, 1 < d ∧ Odd d ∧ 5 * d + 4 ≤ t ∧
      ∀ r : ℕ, r.Prime → r ∣ d * (t - d) + 1 → d ∣ r - 1 := by
    by_cases h : t % 3 = 1
    · exact caseOne t ht (by omega) h noPrime
    · exact caseTwo t ht (by omega) (by omega) noPrime
  obtain ⟨d, hd, ho, hsmall, hres⟩ := solve
  exact ⟨d, hd, ho, by omega, hres⟩

end OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1_H1_R1
