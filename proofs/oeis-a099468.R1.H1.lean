import OMAReductions.R_oeis_a099468_R1
import Mathlib

namespace OeisA099468R1H1
private def maskB : ℕ := 545925292
private def primB : ℕ := 6469693230

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 29 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 30).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 30).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 29) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 960) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 29
  · have h := List.all_eq_true.mp isPrime_small_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 29 := by
        by_contra hgt
        have hnext : 31 ≤ n.minFac := by
          have hgap : (List.range 1).all (fun k => !decide (30 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 30) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 30 + (n.minFac - 30) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primB := primB_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primB := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primB_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 30 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)


private def isTermSmall (n : ℕ) : Bool := n == 1 || n == 21 || n == 45 || n == 51 || n == 81 || n == 213 || n == 249 || n == 315

private lemma okAll : (List.range 401).all (fun n =>
    if n % 2 == 0 || isTermSmall n then true
    else (List.range 30).any (fun k =>
      let v := n + 2 * k * (k - 1)
      decide (v < 2 * n) && isPrime_small v)) = true := by decide +kernel

end OeisA099468R1H1

theorem OMA.solution : OMA.R_oeis_a099468_R1.H1 := by
  intro n hle hodd hgood
  by_cases ht : OeisA099468R1H1.isTermSmall n = true
  · simp only [OeisA099468R1H1.isTermSmall, Bool.or_eq_true, beq_iff_eq, or_assoc] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exfalso
    have h := List.all_eq_true.mp OeisA099468R1H1.okAll n (List.mem_range.mpr (by omega))
    have htf : OeisA099468R1H1.isTermSmall n = false := Bool.eq_false_iff.mpr ht
    have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
    have hm0 : (n % 2 == 0) = false := beq_false_of_ne (by omega)
    simp only [hm0, htf, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨k, _, hvlt, hpr⟩
    exact hgood k hvlt ((OeisA099468R1H1.isPrime_small_iff _ (by unfold OMA.S_oeis_a099468.m; omega)).mp hpr)
