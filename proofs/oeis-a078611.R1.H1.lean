import OMAReductions.R_oeis_a078611_R1
import Mathlib

namespace OeisA078611R1H1
private def maskB : ℕ := 2693408940
private def primB : ℕ := 200560490130

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 31 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 32).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 32).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 31) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 1368) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 31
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
      have hmle : n.minFac ≤ 31 := by
        by_contra hgt
        have hnext : 37 ≤ n.minFac := by
          have hgap : (List.range 5).all (fun k => !decide (32 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 32) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 32 + (n.minFac - 32) = n.minFac by omega] at hk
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
        have hql : q < 32 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)


private lemma okAll : (List.range 501).all (fun p =>
    if p ≤ 3 || !isPrime_small p then true
    else (List.range p).any (fun k =>
      decide (0 < k) && isPrime_small (p - k) && isPrime_small (p + k))) = true := by
  decide +kernel

end OeisA078611R1H1

theorem OMA.solution : OMA.R_oeis_a078611_R1.H1 := by
  intro p hp hgt hle
  have h := List.all_eq_true.mp OeisA078611R1H1.okAll p (List.mem_range.mpr (by omega))
  have hps : OeisA078611R1H1.isPrime_small p = true := (OeisA078611R1H1.isPrime_small_iff p (by omega)).mpr hp
  have hcond : (decide (p ≤ 3) || !OeisA078611R1H1.isPrime_small p) = false := by
    rw [hps]; simp [decide_eq_false (by omega : ¬ p ≤ 3)]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨k, hklt, ⟨hkpos, hp1⟩, hp2⟩
  exact ⟨k, hkpos, hklt,
    (OeisA078611R1H1.isPrime_small_iff _ (by omega)).mp hp1,
    (OeisA078611R1H1.isPrime_small_iff _ (by omega)).mp hp2⟩
