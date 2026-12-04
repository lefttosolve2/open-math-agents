import OMAReductions.R_oeis_a081515_R1
import Mathlib

namespace OeisA081515R1H1
private def maskB : ℕ := 9159071991736492
private def primB : ℕ := 32589158477190044730

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 53 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 54).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 54).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 53) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 3480) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 53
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
      have hmle : n.minFac ≤ 53 := by
        by_contra hgt
        have hnext : 59 ≤ n.minFac := by
          have hgap : (List.range 5).all (fun k => !decide (54 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 54) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 54 + (n.minFac - 54) = n.minFac by omega] at hk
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
        have hql : q < 54 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)


private def qArr : Array ℕ := #[0, 0, 3, 7, 11, 17, 23, 29, 37, 47, 59, 67, 79, 97, 107, 127, 137, 157, 173, 191, 211, 233, 257, 277, 307, 331, 353, 379, 409, 439, 467, 499, 541, 563, 599, 631, 673, 709, 743, 787, 821, 863, 907, 947, 991, 1039, 1087, 1129, 1181, 1229, 1277, 1327, 1381, 1433, 1487, 1543, 1597, 1657, 1721, 1777, 1831, 1901, 1973, 2017, 2081, 2153, 2213, 2281, 2347, 2417, 2503]

private lemma okAll : (List.range 71).all (fun n =>
    if n < 2 then true
    else
      let tn := n * (n + 1) / 2
      let q := qArr[n]!
      decide (tn ≤ q) && decide (q ≤ 3480) && isPrime_small q &&
      (List.range (q - tn)).all (fun j =>
        let m := tn + j
        (List.range (n + 1)).any (fun r =>
          isPrime_small r && decide (m % r = 0) && decide (m + r < tn + n + 1)))) = true := by
  decide +kernel

end OeisA081515R1H1

theorem OMA.solution : OMA.R_oeis_a081515_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.mp OeisA081515R1H1.okAll n (List.mem_range.mpr (by omega))
  have hlt : ¬ (n < 2) := by omega
  simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨htnq, hqle⟩, hqp⟩, hallm⟩
  set tn := n * (n + 1) / 2
  set q := OeisA081515R1H1.qArr[n]!
  refine ⟨q, (OeisA081515R1H1.isPrime_small_iff q hqle).mp hqp, htnq, fun m hm1 hm2 => ?_⟩
  have hm := List.all_eq_true.mp hallm (m - tn) (List.mem_range.mpr (by omega))
  simp only [show tn + (m - tn) = m by omega, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨r, hrlt, ⟨hrp, hmod⟩, hsum⟩
  exact ⟨r, (OeisA081515R1H1.isPrime_small_iff r (by omega)).mp hrp,
    Nat.dvd_of_mod_eq_zero hmod, by omega, hsum⟩
