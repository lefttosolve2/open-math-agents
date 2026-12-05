import OMAReductions.R_Erdos470_erdos_470_parts_ii_R4
import Mathlib

/-!
# Proof of Erdos470.erdos_470.parts.ii.R4.H1

Proves the general core-gap primitive weird criterion for arbitrary coprime products `m * t`:
1. Abundance: `σ(m * t) = σ(m) * σ(t) = 2 * m * t + E > 2 * m * t`.
2. Non-pseudoperfectness: if a subset `s ⊆ (m * t).properDivisors` summed to `m * t`, its
   complement `T` in `(m * t).properDivisors` would sum to `E`. Every `x ∈ T` satisfies
   `0 < x ≤ E < p` for every prime `p ∣ t`, so `Nat.Coprime x t`, hence `x ∣ m`, contradicting
   the subset-sum gap for `m.divisors`.
3. Primitivity: every proper divisor `d` of `m * t` divides `(m * t) / r` for some prime
   `r ∈ (m * t).primeFactors`, which is non-abundant by hypothesis; by `Nat.Abundant.of_dvd`,
   `d` is non-abundant, hence not weird.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R4.H1 := by
  intro m t E hm ht hcop hE hbal hprimes hgap hmax
  have hmt_pos : 0 < m * t := Nat.mul_pos hm ht
  have hσ : ∑ d ∈ (m * t).divisors, d = 2 * m * t + E := by
    rw [hcop.sum_divisors_mul, hbal]
  have hpd : ∑ d ∈ (m * t).properDivisors, d + m * t = ∑ d ∈ (m * t).divisors, d :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self.symm
  have hab : (m * t).Abundant := by
    change m * t < ∑ d ∈ (m * t).properDivisors, d
    linarith
  have hnp : ¬ (m * t).Pseudoperfect := by
    rintro ⟨_, s, hs, hsum⟩
    let T : Finset ℕ := (m * t).properDivisors \ s
    have hsd : ∑ d ∈ T, d + ∑ d ∈ s, d = ∑ d ∈ (m * t).properDivisors, d :=
      Finset.sum_sdiff hs
    have hTsum : ∑ d ∈ T, d = E := by linarith
    have hTsub : T ⊆ m.divisors := by
      intro x hx
      have hx_pd : x ∈ (m * t).properDivisors := (Finset.mem_sdiff.mp hx).1
      have hx_dvd : x ∣ m * t := (Nat.mem_properDivisors.mp hx_pd).1
      have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hx_dvd hmt_pos
      have hx_le : x ≤ E := by
        rw [← hTsum]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      have hxcop : Nat.Coprime x t := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne
        have hpx : p ∣ x := dvd_trans hpgcd (Nat.gcd_dvd_left x t)
        have hpt : p ∣ t := dvd_trans hpgcd (Nat.gcd_dvd_right x t)
        have hp_mem : p ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpt, ht.ne'⟩
        have hEp : E < p := hprimes p hp_mem
        have hple : p ≤ x := Nat.le_of_dvd hx_pos hpx
        omega
      have hxm : x ∣ m := hxcop.dvd_of_dvd_mul_right hx_dvd
      exact Nat.mem_divisors.mpr ⟨hxm, hm.ne'⟩
    exact hgap T hTsub hTsum
  refine ⟨⟨hab, hnp⟩, ?_⟩
  intro d hd hdw
  have hdab : d.Abundant := hdw.1
  obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp hd
  let q : ℕ := (m * t) / d
  have hq_mul : d * q = m * t := Nat.mul_div_cancel' hd_dvd
  have hq_ne1 : q ≠ 1 := by
    intro hq1
    rw [hq1, mul_one] at hq_mul
    omega
  obtain ⟨r, hr, hrq⟩ := Nat.exists_prime_and_dvd hq_ne1
  have hr_dvd : r ∣ m * t := hq_mul ▸ dvd_mul_of_dvd_right hrq d
  have hr_mem : r ∈ (m * t).primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hr_dvd, hmt_pos.ne'⟩
  have hd_dvd_div : d ∣ (m * t) / r := by
    obtain ⟨k, hk⟩ := hrq
    refine ⟨k, ?_⟩
    have hmul : (m * t) = r * (d * k) := by
      calc m * t = d * q := hq_mul.symm
        _ = d * (r * k) := by rw [hk]
        _ = r * (d * k) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ hr.pos]
  have hdiv_ne : (m * t) / r ≠ 0 := by
    have hr_le : r ≤ m * t := Nat.le_of_dvd hmt_pos hr_dvd
    exact (Nat.div_pos hr_le hr.pos).ne'
  have hdiv_ab : ((m * t) / r).Abundant := Nat.Abundant.of_dvd hdab hd_dvd_div hdiv_ne
  have hdiv_pd : ∑ a ∈ ((m * t) / r).properDivisors, a + (m * t) / r =
      ∑ a ∈ ((m * t) / r).divisors, a :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self.symm
  have hdiv_le : ∑ a ∈ ((m * t) / r).divisors, a ≤ 2 * ((m * t) / r) := hmax r hr_mem
  change (m * t) / r < ∑ a ∈ ((m * t) / r).properDivisors, a at hdiv_ab
  omega
