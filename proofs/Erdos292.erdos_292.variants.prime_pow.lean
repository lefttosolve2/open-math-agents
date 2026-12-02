import FormalConjectures.ErdosProblems.«292»
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-
Copyright 2026 WZMStudio. Released under the Apache 2.0 license.

The underlying Erdős 292 assertion and the elementary denominator obstruction
are known mathematics. This file independently formalizes the stronger statement
for arbitrary finite positive denominators and any integer-valued unit-fraction sum.
The previous Left to Solve proof is credited in README; no mathematical priority
or first formalization of the original exact target is claimed.
-/

open Finset

namespace EgyptianFractionObstruction

/-- In an integral sum of distinct unit fractions with positive denominators,
each denominator divides the LCM of all the other denominators. -/
theorem denominator_dvd_lcm_erase (s : Finset ℕ)
    (hpos : ∀ d ∈ s, 0 < d) (z : ℤ)
    (hsum : ∑ d ∈ s, (d : ℚ)⁻¹ = z) {n : ℕ} (hn : n ∈ s) :
    n ∣ (s.erase n).lcm id := by
  have h := Finset.Rat.den_sum_dvd_lcm_den (s.erase n) (fun d : ℕ => (d : ℚ)⁻¹)
  rw [eq_sub_of_add_eq ((sum_erase_add s (fun d : ℕ => (d : ℚ)⁻¹) hn).trans hsum)] at h
  simp only [Rat.intCast_sub_den, Rat.inv_natCast_den_of_pos (hpos n hn)] at h
  have hlcm : (s.erase n).lcm (fun d => (d : ℚ)⁻¹.den) =
      (s.erase n).lcm id := by
    apply Finset.lcm_congr rfl
    intro d hd
    exact Rat.inv_natCast_den_of_pos (hpos d (mem_erase.1 hd).2)
  exact hlcm ▸ h

/-- Every prime power dividing a denominator also divides some other denominator.
Thus a unique strict maximum of a p-adic denominator valuation is impossible. -/
theorem prime_power_repeats (s : Finset ℕ) (hpos : ∀ d ∈ s, 0 < d)
    (z : ℤ) (hsum : ∑ d ∈ s, (d : ℚ)⁻¹ = z)
    {n p k : ℕ} (hn : n ∈ s) (hp : p.Prime) (hk : 0 < k) (hpn : p ^ k ∣ n) :
    ∃ d ∈ s.erase n, p ^ k ∣ d := by
  have hL := hpn.trans (denominator_dvd_lcm_erase s hpos z hsum hn)
  have hv := (hp.pow_dvd_iff_le_factorization
    (lcm_ne_zero_iff.2 fun d hd => (hpos d (mem_erase.1 hd).2).ne')).1 hL
  rw [factorization_lcm (fun d hd => (hpos d (mem_erase.1 hd).2).ne') p] at hv
  obtain ⟨d, hd, hkd⟩ := (Finset.le_sup_iff hk).1 hv
  exact ⟨d, hd, (hp.pow_dvd_iff_le_factorization
    (hpos d (mem_erase.1 hd).2).ne').2 hkd⟩

end EgyptianFractionObstruction

theorem OMA.solution : type_of% @Erdos292.erdos_292.variants.prime_pow := by
  rintro n ⟨s, hs, hn, hsum⟩ hw
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hw
  obtain ⟨d, hd, hdiv⟩ := EgyptianFractionObstruction.prime_power_repeats s
    (fun d hd => (mem_Icc.1 (hs hd)).1) 1
    (by simpa only [one_div, Int.cast_one] using hsum) hn hp hk dvd_rfl
  exact (mem_erase.1 hd).1 (le_antisymm
    (mem_Icc.1 (hs (mem_erase.1 hd).2)).2
    (Nat.le_of_dvd (mem_Icc.1 (hs (mem_erase.1 hd).2)).1 hdiv))
