import OMAStatements.S_mo_452076
import Mathlib

/-!
Write `H(n/d) = ∑_{i ≤ n/d} 1/i = ∑_{k ≤ n, d ∣ k} d/k` (put `k = d i`), swap the two sums, and
note that the divisors of `n` dividing `k` are the divisors of `gcd(n, k)`:
`∑_{d ∣ n} μ(d) H(n/d) = ∑_{k ≤ n} (1/k) ∑_{d ∣ gcd(n,k)} d μ(d) = ∑_{k ≤ n} a(gcd(n,k))/k`.
-/

open OMA.S_mo_452076
open ArithmeticFunction Finset

namespace PF12_mo_452076

theorem H_eq (n d : ℕ) (hd : d ∣ n) (hd0 : 0 < d) :
    H (n / d) = ∑ k ∈ (Icc 1 n).filter (fun k => d ∣ k), (d : ℚ) / k := by
  unfold H
  have himg : (Icc 1 (n / d)).image (fun i => d * i) = (Icc 1 n).filter (fun k => d ∣ k) := by
    ext k
    simp only [mem_image, mem_Icc, mem_filter]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d i⟩
      have := Nat.mul_le_mul_left d hi2
      rwa [Nat.mul_div_cancel' hd] at this
    · rintro ⟨⟨hk1, hk2⟩, ⟨i, rfl⟩⟩
      refine ⟨i, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos i with rfl | h
        · simp at hk1
        · exact h
      · rw [Nat.le_div_iff_mul_le hd0, mul_comm]
        exact hk2
  rw [← himg, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd0 h)]
  refine sum_congr rfl fun i _ => ?_
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  push_cast
  field_simp

end PF12_mo_452076

open PF12_mo_452076

theorem OMA.solution : type_of% @OMA.S_mo_452076.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  rw [sum_congr rfl fun d hd => by
    rw [H_eq n d (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd), mul_sum]]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
  have hdiv : n.divisors.filter (fun d => d ∣ k) = (Nat.gcd n k).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left hn0⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨h1, hn0⟩, h2⟩
  rw [← sum_filter, hdiv, a]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun d _ => ?_
  ring
