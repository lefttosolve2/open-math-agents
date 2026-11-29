import OMAReductions.R_oeis_a227760_R1_H1_R1
import Mathlib

/-!
No such `k` exists. Write `k = 2 ^ a * m` with `m` odd. The divisor sum is multiplicative and
`2 k - 1` is odd, so the divisor sum of `m` is odd. All divisors of `m` are odd, so that sum has
the parity of the number of divisors, and pairing `d` with `m / d` shows this number is even
unless `m` is a square. Hence `k` is a square (`a` even) or twice a square (`a` odd).
-/

namespace OddDivisorParity

/-- For odd `m`, the divisor sum of `m` is congruent mod 2 to the number of divisors. -/
private theorem sum_cast (m : ℕ) (hm : Odd m) :
    ((∑ d ∈ m.divisors, d : ℕ) : ZMod 2) = ∑ _d ∈ m.divisors, (1 : ZMod 2) := by
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : Odd d := Odd.of_dvd_nat hm (Nat.dvd_of_mem_divisors hd)
  exact (ZMod.natCast_eq_one_iff_odd).mpr hd'

/-- Pairing `d ↔ m / d` away from a possible square root. -/
private theorem pair_sum (m : ℕ) (s : Finset ℕ) (hs : ∀ d ∈ s, d ∣ m ∧ d * d ≠ m)
    (hclosed : ∀ d ∈ s, m / d ∈ s) (hm : 0 < m) : ∑ _d ∈ s, (1 : ZMod 2) = 0 := by
  refine Finset.sum_involution (fun d _ => m / d) ?_ ?_ ?_ ?_
  · intro d _; decide
  · intro d hd _ h
    obtain ⟨hdvd, hne⟩ := hs d hd
    have hmul := Nat.mul_div_cancel' hdvd
    rw [h] at hmul
    exact hne hmul
  · intro d hd; exact hclosed d hd
  · intro d hd
    obtain ⟨hdvd, _⟩ := hs d hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
    exact Nat.div_div_self hdvd hm.ne'

theorem nonsquare (m : ℕ) (hm : Odd m) (hsq : ¬ IsSquare m) : Even (∑ d ∈ m.divisors, d) := by
  have hpos : 0 < m := hm.pos
  have h := sum_cast m hm
  rw [pair_sum m m.divisors (fun d hd => ⟨Nat.dvd_of_mem_divisors hd, fun e => hsq ⟨d, e.symm⟩⟩)
    (fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hpos.ne'⟩)
    hpos] at h
  exact (ZMod.natCast_eq_zero_iff_even).mp h

theorem square (r : ℕ) (hm : Odd (r * r)) : Odd (∑ d ∈ (r * r).divisors, d) := by
  have hpos : 0 < r * r := hm.pos
  have hr : r ∈ (r * r).divisors := Nat.mem_divisors.mpr ⟨Dvd.intro r rfl, hpos.ne'⟩
  have h := sum_cast (r * r) hm
  have e : ∑ _d ∈ (r * r).divisors, (1 : ZMod 2) =
      1 + ∑ _d ∈ (r * r).divisors.erase r, (1 : ZMod 2) :=
    (Finset.add_sum_erase _ (fun _ => (1 : ZMod 2)) hr).symm
  rw [e, pair_sum (r * r) ((r * r).divisors.erase r) ?_ ?_ hpos,
    add_zero] at h
  · exact (ZMod.natCast_eq_one_iff_odd).mp h
  · intro d hd
    rw [Finset.mem_erase] at hd
    refine ⟨Nat.dvd_of_mem_divisors hd.2, fun e => hd.1 ?_⟩
    exact Nat.mul_self_inj.mp e
  · intro d hd
    rw [Finset.mem_erase] at hd ⊢
    have hdvd := Nat.dvd_of_mem_divisors hd.2
    refine ⟨fun e => hd.1 ?_, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hpos.ne'⟩⟩
    have h1 : r * r = d * r := by
      conv_lhs => rw [← Nat.mul_div_cancel' hdvd, e]
    have hr0 : 0 < r := Nat.pos_of_mul_pos_right hpos
    exact (Nat.eq_of_mul_eq_mul_right hr0 h1).symm

end OddDivisorParity

open OddDivisorParity in
theorem OMA.solution : OMA.R_oeis_a227760_R1_H1_R1.H1 := by
  intro k hk hs h1 h2
  exfalso
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  have hcop : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hm)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at hs
  have hodd : Odd (ArithmeticFunction.sigma 1 (2 ^ a) * ArithmeticFunction.sigma 1 m) := by
    rw [hs]; exact ⟨2 ^ a * m - 1, by omega⟩
  have hsm : Odd (∑ d ∈ m.divisors, d) := by
    have := (Nat.odd_mul.mp hodd).2
    rwa [ArithmeticFunction.sigma_one_apply] at this
  have hmsq : IsSquare m := by
    by_contra hns
    exact (Nat.not_odd_iff_even.mpr (nonsquare m hm hns)) hsm
  obtain ⟨r, rfl⟩ := hmsq
  rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
  · exact h1 ⟨2 ^ b * r, by ring⟩
  · exact h2 ⟨2 ^ b * r, by ring⟩
