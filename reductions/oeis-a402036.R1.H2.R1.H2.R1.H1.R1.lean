import OMAReductions.R_oeis_a402036_R1_H2_R1_H2_R1

/-!
An even seed returns to even parity in one step or, if its first successor
is an odd nonsquare, in two. A strict decrease then allows strong induction
on even seeds, and equality gives a cycle. An even first successor requires
the seed's odd part to be a square. Prime-square successors reach zero, and
a factored divisor-sum certificate checks the finite initial range.
-/

namespace OMA.R_oeis_a402036_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a402036
open OMA.R_oeis_a402036_R1_H2_R1_H2_R1 (chowla_even_of_odd_not_square)
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private abbrev Periodic (n : ℕ) : Prop :=
  ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n

private theorem shift_periodic {n t : ℕ} (h : Periodic (chowla^[t] n)) : Periodic n := by
  obtain ⟨i, p, hp, he⟩ := h
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at he
  exact ⟨i + t, p, hp, by simpa only [show i + t + p = i + p + t by omega] using he⟩

private theorem zero_periodic : Periodic 0 := ⟨0, 1, by decide, by simp [chowla]⟩

private theorem sigma_chowla {n : ℕ} (hn : 1 < n) : σ 1 n = chowla n + n + 1 := by
  have he : n.properDivisors.filter (1 < ·) = n.properDivisors.erase 1 := by
    ext d
    simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨by omega, h⟩
    · rintro ⟨h, h'⟩
      have := Nat.pos_of_mem_properDivisors h'
      exact ⟨h', by omega⟩
  change σ 1 n = (∑ d ∈ n.properDivisors.filter (1 < ·), d) + n + 1
  rw [he, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hh := sum_erase_add n.properDivisors id (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  change (∑ x ∈ n.properDivisors.erase 1, x) + 1 = ∑ x ∈ n.properDivisors, x at hh
  omega

private theorem odd_part_square {n : ℕ} (hn : 1 < n) (he : Even n)
    (hc : Even (chowla n)) : IsSquare (ordCompl[2] n) := by
  let m := ordCompl[2] n
  have hm : Odd m := Nat.not_even_iff_odd.mp fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : n ≠ 0) (even_iff_two_dvd.mp h)
  change IsSquare m
  by_contra hs
  have hm1 : 1 < m := by
    have hm0 := Nat.ordCompl_pos 2 (by omega : n ≠ 0)
    by_contra! h
    have h1 : m = 1 := by change 0 < m at hm0; omega
    exact hs ⟨1, by simp [h1]⟩
  have hcm := chowla_even_of_odd_not_square hm hs
  have hsm : Even (σ 1 m) := by
    rw [sigma_chowla hm1, Nat.even_iff]
    have hc0 := Nat.even_iff.mp hcm
    have hm0 := Nat.odd_iff.mp hm
    omega
  have hsc : σ 1 n = σ 1 (2 ^ n.factorization 2) * σ 1 m := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n 2]
    exact isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_ordCompl Nat.prime_two (by omega : n ≠ 0)).pow_left _)
  have hsn : Even (σ 1 n) := hsc.symm ▸ hsm.mul_left _
  have h0 := Nat.even_iff.mp hsn
  rw [sigma_chowla hn] at h0
  have h1 := Nat.even_iff.mp he
  have h2 := Nat.even_iff.mp hc
  omega

private theorem prime_square_periodic {p : ℕ} (hp : p.Prime) : Periodic (p ^ 2) := by
  have hσ₁ : σ 1 p = 1 + p := by
    rw [← pow_one p, sigma_one_apply_prime_pow hp]
    simp [sum_range_succ]
  have hσ₂ : σ 1 (p ^ 2) = 1 + p + p ^ 2 := by
    rw [sigma_one_apply_prime_pow hp]
    simp [sum_range_succ]
  have hp2 := hp.two_le
  have h₁ := sigma_chowla hp.one_lt
  have h₂ := sigma_chowla (n := p ^ 2) (by nlinarith)
  have hzero : chowla p = 0 := by omega
  have hstep : chowla (p ^ 2) = p := by omega
  apply shift_periodic (t := 2)
  simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply, hstep, hzero]
    using zero_periodic

private def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let ps := n.primeFactorsList
    ∏ p ∈ ps.toFinset, ∑ i ∈ range (ps.count p + 1), p ^ i

private theorem sigmaFast_eq (n : ℕ) : sigmaFast n = σ 1 n := by
  by_cases hn : n = 0
  · simp [hn, sigmaFast]
  · simp only [sigmaFast, if_neg hn, Nat.toFinset_factors, Nat.primeFactorsList_count_eq]
    rw [sigma_one_apply, Nat.sum_divisors hn]

private def chowlaFast (n : ℕ) : ℕ := sigmaFast n - n - 1

private theorem chowlaFast_eq : chowlaFast = chowla := by
  funext n
  by_cases hn : 1 < n
  · rw [chowlaFast, sigmaFast_eq, sigma_chowla hn]
    omega
  · interval_cases n <;> decide +kernel

private def meeting : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, s, f =>
      if s = f then true else meeting fuel (chowlaFast s) (chowlaFast (chowlaFast f))

private theorem meeting_sound (fuel n k : ℕ) (hk : 0 < k)
    (h : meeting fuel (chowla^[k] n) (chowla^[k + k] n) = true) : Periodic n := by
  induction fuel generalizing k with
  | zero => simp [meeting] at h
  | succ fuel ih =>
    by_cases he : chowla^[k] n = chowla^[k + k] n
    · exact ⟨k, k, hk, he.symm⟩
    · simp only [meeting, if_neg he, chowlaFast_eq] at h
      apply ih (k + 1) (by omega)
      rw [show k + 1 + (k + 1) = k + k + 1 + 1 by omega]
      simpa only [Function.iterate_succ_apply'] using h

private def check (n : ℕ) : Bool := meeting 24 (chowlaFast n) (chowlaFast (chowlaFast n))

private def block (j : ℕ) : Bool := (List.range' (64 * j) 64).all check

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
private theorem blocks_checked (j : ℕ) (hj : j < 64) : block j = true := by
  interval_cases j <;> decide +kernel

private theorem small_periodic {n : ℕ} (hn : n < 4096) : Periodic n := by
  have hc := List.all_eq_true.mp (blocks_checked (n / 64) (by omega)) n
    (List.mem_range'_1.mpr (by omega))
  apply meeting_sound 24 n 1 (by decide)
  simpa only [check, chowlaFast_eq, Function.iterate_succ_apply, Function.iterate_zero_apply]
    using hc

/-- An even seed whose first successor is even and strictly larger.
Its odd part is necessarily a square. -/
def H1 : Prop := ∀ n : ℕ, 4096 ≤ n → Even n → IsSquare (ordCompl[2] n) →
  Even (chowla n) → n < chowla n → Periodic n

/-- An even seed with a larger even return after an odd nonsquare. -/
def H2 : Prop := ∀ n : ℕ, 4096 ≤ n → Even n → Odd (chowla n) →
  ¬IsSquare (chowla n) → n < chowla (chowla n) → Periodic n

/-- A large odd square reached from an even seed, after removing prime squares. -/
def H3 : Prop := ∀ n : ℕ, 4096 ≤ n → Even n → 4096 ≤ chowla n → Odd (chowla n) →
  IsSquare (chowla n) → (¬∃ p : ℕ, p.Prime ∧ chowla n = p ^ 2) → Periodic (chowla n)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402036_R1_H2_R1_H2_R1.H1 := by
  intro firstReturn secondReturn squareReturn n hn he
  clear hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 4096
    · exact small_periodic hs
    · by_cases he₁ : Even (chowla n)
      · rcases lt_trichotomy (chowla n) n with h | h | h
        · exact shift_periodic (t := 1) (ih _ h he₁)
        · exact ⟨0, 1, by decide, h⟩
        · exact firstReturn n (by omega) he (odd_part_square (by omega) he he₁) he₁ h
      · have ho := Nat.not_even_iff_odd.mp he₁
        by_cases hsq : IsSquare (chowla n)
        · by_cases hsmall : chowla n < 4096
          · exact shift_periodic (t := 1) (small_periodic hsmall)
          · by_cases hp : ∃ p : ℕ, p.Prime ∧ chowla n = p ^ 2
            · obtain ⟨p, hp, hh⟩ := hp
              exact shift_periodic (t := 1) (by rw [Function.iterate_one, hh]; exact prime_square_periodic hp)
            · exact shift_periodic (t := 1) (squareReturn n (by omega) he (by omega) ho hsq hp)
        · have he₂ := chowla_even_of_odd_not_square ho hsq
          rcases lt_trichotomy (chowla (chowla n)) n with h | h | h
          · exact shift_periodic (t := 2) (ih _ h he₂)
          · exact ⟨0, 2, by decide, h⟩
          · exact secondReturn n (by omega) he ho hsq h

end OMA.R_oeis_a402036_R1_H2_R1_H2_R1_H1_R1
