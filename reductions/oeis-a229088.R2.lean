import OMAStatements.S_oeis_a229088
import Mathlib

-- Reduction oeis-a229088.R2 of oeis-a229088
-- Credit: @chinwas

/-!
# A229088 and odd multiperfect numbers

The conjecture (Jaroslav Krizek, 2014) says that for `k > 1`,
`sigma(k) mod k = antisigma(k) mod k` holds exactly when `gcd(sigma(k), k) = k/4`. The OEIS entry
notes (Max Alekseyev) that this is equivalent to the absence of odd multiperfect numbers `> 1`.
This reduction proves that equivalence.

With `S = sigma(k)` and `A = antisigma(k)`, the divisors of `k` and the non-divisors of `k`
together make up `1, ..., k`, so `A + S = k(k+1)/2` (`antisigma_add_sigma`). Hence
`S ≡ A (mod k)` if and only if `k ∣ A - S = k(k+1)/2 - 2S` (`isTerm_iff`).

* `k` odd: `k ∣ k(k+1)/2`, so the condition is `k ∣ 2S`, that is `k ∣ S`. Then `S = m k` with
  `m ≥ 2`; `m = 2` is an odd perfect number (`H1`) and `m ≥ 3` an odd multiperfect number of
  higher index (`H2`). The right-hand side `4 gcd(S, k) = k` is false for odd `k`.
* `k = 2u` with `u` odd: the condition `2u ∣ u - 2S` forces `u` even, and `4 gcd(S, k) = k`
  forces `u` even too; both sides are false (`even_odd_case`).
* `k = 4v`: the condition is `2v ∣ v - S`, i.e. `S = v w` with `w` odd, i.e. `gcd(S, 4v) = v`
  (`four_dvd_case`).

What remains, both famous open problems:
- `H1`: there is no odd perfect number;
- `H2`: there is no odd multiperfect number of index at least 3.
-/

namespace OMA.R_oeis_a229088_R2

open Finset

/-- There is no odd perfect number. -/
def H1 : Prop := ∀ k : ℕ, Odd k → 1 < k → ArithmeticFunction.sigma 1 k ≠ 2 * k

/-- There is no odd multiperfect number of index at least `3`. -/
def H2 : Prop :=
  ∀ k m : ℕ, Odd k → 1 < k → 3 ≤ m → ArithmeticFunction.sigma 1 k ≠ m * k

section Proof

/-- `2 (1 + 2 + ⋯ + k) = k (k + 1)`. -/
theorem sum_Icc_two (k : ℕ) : 2 * ∑ i ∈ Icc 1 k, i = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

/-- The divisors and the non-divisors of `k` make up `1, …, k`. -/
theorem antisigma_add_sigma (k : ℕ) (hk : 0 < k) :
    2 * (OMA.S_oeis_a229088.antisigma k + ArithmeticFunction.sigma 1 k) = k * (k + 1) := by
  have hdiv : (Icc 1 k).filter (fun i => i ∣ k) = k.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hk, Nat.le_of_dvd hk h⟩, h⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (Icc 1 k) (fun i => i ∣ k) (fun i => i)
  rw [hdiv, ← ArithmeticFunction.sigma_one_apply] at hsplit
  unfold OMA.S_oeis_a229088.antisigma
  rw [← sum_Icc_two k, ← hsplit]
  ring

/-- `sigma(k) ≥ k + 1` for `k > 1`. -/
theorem sigma_ge (k : ℕ) (hk : 1 < k) : k + 1 ≤ ArithmeticFunction.sigma 1 k := by
  rw [ArithmeticFunction.sigma_one_apply, ← Nat.cons_self_properDivisors (by omega),
    Finset.sum_cons]
  have h1 : 1 ∈ k.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hk
  have := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) h1
  omega

/-- The congruence condition as a divisibility in `ℤ`. -/
theorem isTerm_iff (k : ℕ) (hk : 0 < k) :
    OMA.S_oeis_a229088.IsTerm k ↔
      (k : ℤ) ∣ (OMA.S_oeis_a229088.antisigma k : ℤ) - ArithmeticFunction.sigma 1 k := by
  unfold OMA.S_oeis_a229088.IsTerm
  rw [← Nat.modEq_iff_dvd]
  exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩

/-- `k = 2u` with `u` odd: neither side holds. -/
theorem even_odd_case (u S A : ℕ) (hu : u % 2 = 1) (hT : 2 * (A + S) = 2 * u * (2 * u + 1)) :
    ¬ ((2 * u : ℕ) : ℤ) ∣ (A : ℤ) - S := by
  rintro ⟨c, hc⟩
  have hA : (A : ℤ) + S = u * (2 * u + 1) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hT
    push_cast at this
    linarith
  have key : (u : ℤ) = 2 * (S + u * c - u * u) := by
    push_cast at hc
    linarith
  generalize (u : ℤ) * c = y at key
  generalize (u : ℤ) * u = z at key
  omega

/-- `k = 4v`: the condition says exactly `gcd(S, 4v) = v`. -/
theorem four_dvd_case (v S A : ℕ) (hv : 0 < v) (hS : 0 < S)
    (hT : 2 * (A + S) = 4 * v * (4 * v + 1)) :
    ((4 * v : ℕ) : ℤ) ∣ (A : ℤ) - S ↔ Nat.gcd S (4 * v) = v := by
  have hA : (A : ℤ) + S = 2 * v * (4 * v + 1) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hT
    push_cast at this
    linarith
  constructor
  · rintro ⟨c, hc⟩
    push_cast at hc
    -- `S = v (1 - 2 (c - 2v))`
    have hSv : (S : ℤ) = v * (1 - 2 * (c - 2 * v)) := by linarith
    have hpos : 0 < 1 - 2 * (c - 2 * v) := by
      by_contra hneg
      push Not at hneg
      have : (v : ℤ) * (1 - 2 * (c - 2 * v)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      have : (0 : ℤ) < S := by exact_mod_cast hS
      linarith
    obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) = 1 - 2 * (c - 2 * v) := ⟨(1 - 2 * (c - 2 * v)).toNat,
      Int.toNat_of_nonneg hpos.le⟩
    have hSw : S = v * w := by
      have : (S : ℤ) = v * w := by rw [hSv, hw]
      exact_mod_cast this
    have hwo : w % 2 = 1 := by omega
    rw [hSw, show 4 * v = v * 4 by ring, Nat.gcd_mul_left]
    have : Nat.gcd w 4 = 1 := by
      have h2 : Nat.Coprime w 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      have : Nat.Coprime w (2 ^ 2) := Nat.Coprime.pow_right 2 h2
      simpa using this
    rw [this, mul_one]
  · intro hg
    have hvS : v ∣ S := hg ▸ Nat.gcd_dvd_left S (4 * v)
    obtain ⟨w, rfl⟩ := hvS
    rw [show 4 * v = v * 4 by ring, Nat.gcd_mul_left] at hg
    have hw4 : Nat.gcd w 4 = 1 := by
      have := hg
      rw [← mul_one v] at this
      conv_rhs at this => rw [← mul_one v]
      exact Nat.eq_of_mul_eq_mul_left hv (by rw [mul_one]; linarith [this])
    have hwo : w % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ Nat.gcd w 4 := Nat.dvd_gcd (by omega) (by norm_num)
      rw [hw4] at h2
      omega
    obtain ⟨j, hj⟩ : ∃ j, w = 2 * j + 1 := ⟨w / 2, by omega⟩
    subst hj
    refine ⟨2 * v - j, ?_⟩
    push_cast at hA ⊢
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229088.main := by
  intro h1 h2 k hk
  have hk0 : 0 < k := by omega
  have hT := antisigma_add_sigma k hk0
  rw [isTerm_iff k hk0]
  set S := ArithmeticFunction.sigma 1 k with hSdef
  set A := OMA.S_oeis_a229088.antisigma k
  have hS1 := sigma_ge k hk
  rcases Nat.even_or_odd k with ⟨u, hu⟩ | hko
  · -- `k = 2u`
    rcases Nat.even_or_odd u with ⟨v, hv⟩ | huo
    · -- `k = 4v`
      have hk4 : k = 4 * v := by omega
      have hv0 : 0 < v := by omega
      rw [hk4] at hT ⊢
      rw [four_dvd_case v S A hv0 (by omega) hT]
      omega
    · -- `k = 2u`, `u` odd
      have hk2 : k = 2 * u := by omega
      have huo' : u % 2 = 1 := Nat.odd_iff.1 huo
      rw [hk2] at hT ⊢
      constructor
      · intro h
        exact absurd h (even_odd_case u S A huo' hT)
      · intro h
        exfalso
        omega
  · -- `k` odd
    have hko' : k % 2 = 1 := Nat.odd_iff.1 hko
    constructor
    · intro hdvd
      exfalso
      -- `k ∣ A - S` and `k ∣ A + S` (as `k` is odd), so `k ∣ 2S`, so `k ∣ S`
      obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      have hAS : (A : ℤ) + S = k * (j + 1) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hT
        push_cast at this
        rw [hj] at this ⊢
        push_cast at this ⊢
        nlinarith
      have h2S : (k : ℤ) ∣ 2 * (S : ℤ) := by
        have : (2 : ℤ) * S = k * (j + 1) - ((A : ℤ) - S) := by linarith
        rw [this]
        exact dvd_sub (dvd_mul_right _ _) hdvd
      have h2S' : k ∣ 2 * S := by exact_mod_cast h2S
      have hcop : Nat.Coprime k 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_left h2S'
      rcases (by omega : m ≤ 1 ∨ m = 2 ∨ 3 ≤ m) with hm1 | rfl | hm3
      · have : S ≤ k := by
          rw [hm]
          calc k * m ≤ k * 1 := Nat.mul_le_mul_left k hm1
            _ = k := by ring
        omega
      · exact h1 k hko hk (by rw [← hSdef, hm]; ring)
      · exact h2 k m hko hk hm3 (by rw [← hSdef, hm]; ring)
    · intro h
      exfalso
      omega

end Proof

end OMA.R_oeis_a229088_R2
