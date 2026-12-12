import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1_H2_R1
import Mathlib

/-!
# Large prime roots among sums of initial primes

The analytic question concerns only the sum of primes up to a real scale.
The arithmetic question concerns any pair of integer sequences with the given
growth and slope bounds. The connection uses the prime following the summation
range to control the two neighboring increments.
-/

-- Credit: @thehalvo

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1_H2_R1_H2_R1

open Filter Finset Asymptotics MathOverflow434111
open scoped Topology Classical Nat.Prime

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a235112.R1.lean#L17-L21 (via LTS Wiki)
theorem counting_nth_prime (k : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime k)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R1.H1.R1.H2.R1.lean#L22-L77 (via LTS Wiki)
private theorem nth_prime_upper : ∃ B > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) ≤
      B * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by
  let B : ℝ := 2 / Real.log 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hnT : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hpT : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast (Nat.add_two_le_nth_prime n).trans' (Nat.le_add_right n 2))
      tendsto_natCast_atTop_atTop
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 4 by positivity)
  refine ⟨4 * B, by positivity, ?_⟩
  filter_upwards [hpT.eventually hlog, hpT.eventually_ge_atTop 4,
    hnT.eventually_ge_atTop (2 * B)] with n hsmall hlarge hn
  let p : ℝ := Nat.nth Nat.Prime n
  have hp4 : 4 ≤ p := hlarge
  have hp : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hsmall' : Real.log p ≤ Real.log 2 / 4 * p := by
    simpa [p, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (Real.log_pos hp1)] using hsmall
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogadd : Real.log (p + 1) ≤ p * Real.log 2 / 2 := calc
    Real.log (p + 1) ≤ Real.log (2 * p) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp.ne'
    _ ≤ p * Real.log 2 / 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp4) hl2.le]
  have hcheb : (p * Real.log 2 - Real.log (p + 1)) / Real.log p ≤ (n : ℝ) + 1 := by
    simpa [p, counting_nth_prime] using Chebyshev.pi_ge (Nat.nth Nat.Prime n)
  have hlogp := Real.log_pos hp1
  have hearly : p ≤ B * ((n : ℝ) + 1) * Real.log p := by
    have hmul := (div_le_iff₀ hlogp).mp hcheb
    dsimp [B]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl2]
    linarith
  have hl := Real.log_le_rpow_div hp.le (show (0 : ℝ) < 1 / 2 by norm_num)
  have hsq : p ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) = p := by
    rw [← Real.rpow_add hp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hrpos := Real.rpow_pos_of_pos hp (1 / 2 : ℝ)
  have hnn : 0 ≤ (n : ℝ) + 1 := by positivity
  have hs : p ^ (1 / 2 : ℝ) ≤ 2 * B * ((n : ℝ) + 1) := by
    apply (mul_le_mul_iff_right₀ hrpos).mp
    rw [hsq]
    calc p ≤ B * ((n : ℝ) + 1) * Real.log p := hearly
      _ ≤ B * ((n : ℝ) + 1) * (p ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hl (mul_nonneg hB.le hnn)
      _ = _ := by ring
  have hps : Real.log p ≤ 4 * Real.log ((n : ℝ) + 1) := by
    have hle : 2 * B * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ (2 : ℕ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) hnn]
    have hrl := Real.log_le_log hrpos (hs.trans hle)
    rw [Real.log_rpow hp, Real.log_pow] at hrl
    norm_num at hrl
    linarith
  calc p ≤ B * ((n : ℝ) + 1) * Real.log p := hearly
    _ ≤ B * ((n : ℝ) + 1) * (4 * Real.log ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hps (mul_nonneg hB.le hnn)
    _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos950.erdos_950.variants.sum_primes.R2.lean#L54-L69 (via LTS Wiki)
lemma sum_primes_by_rank (x : ℕ) (F : ℕ → ℝ) :
    (∑ p ∈ x.primesBelow, F p) = ∑ i ∈ range (π' x), F (Nat.nth Nat.Prime i) := by
  classical
  let a := Nat.nth Nat.Prime
  have ha : StrictMono a := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have heq : x.primesBelow = (range (π' x)).image a := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpx, hpr⟩ := Nat.mem_primesBelow.mp hp
      exact mem_image.mpr ⟨π' p, mem_range.mpr (Nat.count_strict_mono hpr hpx), Nat.nth_count hpr⟩
    · intro hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact Nat.mem_primesBelow.mpr ⟨Nat.nth_lt_of_lt_count (mem_range.mp hi), Nat.prime_nth_prime i⟩
  rw [heq, sum_image]
  exact fun _ _ _ _ h => ha.injective h

theorem height_at_cut (k : ℕ) :
    (∑ p ∈ (Nat.nth Nat.Prime (2 * k)).primesBelow, (p : ℝ)) = S (2 * k) := by
  rw [sum_primes_by_rank, Nat.primeCounting'_nth_eq, S, Nat.cast_sum]

theorem scale_upper : ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
    (Nat.nth Nat.Prime (2 * k) : ℝ) ≤ D * k * Real.log k := by
  obtain ⟨B, hB, hb⟩ := nth_prime_upper
  obtain ⟨K, hK⟩ := eventually_atTop.1 hb
  refine ⟨6 * B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 3] with k hk hk3
  have hkr : 3 ≤ (k : ℝ) := by exact_mod_cast hk3
  have hk1 : 1 ≤ (k : ℝ) := by linarith
  have hc := hK (2 * k) (by omega)
  push_cast at hc
  have hlog : Real.log (2 * k + 1) ≤ 2 * Real.log k := by
    have ht := Real.log_le_log (by positivity : (0 : ℝ) < 2 * k + 1)
      (show (2 : ℝ) * k + 1 ≤ (k : ℝ) ^ 2 by nlinarith)
    simpa [Real.log_pow] using ht
  refine hc.trans ?_
  calc
    _ ≤ B * (3 * k) * (2 * Real.log k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hB.le) hlog
        (Real.log_nonneg (by linarith)) (by positivity)
    _ = _ := by ring

/-- A second order estimate for the sum of primes below an arbitrary cutoff. -/
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |(n : ℝ) ^ 2 / (∑ p ∈ n.primesBelow, (p : ℝ)) - (2 * Real.log n - 1)| * Real.log n ≤ C

/-- A sieve statement for a discrete convex function with a prescribed relation
between its increments and its height. The increments need not be sums of primes. -/
def H2 : Prop := ∀ (F T : ℕ → ℕ), StrictMono F → Monotone T → (∀ k, k ≤ T k) →
    (∀ k, F k + 2 * T k ≤ F (k + 1) ∧ F (k + 1) ≤ F k + 2 * T (k + 1)) →
    (∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      (T k : ℝ) ≤ C * k * Real.log k ∧
      |(T k : ℝ) ^ 2 / F k - (2 * Real.log (T k) - 1)| * Real.log (T k) ≤ C) →
    (fun m : ℕ => (((Icc 1 m).filter
      (fun k => ∃ p : ℕ, p.Prime ∧ m < p ∧ p ^ 2 = F k)).card : ℝ))
      =o[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m))

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1_H2_R1.H2 := by
  intro hsum hcurve
  let T := fun k => Nat.nth Nat.Prime (2 * k)
  have hp : Monotone (Nat.nth Nat.Prime) := Nat.nth_monotone Nat.infinite_setOfPred_prime
  have ht : ∀ k : ℕ, k ≤ T k := fun k => le_trans (by omega) (Nat.add_two_le_nth_prime (2 * k))
  have hstep : ∀ k : ℕ, S (2 * (k + 1)) =
      S (2 * k) + (T k + Nat.nth Nat.Prime (2 * k + 1)) := by
    intro k
    unfold T S
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, add_assoc]
  apply hcurve (fun k => S (2 * k)) T _ _ ht
  · intro k
    have hlo : T k ≤ Nat.nth Nat.Prime (2 * k + 1) := hp (by omega)
    have hhi : Nat.nth Nat.Prime (2 * k + 1) ≤ T (k + 1) := hp (by omega)
    rw [hstep]
    omega
  · obtain ⟨C, hC, hc⟩ := hsum
    obtain ⟨D, hD, hd⟩ := scale_upper
    have hTop : Tendsto T atTop atTop := tendsto_atTop_mono ht tendsto_id
    refine ⟨C + D + 1, by linarith, ?_⟩
    filter_upwards [hTop.eventually hc, hd, eventually_ge_atTop 2] with k hk hdk hk2
    have hl : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
    change |(T k : ℝ) ^ 2 / (∑ p ∈ (Nat.nth Nat.Prime (2 * k)).primesBelow, (p : ℝ)) -
      (2 * Real.log (T k) - 1)| * Real.log (T k) ≤ C at hk
    rw [height_at_cut] at hk
    exact ⟨hdk.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)) hl), hk.trans (by linarith)⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    rw [hstep]
    exact Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.prime_nth_prime _).pos _)
  · intro x y h
    exact hp (Nat.mul_le_mul_left 2 h)

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1_H2_R1_H2_R1
