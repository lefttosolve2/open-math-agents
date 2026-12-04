import OMAReductions.R_oeis_a072190_R1
import Mathlib

-- Step oeis-a072190.R1.H2: positivity of Artin's constant.
-- Credit: @<handle>
--
-- Artin's constant is the infinite product `∏_p (1 - 1/(p(p-1)))` over the primes; it is the
-- density predicted by Hooley's theorem for the primes having `2` as a primitive root.  This step
-- is the auxiliary fact that this product is *positive*: the density comparison of the reduction
-- divides by it, so a zero limit would make the conclusion vacuous.
--
-- Two elementary facts combine.
-- * Every factor lies in `[1/2, 1]`: for a prime `p ≥ 2` the denominator `p(p-1)` is at least `2`,
--   hence `0 ≤ 1/(p(p-1)) ≤ 1/2`.
-- * The deviations are absolutely summable: `1/(p(p-1)) ≤ 2/p²` and `∑ 2/n² < ∞`.
-- So the product has the form `∏ (1 + f p)` with `-1/2 ≤ f p ≤ 0` and `∑ ‖f p‖ < ∞`.  Such a
-- product converges to a nonzero limit, and a limit of nonnegative factors is nonnegative, hence
-- positive.  The general statement is isolated as `tprod_one_add_pos`; `H2` is its specialisation
-- to the primes.

open scoped Topology

namespace OMA.StepArtinPos

/-- A product `∏ (1 + f i)` of factors lying in `[1/2, 1]` whose deviations are absolutely
summable is positive: summability keeps the limit away from `0`, and nonnegative factors keep it
nonnegative. -/
theorem tprod_one_add_pos {ι : Type*} (f : ι → ℝ)
    (hlo : ∀ i, -(1 / 2 : ℝ) ≤ f i) (hhi : ∀ i, f i ≤ 0)
    (hsum : Summable fun i => ‖f i‖) : 0 < ∏' i, (1 + f i) := by
  have hne : (∏' i, (1 + f i)) ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable (f := f) (fun i => ?_) hsum
    intro h
    have := hlo i
    linarith
  have hnn : 0 ≤ ∏' i, (1 + f i) := tprod_nonneg fun i => by linarith [hlo i, hhi i]
  exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- For a prime `p`, the Artin denominator `p (p - 1)` is at least `2`. -/
lemma two_le_prime_mul_pred (p : Nat.Primes) : (2 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
  have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
  nlinarith

/-- The deviations `1/(p(p-1))` are at most `2/p²`. -/
lemma inv_denom_le (p : Nat.Primes) :
    (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / (p : ℝ) ^ 2 := by
  have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
  have hle : (p : ℝ) ^ 2 / 2 ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  calc (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) ^ 2 / 2) :=
        one_div_le_one_div_of_le (by positivity) hle
    _ = 2 / (p : ℝ) ^ 2 := by field_simp

/-- The deviations `1/(p(p-1))`, summed over the primes, form an absolutely summable series. -/
lemma summable_inv_denom :
    Summable fun p : Nat.Primes => (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hbase : Summable fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ 2 := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    simpa [div_eq_mul_inv, mul_comm] using h.mul_left (2 : ℝ)
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => inv_denom_le p)
    (hbase.comp_injective Subtype.coe_injective)
  exact div_nonneg zero_le_one (by have := two_le_prime_mul_pred p; linarith)

/-- The norm of the deviation at a prime is the deviation itself. -/
lemma norm_deviation (p : Nat.Primes) :
    ‖-(1 / ((p : ℝ) * ((p : ℝ) - 1)))‖ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hden : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by
    have := two_le_prime_mul_pred p
    linarith
  rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]

end OMA.StepArtinPos

theorem OMA.solution : OMA.R_oeis_a072190_R1.H2 := by
  unfold OMA.R_oeis_a072190_R1.H2
  have hdev : ∀ p : Nat.Primes, -(1 / 2 : ℝ) ≤ -(1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p
    have hd := OMA.StepArtinPos.two_le_prime_mul_pred p
    have h1 : (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hd
    linarith
  have hnonpos : ∀ p : Nat.Primes, -(1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 0 := by
    intro p
    have hd := OMA.StepArtinPos.two_le_prime_mul_pred p
    have : (0 : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
      div_nonneg zero_le_one (by linarith)
    linarith
  have hsum : Summable fun p : Nat.Primes => ‖-(1 / ((p : ℝ) * ((p : ℝ) - 1)))‖ := by
    refine OMA.StepArtinPos.summable_inv_denom.congr (fun p => ?_)
    exact (OMA.StepArtinPos.norm_deviation p).symm
  have hpos := OMA.StepArtinPos.tprod_one_add_pos _ hdev hnonpos hsum
  simpa [sub_eq_add_neg] using hpos
