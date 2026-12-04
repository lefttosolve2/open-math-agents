import OMAReductions.R_oeis_a402173_R1
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Credit: @Suaffeng
/-! For every prime above 3 the four forbidden classes are distinct. The resulting
local factor differs from 1 by at most a constant times the inverse square of the
prime, so the infinite product converges and is nonzero. -/
namespace OMA.A402173Product

open Filter OMA.S_oeis_a402173

private theorem multiples_below_three {u q : ℕ} (hq : 0 < q) (hu : u < 3*q) :
    u % q = 0 ↔ u = 0 ∨ u = q ∨ u = q+q := by
  constructor
  · intro hm
    obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero hm
    have hv3 : v < 3 := by
      by_contra! hbig
      have hh := Nat.mul_le_mul_left q hbig
      rw [Nat.mul_comm q 3, ← hv] at hh
      omega
    rcases (by omega : v=0 ∨ v=1 ∨ v=2) with rfl | rfl | rfl <;>
      simp_all [Nat.mul_two]
  · rintro (rfl | rfl | rfl) <;> simp

private theorem forbidden_large {q : ℕ} (hp : q.Prime) (hq : 5 ≤ q) :
    forbiddenCount q = 4 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have he : q = 2*k+1 := by omega
  have hk2 : 2 ≤ k := by omega
  have hs : ((Finset.range q).filter fun r =>
      r % q = 0 ∨ (r+2) % q = 0 ∨ (2*r+1) % q = 0 ∨ (2*r+3) % q = 0) =
      ({0, 2*k-1, k, k-1} : Finset ℕ) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    by_cases hr : r < q
    · rw [multiples_below_three (by omega) (by omega : r < 3*q),
        multiples_below_three (by omega) (by omega : r+2 < 3*q),
        multiples_below_three (by omega) (by omega : 2*r+1 < 3*q),
        multiples_below_three (by omega) (by omega : 2*r+3 < 3*q)]
      omega
    · omega
  have h0 : 0 ∉ ({2*k-1, k, k-1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h1 : 2*k-1 ∉ ({k, k-1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h2 : k ∉ ({k-1} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [forbiddenCount, hs, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
    Finset.card_insert_of_notMem h2, Finset.card_singleton]

private noncomputable def factor (q : ℕ) : ℝ :=
  if q.Prime then (1 - (forbiddenCount q : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ 4 else 1

private theorem factor_pos (q : ℕ) : 0 < factor q := by
  by_cases hp : q.Prime
  · by_cases h : 5 ≤ q
    · have hq : (4 : ℝ) < q := by exact_mod_cast (by omega : 4 < q)
      have hq' : 0 < (q : ℝ) := by positivity
      have ht : 4 / (q : ℝ) < 1 := (div_lt_one hq').2 hq
      have ho : 1 / (q : ℝ) < 1 := (div_lt_one hq').2 (by linarith)
      rw [factor, if_pos hp, forbidden_large hp h]
      norm_num only [Nat.cast_ofNat]
      exact div_pos (by linarith) (pow_pos (by linarith) _)
    · have h4 : q ≤ 4 := by omega
      have hf : q = 2 ∨ q = 3 := by interval_cases q <;> norm_num at *
      rcases hf with rfl | rfl <;> norm_num [factor, show forbiddenCount 2 = 1 by decide +kernel,
        show forbiddenCount 3 = 2 by decide +kernel]
  · simp [factor, hp]

/-- A coarse quadratic bound is sufficient for absolute summability. -/
private theorem correction_bound (n : ℕ) (hn : 5 ≤ n) :
    ‖factor n - 1‖ ≤ 96 * (1 / (n : ℝ)^2) := by
  by_cases hp : n.Prime
  · have hx : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < (n : ℝ) := by linarith
    have hm : 0 < (n : ℝ)-1 := by linarith
    have he : factor n - 1 = -(6*(n:ℝ)^2-4*n+1)/((n:ℝ)-1)^4 := by
      rw [factor, if_pos hp, forbidden_large hp hn]
      norm_num only [Nat.cast_ofNat]
      field_simp
      ring
    have ha : 0 ≤ 6*(n:ℝ)^2-4*n+1 := by nlinarith [sq_nonneg ((n : ℝ)-1)]
    rw [he, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg ha,
      abs_of_nonneg (pow_nonneg hm.le 4)]
    have hpow : ((n : ℝ)/2)^4 ≤ ((n : ℝ)-1)^4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hnum : 6*(n:ℝ)^2-4*n+1 ≤ 6*(n:ℝ)^2 := by linarith
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (pow_pos hm 4) (pow_pos hpos 2)).mpr
    calc
      (6*(n:ℝ)^2-4*n+1) * (n:ℝ)^2 ≤ 6*(n:ℝ)^2 * (n:ℝ)^2 :=
        mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
      _ = 96 * ((n : ℝ)/2)^4 := by ring
      _ ≤ 96 * ((n : ℝ)-1)^4 := mul_le_mul_of_nonneg_left hpow (by norm_num)
  · simp [factor, hp]

private theorem partial_eq (n : ℕ) :
    partialConstant n = ∏ q ∈ Finset.range (n+1), factor q := by
  simp only [partialConstant, factor, Finset.prod_filter]

end OMA.A402173Product

open Filter OMA.A402173Product OMA.S_oeis_a402173 in
theorem OMA.solution : OMA.R_oeis_a402173_R1.H1 := by
  have hs : Summable (fun n : ℕ => ‖factor n-1‖) := by
    apply ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 96).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
    simpa only [norm_norm] using correction_bound n hn
  have he (n : ℕ) : 1+(factor n-1) = factor n := by ring
  have hm : Multipliable factor := by
    simpa only [he] using multipliable_one_add_of_summable hs
  have hn : (∏' n : ℕ, factor n) ≠ 0 := by
    simpa only [he] using tprod_one_add_ne_zero_of_summable
      (f := fun n : ℕ => factor n-1) (fun n => by rw [he]; exact (factor_pos n).ne') hs
  refine ⟨_, lt_of_le_of_ne (tprod_nonneg (fun n => (factor_pos n).le)) hn.symm, ?_⟩
  rw [show partialConstant = (fun n => ∏ q ∈ Finset.range (n+1), factor q) from funext partial_eq]
  exact hm.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
