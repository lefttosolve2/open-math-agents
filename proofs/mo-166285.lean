import OMAStatements.S_mo_166285
import Mathlib

/-!
# Proof for MO 166285: Coefficient-defined polynomial approximations recover the limit at infinity

For an everywhere-convergent real power series `∑' k, a k * x^k` tending to `L` at `atTop`:
1. `radius a n` diverges to `+∞` as `n → ∞`, because for any `M`, `|a k| * (2 * M)^k → 0`.
2. At `r = radius a n`, every term with `k > n` satisfies `|a k * r^k| ≤ (1 / 2)^k`.
3. Thus `|approximation a n - ∑' k, a k * r^k| ≤ (1 / 2)^n → 0`, while `∑' k, a k * r^k → L`.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_166285

private lemma zero_mem_radiusFilter (a : ℕ → ℝ) (n : ℕ) :
    letI := Classical.propDecidable
    0 ∈ (Finset.range (n + 1)).filter (fun r : ℕ => ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1) := by
  classical
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.zero_lt_succ n, ?_⟩
  intro k hk
  have hk0 : k ≠ 0 := by omega
  simp [hk0]

private lemma radius_spec (a : ℕ → ℝ) (n k : ℕ) (hk : n < k) :
    |a k| * (2 * (radius a n : ℝ)) ^ k ≤ 1 := by
  classical
  set s := (Finset.range (n + 1)).filter (fun r : ℕ => ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1)
  have hne : s.Nonempty := ⟨0, by convert zero_mem_radiusFilter a n⟩
  have hmem : radius a n ∈ s := by
    have hsup : ∃ b ∈ s, s.sup id = b := Finset.exists_mem_eq_sup s hne id
    rcases hsup with ⟨b, hb, hbeq⟩
    change s.sup id ∈ s
    convert hb
  exact (Finset.mem_filter.mp hmem).2 k hk

private lemma radius_tendsto_atTop (a : ℕ → ℝ) (hsum : ∀ x : ℝ, Summable fun k => a k * x ^ k) :
    Tendsto (radius a) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro M
  have hlim : Tendsto (fun k => a k * (2 * (M : ℝ)) ^ k) atTop (𝓝 0) :=
    (hsum (2 * (M : ℝ))).tendsto_atTop_zero
  have hev : ∀ᶠ k in atTop, |a k * (2 * (M : ℝ)) ^ k| ≤ 1 := by
    have hball := hlim.eventually (Metric.closedBall_mem_nhds 0 zero_lt_one)
    filter_upwards [hball] with k hk
    simpa [Metric.mem_closedBall, Real.dist_eq] using hk
  rw [eventually_atTop] at hev
  rcases hev with ⟨K, hK⟩
  refine ⟨max M K, ?_⟩
  intro n hn
  have hMn : M ≤ n := le_trans (le_max_left M K) hn
  have hKn : K ≤ n := le_trans (le_max_right M K) hn
  have hmem : M ∈ (Finset.range (n + 1)).filter
      (fun r : ℕ => ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1) := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le hMn, ?_⟩
    intro k hk
    have hkK : K ≤ k := le_trans hKn (le_of_lt hk)
    have hle := hK k hkK
    have habs : |a k * (2 * (M : ℝ)) ^ k| = |a k| * (2 * (M : ℝ)) ^ k := by
      have hnonneg : 0 ≤ (2 * (M : ℝ)) ^ k := by positivity
      rw [abs_mul, abs_of_nonneg hnonneg]
    rwa [← habs]
  unfold radius
  convert Finset.le_sup (f := id) hmem
  rfl

private lemma approx_sub_tsum_le (a : ℕ → ℝ) (hsum : ∀ x : ℝ, Summable fun k => a k * x ^ k)
    (n : ℕ) :
    |approximation a n - ∑' k, a k * (radius a n : ℝ) ^ k| ≤ (1 / 2 : ℝ) ^ n := by
  set r : ℝ := (radius a n : ℝ)
  have hr_nonneg : 0 ≤ r := Nat.cast_nonneg _
  have hsplit := (hsum r).sum_add_tsum_nat_add (n + 1)
  have hdiff : approximation a n - ∑' k, a k * r ^ k = - ∑' m, a (m + (n + 1)) * r ^ (m + (n + 1)) := by
    have h1 : approximation a n = ∑ k ∈ Finset.range (n + 1), a k * r ^ k := rfl
    linarith [h1, hsplit]
  rw [hdiff, abs_neg]
  have hnorm_sum : Summable (fun m => ‖a (m + (n + 1)) * r ^ (m + (n + 1))‖) :=
    ((hsum r).comp_injective (fun _ _ h => by omega)).norm
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + (n + 1))) := by
    have hg : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    simpa [pow_add, mul_comm] using hg.mul_left ((1 / 2 : ℝ) ^ (n + 1))
  have hterm : ∀ m : ℕ, ‖a (m + (n + 1)) * r ^ (m + (n + 1))‖ ≤ (1 / 2 : ℝ) ^ (m + (n + 1)) := by
    intro m
    have hk : n < m + (n + 1) := by omega
    have hbd := radius_spec a n (m + (n + 1)) hk
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr_nonneg _)]
    have hpow : (2 * r) ^ (m + (n + 1)) = 2 ^ (m + (n + 1)) * r ^ (m + (n + 1)) := by
      rw [mul_pow]
    rw [hpow, ← mul_assoc] at hbd
    have h2 : |a (m + (n + 1))| * r ^ (m + (n + 1)) * 2 ^ (m + (n + 1)) ≤ 1 := by
      linarith [hbd]
    have hpos : (0 : ℝ) < 2 ^ (m + (n + 1)) := by positivity
    calc
      |a (m + (n + 1))| * r ^ (m + (n + 1))
          ≤ 1 / 2 ^ (m + (n + 1)) := (le_div_iff₀ hpos).mpr h2
      _ = (1 / 2 : ℝ) ^ (m + (n + 1)) := by rw [div_pow, one_pow]
  have htsum_abs : |∑' m, a (m + (n + 1)) * r ^ (m + (n + 1))| ≤
      ∑' m, ‖a (m + (n + 1)) * r ^ (m + (n + 1))‖ := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
  have htsum_le : ∑' m, ‖a (m + (n + 1)) * r ^ (m + (n + 1))‖ ≤
      ∑' m, (1 / 2 : ℝ) ^ (m + (n + 1)) :=
    hnorm_sum.tsum_le_tsum hterm hgeom
  have hgeom_val : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + (n + 1)) = (1 / 2 : ℝ) ^ n := by
    have hpow : (fun m : ℕ => (1 / 2 : ℝ) ^ (m + (n + 1))) =
        fun m => (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ m := by
      ext m; rw [pow_add, mul_comm]
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    ring
  linarith [htsum_abs, htsum_le, hgeom_val]

end OMA.S_mo_166285

/-- Proof of `OMA.S_mo_166285.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  intro a L hsum hlim
  have hrad : Tendsto (fun n => (OMA.S_mo_166285.radius a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (OMA.S_mo_166285.radius_tendsto_atTop a hsum)
  have hS : Tendsto (fun n => ∑' k, a k * (OMA.S_mo_166285.radius a n : ℝ) ^ k) atTop (𝓝 L) :=
    hlim.comp hrad
  have herr : Tendsto (fun n => OMA.S_mo_166285.approximation a n -
      ∑' k, a k * (OMA.S_mo_166285.radius a n : ℝ) ^ k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => (1 / 2 : ℝ) ^ n) (fun _ => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    intro n
    rw [Real.norm_eq_abs]
    exact OMA.S_mo_166285.approx_sub_tsum_le a hsum n
  have hadd := hS.add herr
  simpa only [add_zero, add_sub_cancel] using hadd
