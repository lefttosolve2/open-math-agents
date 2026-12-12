import Mathlib
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Reciprocal mass in the inert prime progression

The general progression divergence proof is reproduced from
`research/lean/Research/FixedBaseSolutionDensity.lean` at upstream research PR
[#227450](https://github.com/lefttosolve2/open-math-agents/pull/227450).
It turns Mathlib's logarithm-weighted Dirichlet-series bound into divergence
of the prime reciprocals by dominated convergence.
-/

open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt Finset

namespace TernaryObstructions.BoundedCoordinate
/-- The reciprocals of primes in any reduced arithmetic progression have divergent sum. -/
theorem prime_reciprocals_in_progression {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1:ℝ)/n else 0) := by
  classical
  intro hs
  let g (n : ℕ) : ℝ := if n.Prime ∧ (n : ZMod q) = a then 1/n else 0
  let h (n : ℕ) : ℝ := (if n.Prime then 0 else residueClass a n) / n
  let f (t : ℝ) (n : ℕ) : ℝ := t * (residueClass a n / (n:ℝ)^(t+1))
  have hg : Summable g := hs
  have hh : Summable h := summable_residueClass_non_primes_div a
  have small : Tendsto (fun t : ℝ => ∑' n, f t n) (𝓝[>] 0) (𝓝 0) := by
    have pointwise (n : ℕ) : Tendsto (fun t => f t n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f]
      have hnpos : 0 < (n:ℝ) := by exact_mod_cast hn
      have nonzero (x : ℝ) : (n:ℝ)^(x+1) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
      have hc : Continuous (fun t : ℝ => f t n) := by dsimp [f]; fun_prop (disch := first | assumption | positivity)
      simpa [f] using hc.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := (0:ℝ))
    have bound : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n, ‖f t n‖ ≤ g n + h n := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht1 n
      change 0 < t at ht
      have hr := residueClass_nonneg a n
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f t n by dsimp [f]; positivity)]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f,g,h]
      have hp : 0 < (n:ℝ) := by exact_mod_cast hn
      have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      by_cases prime : n.Prime
      · by_cases mem : (n:ZMod q) = a
        · have le := Real.log_le_rpow_div (Nat.cast_nonneg n) ht
          have val : residueClass a n = Real.log n := by
            simp [residueClass, mem, vonMangoldt_apply_prime prime]
          simp only [f,g,h,prime,mem,and_self,if_true,zero_div,add_zero,val]
          rw [Real.rpow_add_one hp.ne', mul_div_assoc', div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hp _) hp) hp]
          nlinarith [((le_div_iff₀ ht).mp le)]
        · simp [f,g,h,prime,mem,residueClass]
      · simp only [g,h,prime,false_and,if_false,zero_add]
        dsimp [f]
        calc
          _ ≤ residueClass a n / (n:ℝ)^(t+1) :=
            mul_le_of_le_one_left (by positivity) ht1.le
          _ ≤ _ := div_le_div_of_nonneg_left hr hp
            (Real.self_le_rpow_of_one_le one (by linarith))
    simpa using tendsto_tsum_of_dominated_convergence (hg.add hh) pointwise bound
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have lower : ∀ᶠ t in 𝓝[>] (0:ℝ), (q.totient:ℝ)⁻¹ - t*C ≤ ∑' n, f t n := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht1
    change 0 < t at ht
    have hbound := hC (x := t+1) ⟨by linarith, by linarith⟩
    have hscale := mul_le_mul_of_nonneg_left hbound ht.le
    simp only [add_sub_cancel_right, mul_sub, mul_div_cancel₀ _ ht.ne'] at hscale
    simpa [f,tsum_mul_left, mul_comm] using hscale
  have lowlim : Tendsto (fun t : ℝ => (q.totient:ℝ)⁻¹ - t*C) (𝓝[>] 0) (𝓝 (q.totient:ℝ)⁻¹) := by
    have hc : Continuous (fun t : ℝ => (q.totient:ℝ)⁻¹ - t*C) := by fun_prop
    simpa using hc.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := (0:ℝ))
  have contradiction := le_of_tendsto_of_tendsto lowlim small lower
  exact (inv_pos.mpr (show (0:ℝ) < q.totient by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))).not_ge contradiction

/-- Finite sets of primes equal to three modulo four have arbitrarily large
reciprocal mass. -/
theorem inert_mass (C : ℝ) : ∃ B : Finset Nat.Primes,
    (∀ q ∈ B, q.val % 4 = 3) ∧ C < ∑ q ∈ B, (1:ℝ)/q := by
  classical
  have big : ∃ N : ℕ, C < ∑ i ∈ range N,
      if i.Prime ∧ (i : ZMod 4) = 3 then (1:ℝ)/i else 0 := by
    by_contra! bound
    apply prime_reciprocals_in_progression (3 : ZMod 4) (by decide)
    exact summable_of_sum_range_le (fun i => by split_ifs <;> positivity) bound
  obtain ⟨N,hN⟩ := big
  let S := (range N).filter fun i : ℕ => i.Prime ∧ (i : ZMod 4) = 3
  have hs (i : S) := (mem_filter.mp i.property).2
  let e : S ↪ Nat.Primes := ⟨fun i => ⟨i.val,(hs i).1⟩,
    fun i j h => Subtype.ext (congrArg (fun q : Nat.Primes => q.val) h)⟩
  refine ⟨S.attach.map e, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := mem_map.mp hq
    change i.val % 4 = 3
    exact (ZMod.natCast_eq_natCast_iff' i.val 3 4).mp (by simpa using (hs i).2)
  · rw [sum_map]
    change C < ∑ i ∈ S.attach, (1:ℝ)/i.val
    rw [sum_attach S (fun i => (1:ℝ)/i)]
    simpa [S, sum_filter] using hN

end TernaryObstructions.BoundedCoordinate
