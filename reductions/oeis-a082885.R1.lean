import OMAStatements.S_oeis_a082885

-- Reduction oeis-a082885.R1 of A082885.
-- Credit: @Dugongue

namespace OMA.R_oeis_a082885_R1

open Filter Topology
open OMA.S_oeis_a082885 (a IsA082885)

/-- Pointwise ratio convergence passes to partial sums with weights bounded below by 1. -/
theorem ratio_of_sums {u v : ℕ → ℝ} {c : ℝ} (hv : ∀ i, 1 ≤ v i)
    (hlim : Tendsto (fun i => u i / v i) atTop (𝓝 c)) :
    Tendsto (fun N => (∑ i ∈ Finset.range N, u i) / (∑ i ∈ Finset.range N, v i)) atTop (𝓝 c) := by
  let V (N : ℕ) := ∑ i ∈ Finset.range N, v i
  let E (i : ℕ) := u i - c * v i
  have hV : ∀ N : ℕ, (N : ℝ) ≤ V N := by
    intro N
    simpa using Finset.sum_le_sum (s := Finset.range N) (fun i _ => hv i)
  have hVtop : Tendsto V atTop atTop := tendsto_atTop_mono hV tendsto_natCast_atTop_atTop
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
  let C := ∑ i ∈ Finset.range K, |E i|
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp (hVtop.const_div_atTop C) (ε / 2) (by positivity)
  refine ⟨max 1 (max K L), fun N hN => ?_⟩
  have hNK : K ≤ N := by omega
  have hNL : L ≤ N := by omega
  have hVp : 0 < V N := lt_of_lt_of_le (by exact_mod_cast (show 0 < N by omega)) (hV N)
  have htail (j : ℕ) : |E (K + j)| ≤ (ε / 2) * v (K + j) := by
    have hp : 0 < v (K + j) := lt_of_lt_of_le zero_lt_one (hv _)
    have he := hK (K + j) (by omega)
    rw [Real.dist_eq, div_sub' hp.ne', mul_comm (v (K + j)) c, abs_div, abs_of_pos hp] at he
    exact ((div_lt_iff₀ hp).mp he).le
  have hsum : |∑ i ∈ Finset.range N, E i| ≤ C + (ε / 2) * V N := by
    have hN' : K + (N - K) = N := Nat.add_sub_of_le hNK
    calc
      _ ≤ ∑ i ∈ Finset.range N, |E i| := Finset.abs_sum_le_sum_abs _ _
      _ = C + ∑ j ∈ Finset.range (N - K), |E (K + j)| := by
        rw [← Finset.sum_range_add, hN']
      _ ≤ C + (ε / 2) * ∑ j ∈ Finset.range (N - K), v (K + j) := by
        rw [Finset.mul_sum]
        exact add_le_add_right (Finset.sum_le_sum fun j _ => htail j) C
      _ ≤ C + (ε / 2) * V N := by
        have hpref : 0 ≤ ∑ i ∈ Finset.range K, v i :=
          Finset.sum_nonneg fun i _ => zero_le_one.trans (hv i)
        have hsplit : V N = (∑ i ∈ Finset.range K, v i) + ∑ j ∈ Finset.range (N - K), v (K + j) := by
          rw [← Finset.sum_range_add, hN']
        rw [hsplit]
        gcongr
        linarith
  have hsmall : C / V N < ε / 2 := by
    have hh := hL N hNL
    rw [Real.dist_eq, sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  have heq : (∑ i ∈ Finset.range N, E i) = (∑ i ∈ Finset.range N, u i) - c * V N := by
    simp [E, V, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Real.dist_eq]
  change |(∑ i ∈ Finset.range N, u i) / V N - c| < ε
  rw [div_sub' hVp.ne', mul_comm (V N) c, ← heq, abs_div, abs_of_pos hVp]
  apply (div_lt_iff₀ hVp).mpr
  have hc := (div_lt_iff₀ hVp).mp hsmall
  linarith

/-- The standard prime scale `n log n` preserves positive finite index ratios. -/
theorem log_scale {r : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hr : ∀ i, i ≤ r i) (h : Tendsto (fun i => (r i : ℝ) / (i : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun i => ((r i : ℝ) * Real.log (r i : ℝ)) / ((i : ℝ) * Real.log (i : ℝ))) atTop (𝓝 c) := by
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp h
  have hib : Tendsto (fun i : ℕ => Real.log (i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := hlog.div_atTop hib
  have hterm : Tendsto (fun i => Real.log (r i : ℝ) / Real.log (i : ℝ)) atTop (𝓝 1) := by
    have h' := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hsmall
    simp only [add_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with i hi
    have hip : 1 < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
    have hrp : 0 < (r i : ℝ) := by exact_mod_cast (show 0 < r i from (by omega : 0 < i).trans_le (hr i))
    change 1 + Real.log ((r i : ℝ) / (i : ℝ)) / Real.log (i : ℝ) = _
    rw [Real.log_div hrp.ne' (zero_lt_one.trans hip).ne']
    field_simp [(Real.log_pos hip).ne']
    ring
  have hh := h.mul hterm
  simpa only [mul_one, div_mul_div_comm] using hh

/-- Relative density of primes followed by a gap exceeding the logarithm. -/
def H1 : Prop := by
  classical
  exact (Set.ofPred IsA082885).Infinite ∧
    Tendsto (fun x : ℕ => (Nat.count IsA082885 x : ℝ) / (Nat.count Nat.Prime x : ℝ))
      atTop (𝓝 (Real.exp (-1)))

/-- The ordinary nth-prime asymptotic at the scale `n log n`. -/
def H2 : Prop := Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
  atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082885.main := by
  classical
  intro h₁ h₂
  obtain ⟨hinf, hcount⟩ := h₁
  let r (i : ℕ) := Nat.count Nat.Prime (a i)
  have ha (i : ℕ) : IsA082885 (a i) := Nat.nth_mem_of_infinite hinf i
  have hident (i : ℕ) : Nat.nth Nat.Prime (r i) = a i := Nat.nth_count (ha i).1
  have hcounta (i : ℕ) : Nat.count IsA082885 (a i) = i := Nat.count_nth_of_infinite hinf i
  have hle (i : ℕ) : i ≤ r i := by
    calc
      i = Nat.count IsA082885 (a i) := (hcounta i).symm
      _ ≤ r i := Nat.count_mono_left (p := IsA082885) (q := Nat.Prime) (fun _ _ h => h.1)
  have hrtop : Tendsto r atTop atTop := tendsto_atTop_mono hle tendsto_id
  have hatop : Tendsto a atTop atTop := (Nat.nth_strictMono hinf).tendsto_atTop
  have hr : Tendsto (fun i => (r i : ℝ) / (i : ℝ)) atTop (𝓝 (Real.exp 1)) := by
    have h' := (hcount.comp hatop).inv₀ (Real.exp_ne_zero _)
    simpa [Function.comp_def, r, hcounta, inv_div, Real.exp_neg] using h'
  have hscaled := log_scale (Real.exp_pos 1) hle hr
  have hvalue := h₂.comp hrtop
  have ht := (hvalue.mul hscaled).div h₂ (by norm_num : (1 : ℝ) ≠ 0)
  apply ratio_of_sums (u := fun i => (a i : ℝ)) (v := fun i => (Nat.nth Nat.Prime i : ℝ))
  · intro i
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).one_lt.le
  · simp only [one_mul, div_one] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with i hi
    have hip : 1 < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
    have hrp : 1 < (r i : ℝ) := by exact_mod_cast (show 1 < r i from (by omega : 1 < i).trans_le (hle i))
    have hprime : 0 < (Nat.nth Nat.Prime i : ℝ) := by
      exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos
    change ((Nat.nth Nat.Prime (r i) : ℝ) / ((r i : ℝ) * Real.log (r i : ℝ)) *
      (((r i : ℝ) * Real.log (r i : ℝ)) / ((i : ℝ) * Real.log (i : ℝ)))) /
      ((Nat.nth Nat.Prime i : ℝ) / ((i : ℝ) * Real.log (i : ℝ))) = _
    rw [hident]
    field_simp [(zero_lt_one.trans hip).ne', (zero_lt_one.trans hrp).ne',
      (Real.log_pos hip).ne', (Real.log_pos hrp).ne', hprime.ne']

end OMA.R_oeis_a082885_R1
