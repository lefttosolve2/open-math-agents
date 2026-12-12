import OMAStatements.S_oeis_a309663

-- Reduction oeis-a309663.R1 of the average length of greedy nondecreasing prime-gap runs.
-- Credit: @para1lel. The factorial survival probabilities are the heuristic in the OEIS entry.

namespace OMA.R_oeis_a309663_R1

open Filter Topology
open OMA.S_oeis_a309663 (pr runStart)

open Classical in
/-- Fixed groups of gaps at greedy run starts have the predicted ordering frequencies. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Tendsto (fun n : ℕ =>
    (((Finset.range n).filter (fun r => ∀ j : ℕ,
      runStart r + 2 ≤ j → j ≤ runStart r + k →
      pr (j - 1) - pr (j - 2) ≤ pr j - pr (j - 1))).card : ℝ) / n)
    atTop (𝓝 (1 / (k.factorial : ℝ)))

/-- Long runs contribute arbitrarily little to the mean beyond a large cutoff. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ K' : ℕ, K ≤ K' →
    ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ Finset.range n, ((runStart (r + 1) - runStart r - K' : ℕ) : ℝ)) / n ≤ ε

open Classical in
theorem descents_unbounded (h : H1) (b : ℕ) :
    ∃ j : ℕ, b ≤ j ∧ pr j - pr (j - 1) < pr (j - 1) - pr (j - 2) := by
  by_contra hb
  let k := b + 2
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hsame (r : ℕ) :
      (∀ j : ℕ, runStart r + 2 ≤ j → j ≤ runStart r + k →
        pr (j - 1) - pr (j - 2) ≤ pr j - pr (j - 1)) ↔
      (∀ j : ℕ, runStart r + 2 ≤ j → j ≤ runStart r + (k + 1) →
        pr (j - 1) - pr (j - 2) ≤ pr j - pr (j - 1)) := by
    constructor
    · intro hr j hj _
      by_cases hj' : j ≤ runStart r + k
      · exact hr j hj hj'
      · exact le_of_not_gt (fun hd => hb ⟨j, by dsimp [k] at hj'; omega, hd⟩)
    · intro hr j hj hj'
      exact hr j hj (by omega)
  have h₀ := h k hk
  have h₁ := h (k + 1) (by omega)
  have he := tendsto_nhds_unique (h₀.congr (fun n => by simp_rw [hsame])) h₁
  have hfac : (k.factorial : ℝ) < ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_lt_of_lt (by omega : 0 < k) (Nat.lt_succ_self k)
  exact (ne_of_lt (one_div_lt_one_div_of_lt (by positivity) hfac)) he.symm

theorem next_start_properties (h : H1) (r : ℕ) :
    runStart r + 2 ≤ runStart (r + 1) ∧
    pr (runStart (r + 1)) - pr (runStart (r + 1) - 1) <
      pr (runStart (r + 1) - 1) - pr (runStart (r + 1) - 2) := by
  obtain ⟨j, hj, hd⟩ := descents_unbounded h (runStart r + 2)
  exact Nat.sInf_mem
    (s := {i : ℕ | runStart r + 2 ≤ i ∧ pr i - pr (i - 1) < pr (i - 1) - pr (i - 2)})
    ⟨j, hj, hd⟩

private theorem run_survives_iff (h : H1) (r k : ℕ) :
    k < runStart (r + 1) - runStart r ↔
      ∀ j : ℕ, runStart r + 2 ≤ j → j ≤ runStart r + k →
        pr (j - 1) - pr (j - 2) ≤ pr j - pr (j - 1) := by
  obtain ⟨hstart, hdrop⟩ := next_start_properties h r
  constructor
  · intro hk j hj hupper
    by_contra! hbad
    have hmin : runStart (r + 1) ≤ j := Nat.sInf_le
      (s := {i : ℕ | runStart r + 2 ≤ i ∧ pr i - pr (i - 1) < pr (i - 1) - pr (i - 2)})
      ⟨hj, hbad⟩
    omega
  · intro hn
    by_contra! hk
    exact (not_le_of_gt hdrop) (hn _ hstart (by omega))

private theorem sum_run_lengths (h : H1) (n : ℕ) :
    (∑ r ∈ Finset.range n, ((runStart (r + 1) - runStart r : ℕ) : ℝ)) = (runStart n : ℝ) := by
  induction n with
  | zero => simp [runStart]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_sub (by have := (next_start_properties h n).1; omega)]
    ring

private theorem finite_layer_sum (k l : ℕ) :
    (∑ j ∈ Finset.range k, (if j < l then 1 else 0 : ℝ)) = ((min k l : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : k < l
    · simp [hk, min_eq_left hk.le]
    · have hl : l ≤ k := Nat.le_of_not_gt hk
      simp [hk, min_eq_right hl, min_eq_right (show l ≤ k + 1 by omega)]

open Classical in
private theorem truncated_run_mean (h : H1) (K : ℕ) :
    Tendsto (fun n : ℕ => (∑ r ∈ Finset.range n,
        ((min K (runStart (r + 1) - runStart r) : ℕ) : ℝ)) / n)
      atTop (𝓝 (∑ k ∈ Finset.range K, (1 / (k.factorial : ℝ)))) := by
  let C (k n : ℕ) := ((Finset.range n).filter
    (fun r => k < runStart (r + 1) - runStart r)).card
  have hC (k : ℕ) : Tendsto (fun n : ℕ => (C k n : ℝ) / n) atTop
      (𝓝 (1 / (k.factorial : ℝ))) := by
    by_cases hk : 2 ≤ k
    · simp only [C, run_survives_iff h]
      exact h k hk
    · have hk' : k = 0 ∨ k = 1 := by omega
      have hfac : k.factorial = 1 := by rcases hk' with rfl | rfl <;> decide
      simp only [hfac, Nat.cast_one, div_one]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hfilter : (Finset.range n).filter (fun r => k < runStart (r + 1) - runStart r) =
          Finset.range n := Finset.filter_eq_self.mpr (fun r _ => by
            have := (next_start_properties h r).1
            omega)
      simp [C, hfilter, hn₀]
  have hsum := tendsto_finsetSum (Finset.range K) (fun k _ => hC k)
  apply hsum.congr'
  filter_upwards with n
  rw [← Finset.sum_div]
  congr 1
  have hcount (k : ℕ) : (C k n : ℝ) = ∑ r ∈ Finset.range n,
      (if k < runStart (r + 1) - runStart r then 1 else 0 : ℝ) := by
    rw [show (C k n : ℝ) = ∑ _r ∈ (Finset.range n).filter
      (fun r => k < runStart (r + 1) - runStart r), (1 : ℝ) by simp [C]]
    rw [Finset.sum_filter]
  simp_rw [hcount]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun r _ => finite_layer_sum K (runStart (r + 1) - runStart r))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309663.main := by
  intro hfreq htail
  let P (K : ℕ) : ℝ := ∑ k ∈ Finset.range K, 1 / (k.factorial : ℝ)
  let A (K n : ℕ) : ℝ := (∑ r ∈ Finset.range n,
      ((min K (runStart (r + 1) - runStart r) : ℕ) : ℝ)) / n
  let E (K n : ℕ) : ℝ := (∑ r ∈ Finset.range n,
      ((runStart (r + 1) - runStart r - K : ℕ) : ℝ)) / n
  have hP : Tendsto P atTop (𝓝 (Real.exp 1)) := by
    simpa only [P, one_pow, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tendsto_sum_nat
  have hsplit (K n : ℕ) : (runStart n : ℝ) / n = A K n + E K n := by
    have hsplit_one (l : ℕ) : ((min K l : ℕ) : ℝ) + ((l - K : ℕ) : ℝ) = l := by
      exact_mod_cast (show min K l + (l - K) = l by omega)
    dsimp [A, E]
    rw [← add_div, ← Finset.sum_add_distrib, ← sum_run_lengths hfreq n]
    exact congrArg (fun x : ℝ => x / n) (Finset.sum_congr rfl (fun r _ => (hsplit_one _).symm))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := htail (ε / 3) (by positivity)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hP) (ε / 3) (by positivity))
  let K := max K₀ K₁
  have hPclose : |P K - Real.exp 1| < ε / 3 := by
    simpa only [Real.dist_eq] using hK₁ K (le_max_right _ _)
  have hA : Tendsto (A K) atTop (𝓝 (P K)) := truncated_run_mean hfreq K
  filter_upwards [hK₀ K (le_max_left _ _), (Metric.tendsto_nhds.mp hA) (ε / 3) (by positivity)] with n hnE hnA
  change E K n ≤ ε / 3 at hnE
  have hE : 0 ≤ E K n := by dsimp [E]; positivity
  rw [Real.dist_eq, abs_lt] at hnA ⊢
  rw [abs_lt] at hPclose
  rw [hsplit K n]
  constructor <;> linarith [hnA.1, hnA.2, hPclose.1, hPclose.2]

end OMA.R_oeis_a309663_R1
