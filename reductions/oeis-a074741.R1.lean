import OMAStatements.S_oeis_a074741

-- Reduction oeis-a074741.R1 of A074741: Sum of squares of gaps between consecutive primes.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a074741_R1

open Filter Topology

private theorem sum_clipping_error {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ (∑ i ∈ s, w i) - ∑ i ∈ s, min (w i) c ∧
    (∑ i ∈ s, w i) - ∑ i ∈ s, min (w i) c ≤
      ∑ i ∈ s.filter (fun i => c < w i), w i := by
  constructor
  · exact sub_nonneg.mpr (Finset.sum_le_sum fun _ _ => min_le_left _ _)
  · rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : c < w i
    · rw [min_eq_right h.le, if_pos h]
      exact sub_le_self _ hc
    · rw [min_eq_left (le_of_not_gt h), if_neg h, sub_self]

/-- At each fixed cutoff, the clipped second moment has the exponential-law limit.
For a unit exponential variable `X`, `E[min(X², B²)] / 2 = 1 - (B + 1) * exp(-B)`. -/
def H1 : Prop :=
  ∀ B : ℝ, 0 < B →
    Tendsto (fun N : ℝ =>
      (∑ k ∈ (Finset.range (Nat.primeCounting ⌊N⌋₊)).filter (1 ≤ ·),
        min (((Nat.nth Nat.Prime k : ℝ) - Nat.nth Nat.Prime (k - 1)) ^ 2)
          ((B * Real.log N) ^ 2)) / (2 * N * Real.log N))
      atTop (𝓝 (1 - (B + 1) * Real.exp (-B)))

/-- The squared gaps above a sufficiently large multiple of `log N` make an
arbitrarily small contribution on the scale `2 * N * log N`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ᶠ N : ℝ in atTop,
    (∑ k ∈ ((Finset.range (Nat.primeCounting ⌊N⌋₊)).filter (1 ≤ ·)).filter
        (fun k => (B * Real.log N) ^ 2 <
          ((Nat.nth Nat.Prime k : ℝ) - Nat.nth Nat.Prime (k - 1)) ^ 2),
      ((Nat.nth Nat.Prime k : ℝ) - Nat.nth Nat.Prime (k - 1)) ^ 2) /
        (2 * N * Real.log N) < ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074741.main := by
  intro hclip htail
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  have hexp : Tendsto (fun B : ℝ => (B + 1) * Real.exp (-B)) atTop (𝓝 0) := by
    simpa only [pow_one, ← add_one_mul, zero_add] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
        Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨B₀, hB₀⟩ := htail (ε / 3) hthird
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.1 <| hexp.eventually (gt_mem_nhds hthird)
  let B := max 1 (max B₀ B₁)
  have hBpos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hB₀' : B₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₁' : B₁ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hexp_lt : (B + 1) * Real.exp (-B) < ε / 3 := hB₁ B hB₁'
  have hexp_nonneg : 0 ≤ (B + 1) * Real.exp (-B) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 (hclip B hBpos) (ε / 3) hthird,
    hB₀ B hB₀', eventually_gt_atTop (1 : ℝ)] with N hclipN htailN hN
  let s := (Finset.range (Nat.primeCounting ⌊N⌋₊)).filter (1 ≤ ·)
  let w (k : ℕ) : ℝ := ((Nat.nth Nat.Prime k : ℝ) - Nat.nth Nat.Prime (k - 1)) ^ 2
  let c := (B * Real.log N) ^ 2
  let d := 2 * N * Real.log N
  have hd : 0 < d := mul_pos (mul_pos two_pos (zero_lt_one.trans hN)) (Real.log_pos hN)
  obtain ⟨hgap_nonneg, hgap_le⟩ := sum_clipping_error s w c (sq_nonneg _)
  change (∑ k ∈ s.filter (fun k => c < w k), w k) / d < ε / 3 at htailN
  have hgap : (∑ k ∈ s, w k) / d - (∑ k ∈ s, min (w k) c) / d < ε / 3 := by
    rw [← sub_div]
    exact (div_le_div_of_nonneg_right hgap_le hd.le).trans_lt htailN
  have hclip_le : (∑ k ∈ s, min (w k) c) / d ≤ (∑ k ∈ s, w k) / d :=
    div_le_div_of_nonneg_right (sub_nonneg.mp hgap_nonneg) hd.le
  change dist ((∑ k ∈ s, min (w k) c) / d) (1 - (B + 1) * Real.exp (-B)) < ε / 3 at hclipN
  change dist ((∑ k ∈ s, w k) / d) 1 < ε
  rw [Real.dist_eq, abs_lt] at hclipN ⊢
  constructor <;> linarith [hclipN.1, hclipN.2]

end OMA.R_oeis_a074741_R1
