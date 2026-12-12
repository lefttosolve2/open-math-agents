import OMAStatements.S_oeis_a088568

-- Reduction oeis-a088568.R1 of A088568: 3*n - 2*(partial sums of Kolakoski sequence A000002).
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a088568_R1

open Filter OMA.S_oeis_a088568

/-- Every complemented prefix occurs as a factor. Closure of the factor language under
letterwise complementation would imply this property. -/
def H1 : Prop :=
  ∀ K : ℕ → ℕ, IsKolakoski K → ∀ n : ℕ,
    ∃ i : ℕ, ∀ k < n, K (i + k) + K k = 3

/-- The mean letter value of a length-`n` factor becomes independent of its starting
position, uniformly as `n` grows. This concerns only the one-letter observable of the shift. -/
def H2 : Prop :=
  ∀ K : ℕ → ℕ, IsKolakoski K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ,
      |(∑ k ∈ Finset.range n, (K (i + k) : ℝ)) -
        ∑ k ∈ Finset.range n, (K (j + k) : ℝ)| < ε * (n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088568.main := by
  intro h1 h2 K hK
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h2 K hK ε hε, eventually_gt_atTop (0 : ℕ)] with n hagreement hn
  obtain ⟨i, hcomplement⟩ := h1 K hK n
  have hsum : (∑ k ∈ Finset.range n, (K (i + k) : ℝ)) +
      (∑ k ∈ Finset.range n, (K k : ℝ)) = 3 * (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _k ∈ Finset.range n, (3 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact_mod_cast hcomplement k (Finset.mem_range.mp hk)
      _ = _ := by simp [mul_comm]
  have hdeficit : (a K n : ℝ) = (∑ k ∈ Finset.range n, (K (i + k) : ℝ)) -
      (∑ k ∈ Finset.range n, (K k : ℝ)) := by
    unfold a
    push_cast
    linarith only [hsum]
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnreal, div_lt_iff₀ hnreal, hdeficit]
  simpa only [zero_add] using hagreement i 0

end OMA.R_oeis_a088568_R1
