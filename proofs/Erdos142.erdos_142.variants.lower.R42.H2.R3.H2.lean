import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R3
import Mathlib

/-!
# Step: Olivier's theorem, `j u j → 0` for a nonincreasing nonnegative summable sequence

Let `u` be nonincreasing and nonnegative with bounded partial sums (so summable). Then `j u j` is eventually at
most any `δ > 0` (`olivier`), which is the statement in each of the forms `oliv_a`, `oliv_b`, `oliv_c`.

Proof. The partial sums converge, so for large `j` the sums up to `j` and up to `j / 2` are within `δ / 4` of the
limit and `∑_{j/2 ≤ i < j} u i < δ / 2`. That sum has `j - j / 2 ≥ j / 2` terms, each at least `u j`, so
`(j / 2) u j < δ / 2`.
-/

namespace E142Oliv

/-- Olivier's theorem: for a nonincreasing nonnegative summable `u`, `j u j` is eventually at most `δ`.
The partial sums are Cauchy, so `∑_{j/2 ≤ i < j} u i < δ / 2` for large `j`, and that sum has at least `j / 2`
terms, each at least `u j`. -/
theorem olivier (u : ℕ → ℝ) (hu : Antitone u) (h0 : ∀ j, 0 ≤ u j) (hs : Summable u) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in Filter.atTop, (j : ℝ) * u j ≤ δ := by
  intro δ hδ
  have hT := hs.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hT
  obtain ⟨M, hM⟩ := hT (δ / 4) (by linarith)
  filter_upwards [Filter.eventually_ge_atTop (2 * M)] with j hj
  have h1 := hM j (by omega)
  have h2 := hM (j / 2) (by omega)
  rw [Real.dist_eq] at h1 h2
  have hsplit : ∑ i ∈ Finset.range j, u i =
      ∑ i ∈ Finset.range (j / 2), u i + ∑ i ∈ Finset.Ico (j / 2) j, u i := by
    exact (Finset.sum_range_add_sum_Ico u (Nat.div_le_self j 2)).symm
  have hlow : ((j - j / 2 : ℕ) : ℝ) * u j ≤ ∑ i ∈ Finset.Ico (j / 2) j, u i := by
    have h : ∑ _i ∈ Finset.Ico (j / 2) j, u j ≤ ∑ i ∈ Finset.Ico (j / 2) j, u i :=
      Finset.sum_le_sum (fun i hi => hu (Finset.mem_Ico.1 hi).2.le)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h
    exact h
  have hhalf : (j : ℝ) / 2 ≤ ((j - j / 2 : ℕ) : ℝ) := by
    have h : j ≤ 2 * (j - j / 2) := by omega
    have h' : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have h3 : ∑ i ∈ Finset.Ico (j / 2) j, u i < δ / 2 := by
    have a1 := abs_lt.1 h1
    have a2 := abs_lt.1 h2
    linarith [a1.2, a2.1, hsplit]
  have h4 := mul_le_mul_of_nonneg_right hhalf (h0 j)
  have e : (j : ℝ) * u j = 2 * ((j : ℝ) / 2 * u j) := by ring
  rw [e]
  linarith

theorem oliv_a : ∀ u : ℕ → ℝ, Antitone u → (∀ j, 0 ≤ u j) → Summable u →
    Filter.Tendsto (fun j : ℕ => (j : ℝ) * u j) Filter.atTop (nhds 0) := by
  intro u hu h0 hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (olivier u hu h0 hs (ε / 2) (by linarith))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hnn : 0 ≤ (n : ℝ) * u n := mul_nonneg (Nat.cast_nonneg _) (h0 n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

theorem oliv_b : ∀ u : ℕ → ℝ, Antitone u → (∀ j, 0 ≤ u j) →
    (∃ C : ℝ, ∀ n, ∑ j ∈ Finset.range n, u j ≤ C) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in Filter.atTop, (j : ℝ) * u j ≤ δ := by
  intro u hu h0 hC
  obtain ⟨C, hC⟩ := hC
  exact olivier u hu h0 (summable_of_sum_range_le h0 hC)

theorem oliv_c : ∀ u : ℕ → ℝ, (∀ j, 0 ≤ u j) → Antitone u →
    (∃ C : ℝ, ∀ n : ℕ, (∑ j ∈ Finset.range n, u j) ≤ C) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in Filter.atTop, (j : ℝ) * u j ≤ δ :=
  fun u h0 hu hC => oliv_b u hu h0 hC

end E142Oliv

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3.H2 :=
  E142Oliv.oliv_c
