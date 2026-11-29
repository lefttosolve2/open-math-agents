import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1

/-!
# Multiplicative Density-Boost and Exponential-Length Transfer for 6-AP Unit Increment

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1.H1` (single-step unit
log-density increment `p' + 1 ≤ p` with `D₀ / √p` double-log scale loss for 6-AP-free sets) to:

1. `H1` (affine pullback density-and-scale transfer): an `e`-fold density increase on an affine
   subprogression `{a + (i - 1) * q : 1 ≤ i ≤ M}` of length `M ≥ N ^ exp(-r)` yields a nonempty
   pullback `U ⊆ [1, M]` satisfying `p' + 1 ≤ p` and `log log N ≤ log log M + r`.
2. `H2` (multiplicative 6-AP subprogression increment core): every sufficiently sparse 6-AP-free
   subset `S ⊆ [1, N]` in the square-root budget regime admits an affine subprogression with an
   `e`-fold density boost and length at least `N ^ exp(-D₀ / √(log (2N / |S|)))`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H1_R1

open Real

/-- Affine pullback conversion from an `e`-fold subprogression density boost and exponential
length lower bound to unit log-density descent with double-logarithmic scale bound. -/
def H1 : Prop :=
  ∀ (N M a q : ℕ) (S : Finset ℕ) (r : ℝ),
    2 ≤ N → 2 ≤ M → 0 < q → 0 < r → 0 < S.card →
    3 ≤ Real.log (2 * (N : ℝ) / (S.card : ℝ)) →
    Real.exp 1 * (M : ℝ) * (S.card : ℝ) ≤
      (N : ℝ) * ((S ∩ (Finset.Icc 1 M).image (fun i => a + (i - 1) * q)).card : ℝ) →
    (N : ℝ) ^ Real.exp (-r) ≤ (M : ℝ) →
    let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)
    0 < U.card ∧
      max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ))) + 1 ≤
        max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ∧
      Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + r

/-- Multiplicative `e`-fold density increment core for 6-AP-free subsets with exponential
subprogression length retention. -/
def H2 : Prop :=
  ∃ D₀ L₀ T₀ : ℝ, 0 < D₀ ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 6, a + i * d ∈ S) →
    T₀ < Real.log (2 * (N : ℝ) / (S.card : ℝ)) →
    L₀ * Real.sqrt (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ≤ Real.log (Real.log (N : ℝ)) →
    ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
      Real.exp 1 * (M : ℝ) * (S.card : ℝ) ≤
        (N : ℝ) * ((S ∩ (Finset.Icc 1 M).image (fun i => a + (i - 1) * q)).card : ℝ) ∧
      (N : ℝ) ^ Real.exp (-(D₀ / Real.sqrt (Real.log (2 * (N : ℝ) / (S.card : ℝ))))) ≤ (M : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨D₀, L₀, T₀, hD₀, hinc⟩ := h2
  refine ⟨D₀, L₀, max T₀ 3, hD₀, ?_⟩
  intro N S hN2 hSsub hSpos hSfree
  dsimp only
  intro hpT hbudget
  have h3lt : 3 < max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) :=
    lt_of_le_of_lt (le_max_right T₀ 3) hpT
  have hlog_gt3 : 3 < Real.log (2 * (N : ℝ) / (S.card : ℝ)) := by
    by_contra hle
    push Not at hle
    have hmax : max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ≤ 3 := max_le (by norm_num) hle
    linarith
  have hp_eq : max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) =
      Real.log (2 * (N : ℝ) / (S.card : ℝ)) := max_eq_right (by linarith)
  rw [hp_eq] at hpT hbudget
  have hTlt : T₀ < Real.log (2 * (N : ℝ) / (S.card : ℝ)) :=
    lt_of_le_of_lt (le_max_left T₀ 3) hpT
  obtain ⟨a, q, M, hq0, hM2, hcont, hdens, hscale⟩ := hinc N S hN2 hSsub hSpos hSfree hTlt hbudget
  have hlog_pos : 0 < Real.log (2 * (N : ℝ) / (S.card : ℝ)) := by linarith
  have hr_pos : 0 < D₀ / Real.sqrt (Real.log (2 * (N : ℝ) / (S.card : ℝ))) := by positivity
  obtain ⟨hUpos, hstep, hll⟩ := h1 N M a q S
    (D₀ / Real.sqrt (Real.log (2 * (N : ℝ) / (S.card : ℝ))))
    hN2 hM2 hq0 hr_pos hSpos hlog_gt3.le hdens hscale
  refine ⟨a, q, M, hq0, hM2, hcont, hUpos, hstep, ?_⟩
  simpa [hp_eq] using hll

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H1_R1
