import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R3
import Mathlib

/-!
# Olivier's theorem for monotone sequences with bounded partial sums

Step H2 of reduction R40.H2.R3 of Erdős 142 (reduction by @bennybuoy): if u is nonnegative and
antitone with bounded partial sums, then for every δ > 0 eventually j u_j ≤ δ. This is Olivier's
theorem (1827), a classical result formalized here.

Proof. Bounded partial sums of a nonnegative sequence make it summable. The partial sums S_n
are then within ε/4 of the sum for n ≥ N. For j ≥ 2N, monotonicity gives
(j - ⌊j/2⌋) u_j ≤ S_j - S_⌊j/2⌋ < ε/2, and j ≤ 2 (j - ⌊j/2⌋), so j u_j → 0.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3.H2 := by
  rintro f ha h0 ⟨C, hC⟩ δ hδ
  have ht := (summable_of_sum_range_le h0 hC).hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (δ / 4) (by linarith)
  refine Filter.eventually_atTop.2 ⟨2 * N, fun j hj => ?_⟩
  have h1 := abs_lt.mp (hN (j / 2) (by omega))
  have h2 := abs_lt.mp (hN j (by omega))
  have h := Finset.card_nsmul_le_sum (Finset.Ico (j / 2) j) f (f j)
    fun i hi => ha (Finset.mem_Ico.mp hi).2.le
  rw [Nat.card_Ico, nsmul_eq_mul, Finset.sum_Ico_eq_sub _ (Nat.div_le_self j 2)] at h
  have : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * (j - j / 2))
  nlinarith [h0 j]
