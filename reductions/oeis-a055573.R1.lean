import OMAStatements.S_oeis_a055573
import Mathlib

/-!
The reduced denominator of the final convergent is the denominator of the harmonic number.
The logarithmic changes between consecutive convergents telescope to its logarithm. We
separate the arithmetic growth of this denominator from the even and odd contributions to
its logarithmic growth per continued-fraction term.

The arithmetic limit in `H1` is known for Mathlib's `harmonic` via `PNT.den_lim`.
See https://github.com/lefttosolve2/open-math-agents/blob/b408aea1585be9453e62a32113f827ecd4cefdfc/proofs/oeis-a114467.lean#L995-L1032
The even and odd contributions are measured along the specific harmonic rationals.
-/

namespace OMA.R_oeis_a055573_R1

open Filter Topology Real OMA.S_oeis_a055573

/-- The logarithm of the harmonic denominator grows asymptotically as the index. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => log ((H n).den : ℝ) / n) atTop (𝓝 1)

/-- Even-indexed increments of the log denominator, divided by the total number of terms. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    let d := fun k => log (((GenContFract.of (H n)).convs k).den : ℝ)
    (∑ k ∈ (Finset.range (a n - 1)).filter (fun k => k % 2 = 0),
      (d (k + 1) - d k)) / (a n : ℝ)) atTop (𝓝 (π ^ 2 / (24 * log 2)))

/-- Odd-indexed increments of the log denominator, divided by the total number of terms. -/
def H3 : Prop :=
  Tendsto (fun n : ℕ =>
    let d := fun k => log (((GenContFract.of (H n)).convs k).den : ℝ)
    (∑ k ∈ (Finset.range (a n - 1)).filter (fun k => ¬ k % 2 = 0),
      (d (k + 1) - d k)) / (a n : ℝ)) atTop (𝓝 (π ^ 2 / (24 * log 2)))

lemma final_convergent (n : ℕ) :
    (GenContFract.of (H n)).convs (a n - 1) = H n := by
  apply (GenContFract.of_correctness_of_terminatedAt (v := H n) ?_).symm
  apply GenContFract.terminatedAt_iff_partDen_none.mpr
  have h : {k | (GenContFract.of (H n)).partDens.get? k = none}.Nonempty := by
    obtain ⟨k, hk⟩ := GenContFract.terminates_of_rat (H n)
    exact ⟨k, GenContFract.terminatedAt_iff_partDen_none.mp hk⟩
  simpa [a] using Nat.sInf_mem h

lemma log_denominator_telescope (n : ℕ) :
    let d := fun k => log (((GenContFract.of (H n)).convs k).den : ℝ)
    (∑ k ∈ Finset.range (a n - 1), (d (k + 1) - d k)) = log ((H n).den : ℝ) := by
  intro d
  rw [Finset.sum_range_sub d]
  dsimp [d]
  rw [final_convergent, GenContFract.zeroth_conv_eq_h, GenContFract.of_h_eq_floor]
  simp

lemma parity_div_eq (n : ℕ) :
    let d := fun k => log (((GenContFract.of (H n)).convs k).den : ℝ)
    (∑ k ∈ (Finset.range (a n - 1)).filter (fun k => k % 2 = 0),
      (d (k + 1) - d k)) / (a n : ℝ) +
    (∑ k ∈ (Finset.range (a n - 1)).filter (fun k => ¬ k % 2 = 0),
      (d (k + 1) - d k)) / (a n : ℝ) = log ((H n).den : ℝ) / (a n : ℝ) := by
  intro d
  rw [← add_div, Finset.sum_filter_add_sum_filter_not]
  exact congrArg (fun x : ℝ => x / (a n : ℝ)) (log_denominator_telescope n)

lemma harmonic_eq_mathlib (n : ℕ) : H n = harmonic n := by
  simp [H, harmonic_eq_sum_Icc, one_div]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a055573.main := by
  intro hDen hEven hOdd
  have hMean : Tendsto (fun n : ℕ => log ((H n).den : ℝ) / (a n : ℝ)) atTop
      (𝓝 (π ^ 2 / (24 * log 2) + π ^ 2 / (24 * log 2))) := by
    exact (hEven.add hOdd).congr' (Eventually.of_forall parity_div_eq)
  have hLogTwo : 0 < log 2 := Real.log_pos (by norm_num)
  have hRate : 1 / (π ^ 2 / (24 * log 2) + π ^ 2 / (24 * log 2)) = 12 * log 2 / π ^ 2 := by
    field_simp [Real.pi_ne_zero, hLogTwo.ne']
    ring
  have h := hDen.div hMean (by positivity)
  rw [hRate] at h
  refine h.congr' ?_
  filter_upwards [hDen.eventually_ne one_ne_zero] with n hn
  have hlog : log ((H n).den : ℝ) ≠ 0 := fun hz => hn (by simp [hz])
  exact div_div_div_cancel_left' (n : ℝ) (a n : ℝ) hlog

end OMA.R_oeis_a055573_R1
