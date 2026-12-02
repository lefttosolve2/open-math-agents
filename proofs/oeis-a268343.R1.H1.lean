import OMAReductions.R_oeis_a268343_R1
import Mathlib

/-!
Step oeis-a268343.R1.H1: hypothesis H1 of reduction oeis-a268343.R1.

From the integer bounds to the limit `1/4`.  Write `H x` for the hermit count and `π x` for
`Nat.primeCounting x`.  The integer core says that for every `k` and all large `x`

  `(k+1) |4 H x - π x| < 4 π x`,

so, dividing by the positive quantity `4 π x`,

  `|H x / π x - 1/4| = |4 H x - π x| / (4 π x) < 1/(k+1)`.

Given `ε > 0`, choose `k` with `1/(k+1) < ε` (Archimedean property) and then `x` large enough that
`π x ≥ 2`, which is past the point where `π` is nonzero: this gives `|H x / π x - 1/4| < ε`, i.e. the
claimed convergence.  (No sorry, no extra axioms.)
-/

open OMA.R_oeis_a268343_R1 Filter OMA.S_oeis_a268343

namespace OeisA268343Density

/-- Difference from the limit, written over a common denominator. -/
theorem ratio_sub_quarter (H π : ℝ) (hπ : π ≠ 0) :
    H / π - 1 / 4 = (4 * H - π) / (4 * π) := by
  field_simp

/-- The integer core controls the distance to `1/4`. -/
theorem dist_lt_of_core (H π : ℝ) (hπ : 0 < π) (k : ℕ)
    (h : ((k : ℝ) + 1) * |4 * H - π| < 4 * π) :
    |H / π - 1 / 4| < 1 / ((k : ℝ) + 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfour : (0 : ℝ) < 4 * π := by positivity
  have hkey : |4 * H - π| < 4 * π / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hkpos]
    linarith [h]
  have hquot : |4 * H - π| / (4 * π) < 1 / ((k : ℝ) + 1) := by
    have h2 : |4 * H - π| / (4 * π) < (4 * π / ((k : ℝ) + 1)) / (4 * π) :=
      div_lt_div_of_pos_right hkey hfour
    have h3 : ((4 : ℝ) * π / ((k : ℝ) + 1)) / (4 * π) = 1 / ((k : ℝ) + 1) := by
      field_simp
    rwa [h3] at h2
  calc |H / π - 1 / 4| = |4 * H - π| / (4 * π) := by
        rw [ratio_sub_quarter H π (ne_of_gt hπ), abs_div, abs_of_pos hfour]
    _ < 1 / ((k : ℝ) + 1) := hquot

end OeisA268343Density

theorem OMA.solution : OMA.R_oeis_a268343_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) < ε := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / ε)
    refine ⟨k, ?_⟩
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hkpos, div_lt_iff₀ hε] at *
    nlinarith [hk]
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 2, ?_⟩
  intro x hx
  have hxge : N₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hcore := hN₀ x hxge
  have hpi_pos_nat : 0 < Nat.primeCounting x := by
    rcases Nat.eq_zero_or_pos (Nat.primeCounting x) with h0 | hpos
    · rw [Nat.primeCounting_eq_zero_iff] at h0
      omega
    · exact hpos
  have hcoreR1 : ((k : ℝ) + 1) * |4 * (hermitCount x : ℝ) - 1 * (Nat.primeCounting x : ℝ)|
      < 4 * (Nat.primeCounting x : ℝ) := by
    have hc : (((k : ℤ) + 1) *
        |4 * ((hermitCount x : ℕ) : ℤ) - 1 * ((Nat.primeCounting x : ℕ) : ℤ)| : ℤ)
        < ((4 * (Nat.primeCounting x : ℤ) : ℤ)) := hcore
    exact_mod_cast hc
  have hcoreR : ((k : ℝ) + 1) * |4 * (hermitCount x : ℝ) - (Nat.primeCounting x : ℝ)|
      < 4 * (Nat.primeCounting x : ℝ) := by
    simpa using hcoreR1
  have hpi : (0 : ℝ) < (Nat.primeCounting x : ℝ) := by exact_mod_cast hpi_pos_nat
  have hdist := OeisA268343Density.dist_lt_of_core (hermitCount x : ℝ) (Nat.primeCounting x : ℝ)
    hpi k hcoreR
  rw [Real.dist_eq]
  calc |(hermitCount x : ℝ) / (Nat.primeCounting x : ℝ) - 1 / 4|
      < 1 / ((k : ℝ) + 1) := hdist
    _ < ε := hk
