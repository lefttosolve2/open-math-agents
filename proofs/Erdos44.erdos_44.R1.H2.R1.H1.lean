import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1
import Mathlib

/-!
Step `Erdos44.erdos_44.R1.H2.R1.H1`: the integer family `(m-1)^2 M <= (m |S|)^2` at every index `m`
gives `(1 - delta) sqrt(M) <= |S|` for every `delta > 0`.

Argument. Fix `delta > 0` and `L`. Take the index `m = floor(1/delta) + 1`, so `m >= 1` and

    (A)   1/m <= delta,

which is the only Archimedean step: `1/delta < floor(1/delta) + 1 = m`, so `1 < m delta`, and dividing
by `m > 0` gives (A).

The integer family at this `m` supplies `M >= L` and `S` with `P M S` and
`(m-1)^2 * M <= (m * |S|)^2`. Cast to the reals and take square roots by squaring:

* `((m-1) sqrt M)^2 = (m-1)^2 * M <= (m |S|)^2` (using `sqrt(M)^2 = M` for `M >= 0`);
* both sides are nonnegative, so `(m-1) sqrt M <= m |S|`;
* divide by `m > 0`: `((m-1)/m) sqrt M <= |S|`.

Finally `(m-1)/m = 1 - 1/m >= 1 - delta` by (A), and `sqrt M >= 0`, so

    (1 - delta) sqrt M <= |S|.

Nothing about `P` is used, so the statement is uniform in `P`; the whole combinatorial content stays in
the hypothesis, and here we only convert a fixed-constant integer bound into the real estimate with the
`1 - delta` slack.
-/

namespace OMA.Erdos44SqrtTransfer

open Filter

theorem bridge : OMA.R_Erdos44_erdos_44_R1_H2_R1.H1 := by
  intro P hP δ hδ L
  -- the Archimedean choice of the index, with its quantitative content (A)
  obtain ⟨m, hm1, hmδ⟩ : ∃ m : ℕ, 1 ≤ m ∧ 1 / (m : ℝ) ≤ δ := by
    refine ⟨⌊1 / δ⌋₊ + 1, by omega, ?_⟩
    push_cast
    have h1 : 1 / δ < ((⌊1 / δ⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one _
    have hpos : (0 : ℝ) < ((⌊1 / δ⌋₊ : ℝ) + 1) := by positivity
    rw [div_le_iff₀ hpos]
    have hmul : 1 < δ * ((⌊1 / δ⌋₊ : ℝ) + 1) := by
      have hlt := mul_lt_mul_of_pos_left h1 hδ
      rw [mul_one_div, div_self hδ.ne'] at hlt
      linarith
    linarith
  obtain ⟨M, hM, S, hPS, hineq⟩ := hP m hm1 L
  refine ⟨M, hM, S, hPS, ?_⟩
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1]
    norm_num
  -- the integer bound, cast to the reals
  have hR : (((m - 1 : ℕ) : ℝ)) ^ 2 * (M : ℝ) ≤ ((m : ℝ) * (S.card : ℝ)) ^ 2 := by
    exact_mod_cast hineq
  -- square roots, by squaring
  have hsq : (((m - 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ)) ^ 2 = (((m - 1 : ℕ) : ℝ)) ^ 2 * (M : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hle : ((m : ℝ) - 1) * Real.sqrt (M : ℝ) ≤ (m : ℝ) * (S.card : ℝ) := by
    have h2 : (((m - 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ)) ^ 2 ≤ ((m : ℝ) * (S.card : ℝ)) ^ 2 := by
      rw [hsq]; exact hR
    have ha : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ (m : ℝ) * (S.card : ℝ) := by positivity
    rw [hcast] at h2 ha
    exact (sq_le_sq₀ ha hb).1 h2
  -- the slack
  have hstep : (1 - δ) ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    have heq : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by field_simp
    rw [heq]
    linarith
  have hsqrt : (0 : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
  calc (1 - δ) * Real.sqrt (M : ℝ) ≤ (((m : ℝ) - 1) / (m : ℝ)) * Real.sqrt (M : ℝ) :=
        mul_le_mul_of_nonneg_right hstep hsqrt
    _ = (1 / (m : ℝ)) * (((m : ℝ) - 1) * Real.sqrt (M : ℝ)) := by field_simp
    _ ≤ (1 / (m : ℝ)) * ((m : ℝ) * (S.card : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (S.card : ℝ) := by field_simp

end OMA.Erdos44SqrtTransfer

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R1_H2_R1.H1 :=
  OMA.Erdos44SqrtTransfer.bridge
