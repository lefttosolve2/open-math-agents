import OMAStatements.S_oeis_a301719
import Mathlib

namespace OMA.A301719Proof

open OMA.S_oeis_a301719

lemma initialValues :
    a 0 = 1 ∧ a 1 = 6 ∧ a 2 = 17 ∧ a 3 = 34 ∧ a 4 = 57 ∧ a 5 = 85 ∧ a 6 = 118 := by
  decide

lemma fiveSteps (n : ℕ) : shell (n + 6) = shell (n + 1) + 28 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change shell (n + 7) = shell (n + 2) + 28
    have h : shell (n + 7) = shell (n + 6) + shell (n + 2) - shell (n + 1) := by
      rw [shell]
    rw [h, ih]
    omega

lemma shellBounds (n : ℕ) :
    28 * ((n : ℝ) + 1) - 3 ≤ 5 * (shell (n + 1) : ℝ) ∧
    5 * (shell (n + 1) : ℝ) ≤ 28 * ((n : ℝ) + 1) + 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 5 with hn | hn
    · interval_cases n <;> norm_num [shell]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      have h := ih k (by omega)
      rw [show k + 5 + 1 = k + 6 by omega, fiveSteps]
      push_cast
      constructor <;> linarith [h.1, h.2]

lemma sumBounds (n : ℕ) :
    14 * (n : ℝ) ^ 2 + 11 * n + 5 ≤ 5 * (a n : ℝ) ∧
    5 * (a n : ℝ) ≤ 14 * (n : ℝ) ^ 2 + 17 * n + 5 := by
  induction n with
  | zero => norm_num [a, shell]
  | succ n ih =>
    have step : a (n + 1) = a n + shell (n + 1) := by
      unfold a
      rw [Finset.sum_range_succ]
    have h := shellBounds n
    rw [step]
    push_cast
    constructor <;> nlinarith [h.1, h.2, ih.1, ih.2]

end OMA.A301719Proof

open OMA.S_oeis_a301719 OMA.A301719Proof Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a301719.main := by
  have invLimit : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have oneLimit : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have twoLimit : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have upperLimit : Tendsto (fun n : ℕ => 1 + 2 * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using oneLimit.add (twoLimit.mul invLimit)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' oneLimit upperLimit ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : 0 < 14 * (n : ℝ) ^ 2 / 5 := by positivity
    apply (le_div_iff₀ hd).2
    nlinarith [(sumBounds n).1]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (n : ℝ) ≠ 0 := by linarith
    have hd : 0 < 14 * (n : ℝ) ^ 2 / 5 := by positivity
    apply (div_le_iff₀ hd).2
    have he : (1 + 2 * (n : ℝ)⁻¹) * (14 * (n : ℝ) ^ 2 / 5) =
        (14 * (n : ℝ) ^ 2 + 28 * n) / 5 := by
      field_simp [h0] <;> ring
    rw [he]
    linarith [(sumBounds n).2]
