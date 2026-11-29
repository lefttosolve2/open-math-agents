import OMAStatements.S_oeis_a320192
import Mathlib

namespace A320192Proof
open Finset Real Filter Topology

/-- Real partial sums `Sum_{k=1..m} 1/k^2`. -/
noncomputable def R (m : ℕ) : ℝ := ∑ k ∈ range m, 1 / ((k : ℝ) + 1) ^ 2

lemma R_eq (m : ℕ) : ((OMA.S_oeis_a320192.S m : ℚ) : ℝ) = R m := by
  simp [OMA.S_oeis_a320192.S, R]

lemma R_succ (m : ℕ) : R (m + 1) = R m + 1 / ((m : ℝ) + 1) ^ 2 := by
  simp [R, sum_range_succ]

lemma R_mono : Monotone R := by
  refine monotone_nat_of_le_succ (fun m => ?_)
  rw [R_succ]
  have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) ^ 2 := by positivity
  linarith

/-- Lower telescoping potential. -/
noncomputable def f (k : ℕ) : ℝ := 1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)

lemma step_lower (k : ℕ) (hk : 1 ≤ k) : f k - f (k + 1) < 1 / ((k : ℝ) + 1) ^ 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h : 1 / ((k : ℝ) + 1) ^ 2 - (f k - f (k + 1)) = 1 / (2 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
    unfold f; push_cast; field_simp; ring
  have : (0 : ℝ) < 1 / (2 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by positivity
  linarith

lemma step_upper (k : ℕ) (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1) ^ 2 = 1 / ((k : ℝ) * ((k : ℝ) + 1) ^ 2) := by
    field_simp; ring
  have : (0 : ℝ) ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1) ^ 2) := by positivity
  linarith

lemma lower (n : ℕ) (hn : 1 ≤ n) (N : ℕ) (h : n ≤ N) : R n + f n - f N ≤ R N := by
  induction N, h using Nat.le_induction with
  | base => linarith
  | succ N hN ih =>
    rw [R_succ]
    have := step_lower N (le_trans hn hN)
    push_cast at this ⊢
    linarith

lemma upper (n : ℕ) (hn : 1 ≤ n) (N : ℕ) (h : n ≤ N) : R N + 1 / (N : ℝ) ≤ R n + 1 / (n : ℝ) := by
  induction N, h using Nat.le_induction with
  | base => linarith
  | succ N hN ih =>
    rw [R_succ]
    have := step_upper N (le_trans hn hN)
    push_cast
    linarith

lemma tendsto_R : Tendsto R atTop (𝓝 (π ^ 2 / 6)) := by
  have h := hasSum_zeta_two.tendsto_sum_nat
  have h2 := (tendsto_add_atTop_iff_nat 1).mpr h
  convert h2 using 1
  funext N
  simp [R, sum_range_succ']

lemma tendsto_inv : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

lemma tendsto_f : Tendsto f atTop (𝓝 0) := by
  have := tendsto_inv.sub ((tendsto_inv.pow 2).const_mul (1 / 2))
  convert this using 1
  · funext k; unfold f; ring
  · simp

lemma tail_lower (n : ℕ) (hn : 1 ≤ n) : R n + f n < π ^ 2 / 6 := by
  have hlim : Tendsto (fun N => R N + f N) atTop (𝓝 (π ^ 2 / 6 + 0)) :=
    tendsto_R.add tendsto_f
  have hle : R (n + 1) + f (n + 1) ≤ π ^ 2 / 6 + 0 := by
    refine ge_of_tendsto hlim ?_
    rw [eventually_atTop]
    exact ⟨n + 1, fun N hN => by
      have := lower (n + 1) (by omega) N hN
      linarith⟩
  have := step_lower n hn
  rw [R_succ] at hle
  linarith

lemma tail_upper (n : ℕ) (hn : 1 ≤ n) : π ^ 2 / 6 < R n + 1 / (n : ℝ) := by
  have hlim : Tendsto (fun N => R N + 1 / (N : ℝ)) atTop (𝓝 (π ^ 2 / 6 + 0)) :=
    tendsto_R.add tendsto_inv
  have hle : π ^ 2 / 6 + 0 ≤ R (n + 1) + 1 / ((n + 1 : ℕ) : ℝ) := by
    refine le_of_tendsto hlim ?_
    rw [eventually_atTop]
    exact ⟨n + 1, fun N hN => upper (n + 1) (by omega) N hN⟩
  rw [R_succ] at hle
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h : 1 / (n : ℝ) - (1 / ((n : ℝ) + 1) ^ 2 + 1 / ((n : ℝ) + 1)) =
      1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by
    field_simp; ring
  have : (0 : ℝ) < 1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by positivity
  push_cast at hle
  linarith

end A320192Proof

open A320192Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a320192.main := by
  intro n hn m hm hmn
  rw [R_eq, R_eq]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := tail_lower n hn
  have hu := tail_upper n hn
  set x := R n - (Real.pi ^ 2 / 6 - 1 / (n : ℝ)) with hx
  have hx0 : 0 < x := by linarith
  have hx1 : x < 1 / (2 * (n : ℝ) ^ 2) := by unfold f at hl; linarith
  rw [abs_of_pos hx0]
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · -- m < n
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    have hm' : R m ≤ R p := R_mono (by omega)
    have hs := R_succ p
    have hsq : 1 / ((p : ℝ) + 1) ^ 2 = 2 * (1 / (2 * (((p + 1 : ℕ) : ℝ)) ^ 2)) := by
      push_cast; field_simp
    refine lt_abs.mpr (Or.inr ?_)
    linarith
  · -- m > n
    have hm' : R (n + 1) ≤ R m := R_mono (by omega)
    have hs := R_succ n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    refine lt_abs.mpr (Or.inl ?_)
    linarith
