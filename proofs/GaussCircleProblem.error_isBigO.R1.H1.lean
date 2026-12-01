import OMAReductions.R_GaussCircleProblem_error_isBigO_R1
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_GaussCircleProblem_error_isBigO_R1.H1 := by
  classical
  intro h
  have hT : ∀ k : ℕ, ∃ t : ℕ, ∀ r : ℝ, (t : ℝ) ≤ r →
      |GaussCircleProblem.E r| ≤ r ^ ((1 : ℝ) / 2 + 1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨a, ha⟩ := h k
    obtain ⟨t, ht⟩ := exists_nat_ge a
    exact ⟨t, fun r hr => ha r (ht.trans hr)⟩
  choose t ht using hT
  let U : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup t + k
  have hUT : ∀ k, t k ≤ U k := fun k =>
    le_trans (Finset.le_sup (f := t) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      (Nat.le_add_right _ _)
  have hUk : ∀ k, k ≤ U k := fun k => Nat.le_add_left _ _
  let K : ℝ → ℕ := fun x => Nat.findGreatest (fun k => (U k : ℝ) ≤ x) ⌊x⌋₊
  have hK : Tendsto K atTop atTop := by
    rw [tendsto_atTop]
    intro k
    rw [eventually_atTop]
    refine ⟨(U k : ℝ), fun x hx => ?_⟩
    have hkx : k ≤ ⌊x⌋₊ :=
      Nat.le_floor ((by exact_mod_cast hUk k : (k : ℝ) ≤ U k).trans hx)
    exact Nat.le_findGreatest (P := fun k => (U k : ℝ) ≤ x) hkx hx
  have h1 : Tendsto (fun x => (K x : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hK)
  refine ⟨fun x => 1 / ((K x : ℝ) + 1), h1.inv_tendsto_atTop.congr (fun x => by simp [one_div]), ?_⟩
  refine Asymptotics.IsBigO.of_bound 1 ?_
  rw [eventually_atTop]
  refine ⟨(U 0 : ℝ), fun r hr => ?_⟩
  have hspec : (U (K r) : ℝ) ≤ r :=
    Nat.findGreatest_spec (P := fun k => (U k : ℝ) ≤ r) (Nat.zero_le _) hr
  have hb := ht (K r) r (le_trans (by exact_mod_cast hUT (K r)) hspec)
  have hr0 : (0 : ℝ) ≤ r := le_trans (Nat.cast_nonneg _) hr
  have hp0 : (0 : ℝ) ≤ r ^ ((1 : ℝ) / 2 + 1 / ((K r : ℝ) + 1)) := Real.rpow_nonneg hr0 _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hp0, one_mul]
  exact hb
