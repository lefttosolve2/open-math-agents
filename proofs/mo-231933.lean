import OMAStatements.S_mo_231933
import Mathlib

open scoped Topology
open OMA.S_mo_231933

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨by unfold charge; norm_num, ?_, ?_⟩
  · intro m hm
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    unfold charge
    push_cast
    have h1 : (0:ℝ) < m*(m+1) := by nlinarith
    have h2 : (0:ℝ) < (m+1)*(m+1+1) := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_one h1]; nlinarith
    · rw [sub_lt_sub_iff_left]
      exact div_lt_div_of_pos_left (by norm_num) h1 (by nlinarith)
    · have : (0:ℝ) < 6/(m*(m+1)) := by positivity
      linarith
  · have h1 : Filter.Tendsto (fun m : ℕ => (m:ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun m : ℕ => (m:ℝ)*((m:ℝ)+1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun m => by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; nlinarith) h1
    have h3 := (tendsto_const_nhds (x := (6:ℝ))).div_atTop h2
    have h5 : Filter.Tendsto charge Filter.atTop (𝓝 (1 - 0)) := (tendsto_const_nhds (x := (1:ℝ))).sub h3
    rw [sub_zero] at h5
    exact h5
