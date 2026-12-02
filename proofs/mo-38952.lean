import OMAStatements.S_mo_38952
import Mathlib

open OMA.S_mo_38952 Filter
open scoped BigOperators Topology

theorem OMA.solution : type_of% @OMA.S_mo_38952.main := by
  classical
  refine ⟨(1, 0), by norm_num, ?_, ?_⟩
  · intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    let v : ZMod p × ZMod p := (1, 0)
    have hv : v ≠ 0 := by
      intro h
      have h' := congrArg Prod.fst h
      simp [v] at h'
    refine ⟨Submodule.span (ZMod p) {v}, finrank_span_singleton hv, ?_⟩
    exact Submodule.subset_span (by simp [v])
  · have ht : Tendsto (fun i : ℕ => (Nat.nth Nat.Prime i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOf_prime).tendsto_atTop
    have ht' : Tendsto (fun i : ℕ => (Nat.nth Nat.Prime i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => by linarith) ht
    have hzero : Tendsto (fun i : ℕ => ((Nat.nth Nat.Prime i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ht'
    exact hzero.cesaro


