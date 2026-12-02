import OMAStatements.S_mo_145699
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_145699.main := by
  intro h
  obtain ⟨L, hL⟩ := h
  have hid : ∀ N : ℕ, OMA.S_mo_145699.partialProduct N = (N : ℝ) + 1 := by
    intro N
    induction N with
    | zero => simp [OMA.S_mo_145699.partialProduct]
    | succ N ih =>
      unfold OMA.S_mo_145699.partialProduct
      rw [Finset.prod_range_succ, ← OMA.S_mo_145699.partialProduct, ih]
      push_cast
      field_simp
      <;> ring
  have ht : Tendsto OMA.S_mo_145699.partialProduct atTop atTop := tendsto_atTop_mono (fun n => (hid n).ge.trans' (by linarith : (n : ℝ) ≤ n + 1)) tendsto_natCast_atTop_atTop
  exact not_tendsto_atTop_of_tendsto_nhds hL ht
