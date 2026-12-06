import OMAStatements.S_mo_215363
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_215363.main := by
  intro V _ _ _ _ _ _ _ κ ⟨D, hD, hDk⟩
  have hs : ∀ v : V, ∃ x : ℕ → D, Tendsto (fun n => (x n : V)) atTop (𝓝 v) := by
    intro v
    have hv : v ∈ closure D := by rw [hD.closure_eq]; trivial
    obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp hv
    exact ⟨fun n => ⟨x n, hx n⟩, ht⟩
  choose g hg using hs
  have hinj : Function.Injective g := by
    intro a b hab
    have := hg b
    rw [← hab] at this
    exact tendsto_nhds_unique (hg a) this
  calc Cardinal.mk V ≤ Cardinal.mk (ℕ → D) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.mk D ^ Cardinal.aleph0 := by simp [Cardinal.mk_arrow]
    _ ≤ κ ^ Cardinal.aleph0 := Cardinal.power_le_power_right hDk
