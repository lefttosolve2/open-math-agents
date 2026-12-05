import OMAStatements.S_mo_215363
import Mathlib
open Cardinal Set Filter Topology
 theorem OMA.solution : type_of% @OMA.S_mo_215363.main := by
  intro V _ _ _ _ _ _ _ κ h
  classical
  obtain ⟨D, hd, hk⟩ := h
  have hs : ∀ x : V, ∃ s : ℕ → D, Tendsto (fun n => (s n : V)) atTop (𝓝 x) := by
    intro x
    obtain ⟨s, hmem, hlim⟩ := mem_closure_iff_seq_limit.mp (hd x)
    exact ⟨fun n => ⟨s n, hmem n⟩, hlim⟩
  choose s hs using hs
  have hi : Function.Injective s := by
    intro x y hxy
    have hx := hs x
    rw [hxy] at hx
    exact tendsto_nhds_unique hx (hs y)
  have hcard := Cardinal.mk_le_of_injective hi
  have heq : Cardinal.mk (ℕ → D) = Cardinal.mk D ^ Cardinal.aleph0 := by
    simp [Cardinal.mk_arrow]
  rw [heq] at hcard
  exact hcard.trans (Cardinal.power_le_power_right hk)
