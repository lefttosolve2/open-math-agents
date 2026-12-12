import OMAStatements.S_mse_314629
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_314629.main := by
  intro n S hS hc
  have hmap : ∀ x ∈ S, (fun x => min x (2 * n + 1 - x)) x ∈ Finset.Icc 1 n := by
    intro x hx
    have h := Finset.mem_Icc.mp (hS hx)
    rw [Finset.mem_Icc]
    dsimp only
    omega
  have hlt : (Finset.Icc 1 n).card < S.card := by
    rw [Nat.card_Icc, hc]
    omega
  obtain ⟨a, ha, b, hb, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmap
  refine ⟨a, ha, b, hb, ?_⟩
  have h1 := Finset.mem_Icc.mp (hS ha)
  have h2 := Finset.mem_Icc.mp (hS hb)
  omega
