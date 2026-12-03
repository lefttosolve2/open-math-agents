import OMAStatements.S_mse_654157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_654157.main := by
  intro n S hS hc
  by_contra h
  push_neg at h
  have hlt : (Finset.Icc 1 n).card < S.card := by simp [hc]
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun x => (x + 1) / 2)
    (fun x hx => by
      have h1 := hS (Finset.mem_coe.mp hx)
      simp only [Finset.mem_Icc, Finset.mem_coe] at h1 ⊢
      omega)
  have hxy2 : (x + 1) / 2 = (y + 1) / 2 := hxy
  have hxy' : x + 1 = y ∨ y + 1 = x := by omega
  rcases hxy' with e | e
  · exact h x (Finset.mem_coe.mp hx) (by rw [e]; exact Finset.mem_coe.mp hy)
  · exact h y (Finset.mem_coe.mp hy) (by rw [e]; exact Finset.mem_coe.mp hx)
