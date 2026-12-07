import OMAStatements.S_mse_22465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_22465.main := by
  intro s hs
  obtain ⟨a, ha, b, hb, hab, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := s) (t := Finset.Icc (0 : ℤ) 50) (f := fun x : ℤ => min (x % 100) (100 - x % 100))
    (by rw [Int.card_Icc, hs]; decide) (by
      intro x _
      simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_coe, Finset.mem_Icc]
      rcases min_cases (x % 100) (100 - x % 100) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
  refine ⟨a, ha, b, hb, hab, ?_⟩
  rcases min_cases (a % 100) (100 - a % 100) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases min_cases (b % 100) (100 - b % 100) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
