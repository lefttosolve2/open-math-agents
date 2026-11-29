import OMAStatements.S_mo_16477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_16477.main := by
  intro n Γ C D _ hT hG
  have koszul (i j k : Fin n) : 2 * Γ i j k =
      D i j k + D j k i - D k i j + C i j k - C i k j - C j k i := by
    linarith only [hT i j k, hT i k j, hT j k i, hG i j k, hG j k i, hG k i j]
  exact ⟨koszul, fun h i j k => by linarith only [koszul i j k, h i j k, h j k i, h k i j]⟩
