import OMAStatements.S_mo_400612
import Mathlib

theorem OMA400612_fin : ∀ n < 26, ∀ m < n + 1, 2 ≤ n → 1 ≤ m → ¬ (2 ^ n - 1) ∣ (3 ^ m - 1) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m h2 h25 hm hd
  by_contra hlt
  exact OMA400612_fin n (by omega) m (by omega) h2 hm hd
