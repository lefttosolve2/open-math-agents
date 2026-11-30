import OMAStatements.S_mo_198280
import Mathlib

open OMA.S_mo_198280

lemma OMA.card21 : Fintype.card (tableaux [2, 1]) = 2 := by
  rw [show Fintype.card (tableaux [2, 1]) = (fillings (cells [2, 1]).get).card from Fintype.card_coe _]
  unfold fillings
  decide +kernel

lemma OMA.card221 : Fintype.card (tableaux [2, 2, 1]) = 5 := by
  rw [show Fintype.card (tableaux [2, 2, 1]) = (fillings (cells [2, 2, 1]).get).card from Fintype.card_coe _]
  unfold fillings
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_198280.main := by
  refine ⟨?_, ?_⟩
  · intro rows width _ _ _ _ m n
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right m n), ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left m n),
      Nat.mul_comm]
  · intro h
    obtain ⟨k, ⟨e⟩⟩ := h [2, 1] 2 (by simp) (by norm_num) (by simp) (by simp)
    have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin] at this
    have h5 : Fintype.card (tableaux (2 :: [2, 1])) = 5 := OMA.card221
    rw [h5, OMA.card21] at this
    omega
