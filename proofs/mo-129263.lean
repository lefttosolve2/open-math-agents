import OMAStatements.S_mo_129263
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro i hi j hj hij
  have hU : #OMA.S_mo_129263.U = 100 := by simp [OMA.S_mo_129263.U]
  have h1 : ((OMA.S_mo_129263.U.powersetCard 33).filter (fun A => i ∈ A)).card = Nat.choose 99 32 := by
    have := card_filter_powersetCard_subset {i} OMA.S_mo_129263.U 33 (by simpa using hi) (by simp)
    simpa [hU] using this
  have h2 : ((OMA.S_mo_129263.U.powersetCard 33).filter (fun A => i ∈ A ∧ j ∈ A)).card
      = Nat.choose 98 31 := by
    have := card_filter_powersetCard_subset {i, j} OMA.S_mo_129263.U 33
      (by simp [insert_subset_iff, hi, hj]) (by rw [card_pair hij]; norm_num)
    simpa [hU, card_pair hij, insert_subset_iff] using this
  have hc : (OMA.S_mo_129263.U.powersetCard 33).card = Nat.choose 100 33 := by
    rw [card_powersetCard, hU]
  have e1 : (100 : ℚ) * (Nat.choose 99 32 : ℚ) = (Nat.choose 100 33 : ℚ) * 33 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 99 32
  have e2 : (99 : ℚ) * (Nat.choose 98 31 : ℚ) = (Nat.choose 99 32 : ℚ) * 32 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 98 31
  have hb : (Nat.choose 100 33 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by norm_num : 33 ≤ 100)).ne'
  have hab : (Nat.choose 99 32 : ℚ) / (Nat.choose 100 33 : ℚ) = 33 / 100 := by
    rw [div_eq_div_iff hb (by norm_num)]; linarith
  have hcb : (Nat.choose 98 31 : ℚ) / (Nat.choose 100 33 : ℚ) = 32 / 300 := by
    rw [div_eq_div_iff hb (by norm_num)]; linarith
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_mo_129263.prob]
    rw [h1, hc, mul_div_assoc, hab, if_pos hi]
    norm_num
  · simp only [OMA.S_mo_129263.prob]
    rw [h2, hc, mul_div_assoc, hcb, if_pos ⟨hi, hj⟩]
    norm_num
