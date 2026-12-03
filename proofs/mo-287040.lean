import OMAStatements.S_mo_287040
import Mathlib

theorem OMA.rep_one : OMA.S_mo_287040.Representations 1 =
    ((({(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)} : Finset (ℤ×ℤ×ℤ))) : Set (ℤ×ℤ×ℤ)) := by
  ext ⟨x, y, z⟩
  simp only [OMA.S_mo_287040.Representations, Set.mem_ofPred_eq, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    push_cast at h
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst hz
    have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
    have hx2 : -1 ≤ x := by nlinarith [sq_nonneg y]
    have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
    have hy2 : -1 ≤ y := by nlinarith [sq_nonneg x]
    interval_cases x <;> interval_cases y <;> revert h <;> norm_num
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287040.main) := by
  intro hmain
  have h := hmain 1 one_pos
  have hc : OMA.S_mo_287040.claimedCount 1 = 1 := by
    simp [OMA.S_mo_287040.claimedCount]
  rw [hc, OMA.rep_one, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  have h4 : (({(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)} : Finset (ℤ×ℤ×ℤ))).card = 4 := by decide
  rw [h4] at h
  norm_num at h
