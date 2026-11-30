import OMAStatements.S_mo_362406
import Mathlib

def OMA.e0_362406 : Fin 6 ≃ DihedralGroup 3 where
  toFun i := if i.val < 3 then DihedralGroup.r (i.val : ZMod 3)
    else DihedralGroup.sr ((i.val - 3 : ℕ) : ZMod 3)
  invFun g := match g with
    | DihedralGroup.r i => ⟨i.val, lt_trans (ZMod.val_lt i) (by norm_num)⟩
    | DihedralGroup.sr i => ⟨i.val + 3, by have := ZMod.val_lt i; omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv g := by
    cases g with
    | r i => fin_cases i <;> rfl
    | sr i => fin_cases i <;> rfl

theorem OMA.transJ_362406 {G : Type} [Group G] {n m : ℕ} (hnm : n = m) (e0 : Fin m ≃ G)
    (g h : G) :
    OMA.S_mo_362406.J (OMA.S_mo_362406.cayleyPerm ((finCongr hnm).trans e0) g)
      (OMA.S_mo_362406.cayleyPerm ((finCongr hnm).trans e0) h) =
    OMA.S_mo_362406.J (OMA.S_mo_362406.cayleyPerm e0 g) (OMA.S_mo_362406.cayleyPerm e0 h) := by
  subst hnm
  rw [finCongr_refl, Equiv.refl_trans]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362406.main) := by
  intro hm
  have hc : Nat.card (DihedralGroup 3) = 6 := by rw [DihedralGroup.nat_card]
  have := (hm (DihedralGroup 3) ((finCongr hc).trans OMA.e0_362406) 1 (DihedralGroup.sr 0)
    (DihedralGroup.r 1)).1
  rw [OMA.transJ_362406, OMA.transJ_362406] at this
  unfold OMA.S_mo_362406.J at this
  have h1 : (OMA.S_mo_362406.X (OMA.S_mo_362406.cayleyPerm OMA.e0_362406 1) ∩
      OMA.S_mo_362406.X (OMA.S_mo_362406.cayleyPerm OMA.e0_362406 (DihedralGroup.sr 0))).card
      = 6 := by decide +kernel
  have h2 : (OMA.S_mo_362406.X (OMA.S_mo_362406.cayleyPerm OMA.e0_362406 1) ∪
      OMA.S_mo_362406.X (OMA.S_mo_362406.cayleyPerm OMA.e0_362406 (DihedralGroup.sr 0))).card
      = 24 := by decide +kernel
  have h3 : (OMA.S_mo_362406.X (OMA.S_mo_362406.cayleyPerm OMA.e0_362406 (1 * DihedralGroup.r 1)) ∩
      OMA.S_mo_362406.X (OMA.S_mo_362406.cayleyPerm OMA.e0_362406
        (DihedralGroup.sr 0 * DihedralGroup.r 1))).card = 2 := by decide +kernel
  have h4 : (OMA.S_mo_362406.X (OMA.S_mo_362406.cayleyPerm OMA.e0_362406 (1 * DihedralGroup.r 1)) ∪
      OMA.S_mo_362406.X (OMA.S_mo_362406.cayleyPerm OMA.e0_362406
        (DihedralGroup.sr 0 * DihedralGroup.r 1))).card = 28 := by decide +kernel
  rw [h1, h2, h3, h4] at this
  norm_num at this
