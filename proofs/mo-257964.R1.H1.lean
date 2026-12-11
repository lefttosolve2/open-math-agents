import OMAReductions.R_mo_257964_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

-- Step mo-257964.R1.H1: hypothesis H1 of reduction mo-257964.R1
-- Credit: @ordinarybob

open OMA.S_mo_257964

namespace OMA.P_mo_257964_R1_H1

private lemma fin_eq_of_zmod {n : ℕ} [NeZero n] {a b : Fin n}
    (h : (a.val : ZMod n) = (b.val : ZMod n)) : a = b := by
  ext
  rw [← ZMod.val_natCast_of_lt a.isLt, ← ZMod.val_natCast_of_lt b.isLt, h]

private lemma dihedral_eq_of_zmod {n : ℕ} [NeZero n] {g₁ g₂ : Dihedral n}
    (hrot : (g₁.rot.val : ZMod n) = (g₂.rot.val : ZMod n))
    (hrefl : g₁.refl = g₂.refl) : g₁ = g₂ := by
  cases g₁
  cases g₂
  simp only [Dihedral.mk.injEq]
  exact ⟨fin_eq_of_zmod hrot, hrefl⟩

private lemma mulD_rot_cast {n : ℕ} (g₁ g₂ : Dihedral n) :
    ((mulD g₁ g₂).rot.val : ZMod n) =
      if g₁.refl then (g₁.rot.val : ZMod n) - (g₂.rot.val : ZMod n)
      else (g₁.rot.val : ZMod n) + (g₂.rot.val : ZMod n) := by
  cases hr : g₁.refl
  · simp [mulD, hr, ZMod.natCast_mod]
  · simp only [mulD, hr, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add]
    rw [Nat.cast_sub (Nat.le_of_lt g₂.rot.isLt), ZMod.natCast_self, zero_sub, sub_eq_add_neg]

private lemma mulD_refl {n : ℕ} (g₁ g₂ : Dihedral n) :
    (mulD g₁ g₂).refl = if g₁.refl then !g₂.refl else g₂.refl := by
  cases hr : g₁.refl <;> simp [mulD, hr]

private lemma invD_rot_cast {n : ℕ} (g : Dihedral n) :
    ((invD g).rot.val : ZMod n) =
      if g.refl then (g.rot.val : ZMod n) else -(g.rot.val : ZMod n) := by
  cases hr : g.refl
  · simp only [invD, hr, Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod]
    rw [Nat.cast_sub (Nat.le_of_lt g.rot.isLt), ZMod.natCast_self, zero_sub]
  · simp [invD, hr]

private lemma invD_refl {n : ℕ} (g : Dihedral n) :
    (invD g).refl = g.refl := by
  cases hr : g.refl <;> simp [invD, hr]

private lemma powD_genR {n : ℕ} (hn : 0 < n) (k : ℕ) :
    powD hn (genR hn) k = ⟨⟨k % n, Nat.mod_lt _ hn⟩, false⟩ := by
  induction k with
  | zero =>
    simp [powD, oneD]
  | succ k ih =>
    rw [powD, ih]
    simp [mulD, genR, Nat.add_mod]

end OMA.P_mo_257964_R1_H1

theorem OMA.solution : OMA.R_mo_257964_R1.H1 := by
  intro n hn _h4n
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g₁ g₂ g₃
    apply OMA.P_mo_257964_R1_H1.dihedral_eq_of_zmod
    · rw [OMA.P_mo_257964_R1_H1.mulD_rot_cast, OMA.P_mo_257964_R1_H1.mulD_rot_cast,
          OMA.P_mo_257964_R1_H1.mulD_rot_cast, OMA.P_mo_257964_R1_H1.mulD_rot_cast,
          OMA.P_mo_257964_R1_H1.mulD_refl]
      cases g₁.refl <;> cases g₂.refl <;> simp <;> ring
    · simp only [OMA.P_mo_257964_R1_H1.mulD_refl]
      cases g₁.refl <;> cases g₂.refl <;> cases g₃.refl <;> rfl
  · intro g
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply OMA.P_mo_257964_R1_H1.dihedral_eq_of_zmod
      · rw [OMA.P_mo_257964_R1_H1.mulD_rot_cast]
        simp [oneD]
      · simp [OMA.P_mo_257964_R1_H1.mulD_refl, oneD]
    · apply OMA.P_mo_257964_R1_H1.dihedral_eq_of_zmod
      · rw [OMA.P_mo_257964_R1_H1.mulD_rot_cast]
        cases g.refl <;> simp [oneD]
      · rw [OMA.P_mo_257964_R1_H1.mulD_refl]
        cases g.refl <;> simp [oneD]
    · apply OMA.P_mo_257964_R1_H1.dihedral_eq_of_zmod
      · rw [OMA.P_mo_257964_R1_H1.mulD_rot_cast, OMA.P_mo_257964_R1_H1.invD_rot_cast,
            OMA.P_mo_257964_R1_H1.invD_refl]
        cases g.refl <;> simp [oneD]
      · rw [OMA.P_mo_257964_R1_H1.mulD_refl, OMA.P_mo_257964_R1_H1.invD_refl]
        cases g.refl <;> simp [oneD]
    · apply OMA.P_mo_257964_R1_H1.dihedral_eq_of_zmod
      · rw [OMA.P_mo_257964_R1_H1.mulD_rot_cast, OMA.P_mo_257964_R1_H1.invD_rot_cast]
        cases g.refl <;> simp [oneD]
      · rw [OMA.P_mo_257964_R1_H1.mulD_refl, OMA.P_mo_257964_R1_H1.invD_refl]
        cases g.refl <;> simp [oneD]
  · refine ⟨?_, ?_, ?_⟩
    · rw [OMA.P_mo_257964_R1_H1.powD_genR]
      simp [oneD]
    · apply OMA.P_mo_257964_R1_H1.dihedral_eq_of_zmod
      · rw [OMA.P_mo_257964_R1_H1.mulD_rot_cast]
        simp [genS, oneD]
      · simp [OMA.P_mo_257964_R1_H1.mulD_refl, genS, oneD]
    · apply OMA.P_mo_257964_R1_H1.dihedral_eq_of_zmod
      · rw [OMA.P_mo_257964_R1_H1.mulD_rot_cast, OMA.P_mo_257964_R1_H1.mulD_rot_cast,
            OMA.P_mo_257964_R1_H1.mulD_refl]
        simp [genR, genS, ZMod.natCast_mod]
      · simp [OMA.P_mo_257964_R1_H1.mulD_refl, genR, genS]
