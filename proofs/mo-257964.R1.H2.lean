import OMAReductions.R_mo_257964_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

-- Step mo-257964.R1.H2: hypothesis H2 of reduction mo-257964.R1
-- Credit: @ordinarybob

open OMA.S_mo_257964

namespace OMA.P_mo_257964_R1_H2

private lemma fin_eq_of_zmod {m : ℕ} [NeZero m] {a b : Fin m}
    (h : (a.val : ZMod m) = (b.val : ZMod m)) : a = b := by
  ext
  rw [← ZMod.val_natCast_of_lt a.isLt, ← ZMod.val_natCast_of_lt b.isLt, h]

private lemma dihedral_eq_of_zmod {m : ℕ} [NeZero m] {g₁ g₂ : Dihedral m}
    (hrot : (g₁.rot.val : ZMod m) = (g₂.rot.val : ZMod m))
    (hrefl : g₁.refl = g₂.refl) : g₁ = g₂ := by
  cases g₁
  cases g₂
  simp only [Dihedral.mk.injEq]
  exact ⟨fin_eq_of_zmod hrot, hrefl⟩

private lemma mulD_rot_cast {m : ℕ} (g₁ g₂ : Dihedral m) :
    ((mulD g₁ g₂).rot.val : ZMod m) =
      if g₁.refl then (g₁.rot.val : ZMod m) - (g₂.rot.val : ZMod m)
      else (g₁.rot.val : ZMod m) + (g₂.rot.val : ZMod m) := by
  cases hr : g₁.refl
  · simp [mulD, hr, ZMod.natCast_mod]
  · simp only [mulD, hr, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add]
    rw [Nat.cast_sub (Nat.le_of_lt g₂.rot.isLt), ZMod.natCast_self, zero_sub, sub_eq_add_neg]

private lemma mulD_refl {m : ℕ} (g₁ g₂ : Dihedral m) :
    (mulD g₁ g₂).refl = if g₁.refl then !g₂.refl else g₂.refl := by
  cases hr : g₁.refl <;> simp [mulD, hr]

private lemma mod_two_mul_mod (x n : ℕ) : (x % (2 * n)) % n = x % n :=
  Nat.mod_mod_of_dvd x ⟨2, Nat.mul_comm 2 n⟩

private lemma projD_mulD {n : ℕ} (hn : 0 < n) (g₁ g₂ : Dihedral (2 * n)) :
    projD hn (mulD g₁ g₂) = mulD (projD hn g₁) (projD hn g₂) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  apply dihedral_eq_of_zmod
  · cases hr : g₁.refl
    · simp only [projD, mulD, hr, Bool.false_eq_true, ↓reduceIte, mod_two_mul_mod,
        ZMod.natCast_mod, Nat.cast_add]
    · simp only [projD, mulD, hr, ↓reduceIte, mod_two_mul_mod, ZMod.natCast_mod, Nat.cast_add]
      rw [Nat.cast_sub (Nat.le_of_lt g₂.rot.isLt)]
      rw [Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt g₂.rot.val hn))]
      have h2n : ((2 * n : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [h2n, ZMod.natCast_self, ZMod.natCast_mod]
  · cases hr : g₁.refl <;> simp [projD, mulD, hr]

private lemma inclD_comm {n : ℕ} (hn : 0 < n) (a : ZMod 2) (g : Dihedral (2 * n)) :
    mulD (inclD hn a) g = mulD g (inclD hn a) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  apply dihedral_eq_of_zmod
  · rw [mulD_rot_cast, mulD_rot_cast]
    cases hr : g.refl
    · simp [inclD, add_comm]
    · simp only [inclD, Bool.false_eq_true, ↓reduceIte]
      have hdouble : ((Fin.val a * n : ℕ) : ZMod (2 * n)) + ((Fin.val a * n : ℕ) : ZMod (2 * n)) = 0 := by
        have h : ((Fin.val a * n + Fin.val a * n : ℕ) : ZMod (2 * n)) = 0 := by
          rw [show Fin.val a * n + Fin.val a * n = Fin.val a * (2 * n) by ring,
              Nat.cast_mul, ZMod.natCast_self, mul_zero]
        simpa [Nat.cast_add] using h
      have hneg : -((Fin.val a * n : ℕ) : ZMod (2 * n)) = ((Fin.val a * n : ℕ) : ZMod (2 * n)) :=
        neg_eq_iff_add_eq_zero.mpr hdouble
      rw [sub_eq_add_neg, hneg, add_comm]
  · rw [mulD_refl, mulD_refl]
    cases hr : g.refl <;> simp [inclD]

private lemma projD_inclD {n : ℕ} (hn : 0 < n) (a : ZMod 2) :
    projD hn (inclD hn a) = oneD hn := by
  simp [projD, inclD, oneD]

private lemma projD_secD {n : ℕ} (hn : 0 < n) (g : Dihedral n) :
    projD hn (secD g) = g := by
  cases g with
  | mk r f =>
    cases r with
    | mk v hv =>
      simp [projD, secD, Nat.mod_eq_of_lt hv]

private lemma secD_mul_eq {n : ℕ} (hn : 0 < n) (g₁ g₂ : Dihedral n) :
    mulD (secD g₁) (secD g₂) = mulD (inclD hn (wClass g₁ g₂)) (secD (mulD g₁ g₂)) := by
  have h1 : g₁.rot.val < n := g₁.rot.isLt
  have h2 : g₂.rot.val < n := g₂.rot.isLt
  cases hr : g₁.refl
  · simp only [mulD, secD, inclD, wClass, hr, Bool.false_eq_true, ↓reduceIte, Dihedral.mk.injEq,
      Fin.mk.injEq, and_true]
    by_cases hle : n ≤ g₁.rot.val + g₂.rot.val
    · simp only [hle, ↓reduceIte]
      have hw : Fin.val (1 : ZMod 2) = 1 := rfl
      rw [hw, one_mul]
      have hmod1 : (g₁.rot.val + g₂.rot.val) % (2 * n) = g₁.rot.val + g₂.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      have hmod2 : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val - n := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
      rw [hmod1, hmod2, show n + (g₁.rot.val + g₂.rot.val - n) = g₁.rot.val + g₂.rot.val by omega,
          hmod1]
    · simp only [hle, ↓reduceIte]
      have hw : Fin.val (0 : ZMod 2) = 0 := rfl
      rw [hw, zero_mul, zero_add]
      have hm : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm, Nat.mod_eq_of_lt (by omega)]
  · simp only [mulD, secD, inclD, wClass, hr, Bool.false_eq_true, ↓reduceIte, Dihedral.mk.injEq,
      Fin.mk.injEq, and_true]
    by_cases hlt : g₁.rot.val < g₂.rot.val
    · simp only [hlt, ↓reduceIte]
      have hw : Fin.val (1 : ZMod 2) = 1 := rfl
      rw [hw, one_mul]
      have hmod1 : (g₁.rot.val + (2 * n - g₂.rot.val)) % (2 * n) =
          g₁.rot.val + (2 * n - g₂.rot.val) := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (g₁.rot.val + (n - g₂.rot.val)) % n = g₁.rot.val + (n - g₂.rot.val) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod1, hmod2,
          show n + (g₁.rot.val + (n - g₂.rot.val)) = g₁.rot.val + (2 * n - g₂.rot.val) by omega,
          hmod1]
    · simp only [hlt, ↓reduceIte]
      have hw : Fin.val (0 : ZMod 2) = 0 := rfl
      rw [hw, zero_mul, zero_add]
      have h1' : g₁.rot.val + (2 * n - g₂.rot.val) = (g₁.rot.val - g₂.rot.val) + 2 * n := by omega
      have h2' : g₁.rot.val + (n - g₂.rot.val) = (g₁.rot.val - g₂.rot.val) + n := by omega
      rw [h1', Nat.add_mod_right, h2', Nat.add_mod_right]
      have hm1 : (g₁.rot.val - g₂.rot.val) % n = g₁.rot.val - g₂.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm1, Nat.mod_eq_of_lt (by omega)]

end OMA.P_mo_257964_R1_H2

theorem OMA.solution : OMA.R_mo_257964_R1.H2 := by
  intro n hn _h4n
  exact ⟨OMA.P_mo_257964_R1_H2.projD_mulD hn,
    fun a g => ⟨OMA.P_mo_257964_R1_H2.inclD_comm hn a g, OMA.P_mo_257964_R1_H2.projD_inclD hn a⟩,
    OMA.P_mo_257964_R1_H2.projD_secD hn,
    OMA.P_mo_257964_R1_H2.secD_mul_eq hn⟩
