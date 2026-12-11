import OMAReductions.R_mo_257964_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two

namespace OMA.P_mo_257964_R1_H4

open OMA.S_mo_257964 OMA.R_mo_257964_R1

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma zmod2_sq1_eq (z : ℤ) (h : z = -2 ∨ z = 0 ∨ z = 2) :
    ((z / 2 : ℤ) : ZMod 2) = if z = 0 then 0 else 1 := by
  rcases h with rfl | rfl | rfl <;> decide

private lemma d2Int_val_cases (a b c d : ZMod 2) :
    ((a.val : ℤ) - (b.val : ℤ) + (c.val : ℤ) - (d.val : ℤ) = -2 ∨
     (a.val : ℤ) - (b.val : ℤ) + (c.val : ℤ) - (d.val : ℤ) = 0 ∨
     (a.val : ℤ) - (b.val : ℤ) + (c.val : ℤ) - (d.val : ℤ) = 2) ↔
    (a - b + c - d = 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma mod_add_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if n ≤ a + b then a + b - n else a + b := by
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma mod_sub_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + (n - b)) % n = if a < b then a + n - b else a - b := by
  split_ifs with h
  · have : a + (n - b) = a + n - b := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · have hge : n ≤ a + (n - b) := by omega
    rw [Nat.mod_eq_sub_mod hge]
    have : a + (n - b) - n = a - b := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]

private lemma sq1_w_eq_wy_add_d2 {n : ℕ} (g₁ g₂ g₃ : Dihedral n) :
    sq1 (@mulD n) wClass g₁ g₂ g₃ - cup21 wClass yClass g₁ g₂ g₃ =
      d2 (@mulD n) (fun x y => if y.refl then wClass x y else 0) g₁ g₂ g₃ := by
  obtain ⟨⟨a₁, h₁⟩, r₁⟩ := g₁
  obtain ⟨⟨a₂, h₂⟩, r₂⟩ := g₂
  obtain ⟨⟨a₃, h₃⟩, r₃⟩ := g₃
  unfold sq1 d2Int cup21 d2 wClass yClass mulD
  cases r₁ <;> cases r₂ <;> cases r₃ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
      mod_add_eq h₁ h₂, mod_add_eq h₂ h₃, mod_sub_eq h₁ h₂, mod_sub_eq h₂ h₃]
  all_goals
    split_ifs <;> first | omega | decide

private lemma sq1_w_eq_yw_add_d2 {n : ℕ} (g₁ g₂ g₃ : Dihedral n) :
    sq1 (@mulD n) wClass g₁ g₂ g₃ - cup12 yClass wClass g₁ g₂ g₃ =
      d2 (@mulD n) (fun x y => if x.refl then wClass x y else 0) g₁ g₂ g₃ := by
  obtain ⟨⟨a₁, h₁⟩, r₁⟩ := g₁
  obtain ⟨⟨a₂, h₂⟩, r₂⟩ := g₂
  obtain ⟨⟨a₃, h₃⟩, r₃⟩ := g₃
  unfold sq1 d2Int cup12 d2 wClass yClass mulD
  cases r₁ <;> cases r₂ <;> cases r₃ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
      mod_add_eq h₁ h₂, mod_add_eq h₂ h₃, mod_sub_eq h₁ h₂, mod_sub_eq h₂ h₃]
  all_goals
    split_ifs <;> first | omega | decide

private lemma shuffle_d2_sum {G : Type} (mul : G → G → G) (e a b : G)
    (he_l : ∀ g, mul e g = g) (he_r : ∀ g, mul g e = g)
    (haa : mul a a = e) (hab : mul a b = mul b a)
    (η : G → G → ZMod 2) :
    d2 mul η a a b + d2 mul η a b a + d2 mul η b a a +
      d2 mul η e e b + d2 mul η b e e = 0 := by
  unfold d2
  rw [haa, hab, he_l, he_r, he_l]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (η a (mul b a) - η (mul b a) a) * h2

private lemma not_cohom3_zero_of_shuffle {n : ℕ} (hn : 0 < n) (φ : Dihedral n → Dihedral n → Dihedral n → ZMod 2)
    (a b : Dihedral n) (haa : mulD a a = oneD hn) (hab : mulD a b = mulD b a)
    (hsum : φ a a b + φ a b a + φ b a a + φ (oneD hn) (oneD hn) b + φ b (oneD hn) (oneD hn) ≠ 0) :
    ¬ Cohom3 (@mulD n) φ (fun _ _ _ => 0) := by
  rintro ⟨η, hη⟩
  have he_l : ∀ g : Dihedral n, mulD (oneD hn) g = g := by
    rintro ⟨⟨k, hk⟩, r⟩
    unfold mulD oneD
    simp [Nat.mod_eq_of_lt hk]
  have he_r : ∀ g : Dihedral n, mulD g (oneD hn) = g := by
    rintro ⟨⟨k, hk⟩, r⟩
    unfold mulD oneD
    cases r <;> simp [Nat.mod_eq_of_lt hk]
  have hval : ∀ x y z, φ x y z = d2 (@mulD n) η x y z := by
    intro x y z
    have := hη x y z
    simpa using this
  apply hsum
  rw [hval, hval, hval, hval, hval]
  exact shuffle_d2_sum (@mulD n) (oneD hn) a b he_l he_r haa hab η

private lemma cohom3_trans {G : Type} (mul : G → G → G) {φ₁ φ₂ φ₃ : G → G → G → ZMod 2}
    (h12 : Cohom3 mul φ₁ φ₂) (h23 : Cohom3 mul φ₂ φ₃) : Cohom3 mul φ₁ φ₃ := by
  obtain ⟨η₁, h₁⟩ := h12
  obtain ⟨η₂, h₂⟩ := h23
  refine ⟨fun x y => η₁ x y + η₂ x y, fun g₁ g₂ g₃ => ?_⟩
  have h1 := h₁ g₁ g₂ g₃
  have h2 := h₂ g₁ g₂ g₃
  unfold d2 at h1 h2 ⊢
  linear_combination h1 + h2

private lemma cohom3_symm {G : Type} (mul : G → G → G) {φ₁ φ₂ : G → G → G → ZMod 2}
    (h : Cohom3 mul φ₁ φ₂) : Cohom3 mul φ₂ φ₁ := by
  obtain ⟨η, hη⟩ := h
  refine ⟨fun x y => -η x y, fun g₁ g₂ g₃ => ?_⟩
  have h1 := hη g₁ g₂ g₃
  unfold d2 at h1 ⊢
  linear_combination -h1

theorem main : H4 := by
  intro n hn h4n
  have hwy : Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (cup21 wClass yClass) :=
    ⟨fun x y => if y.refl then wClass x y else 0, sq1_w_eq_wy_add_d2⟩
  have hyw : Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (cup12 yClass wClass) :=
    ⟨fun x y => if x.refl then wClass x y else 0, sq1_w_eq_yw_add_d2⟩
  obtain ⟨k, rfl⟩ := h4n
  have hk : 0 < k := by omega
  let a : Dihedral (4 * k) := ⟨⟨2 * k, by omega⟩, false⟩
  have haa : mulD a a = oneD hn := by
    unfold mulD oneD a
    simp only [Bool.false_eq_true, ↓reduceIte, Dihedral.mk.injEq, Fin.mk.injEq]
    have : 2 * k + 2 * k = 4 * k := by omega
    rw [this, Nat.mod_self]
    exact ⟨rfl, trivial⟩
  have hnot0 : ¬ Cohom3 (@mulD (4 * k)) (sq1 (@mulD (4 * k)) wClass) (fun _ _ _ => 0) := by
    intro h
    have hwy0 : Cohom3 (@mulD (4 * k)) (cup21 wClass yClass) (fun _ _ _ => 0) :=
      cohom3_trans _ (cohom3_symm _ hwy) h
    let b : Dihedral (4 * k) := genS hn
    have hab : mulD a b = mulD b a := by
      unfold mulD a b genS
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Dihedral.mk.injEq, Fin.mk.injEq]
      have h1 : 2 * k + 0 = 2 * k := by omega
      have h2 : 0 + (4 * k - 2 * k) = 2 * k := by omega
      rw [h1, h2]
      exact ⟨rfl, trivial⟩
    refine not_cohom3_zero_of_shuffle hn (cup21 wClass yClass) a b haa hab ?_ hwy0
    unfold cup21 wClass yClass a b genS oneD
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    have h1 : 4 * k ≤ 2 * k + 2 * k := by omega
    have h2 : ¬ (4 * k ≤ 0 + 0) := by omega
    simp [h1, h2]
  have hnotxy : ¬ Cohom3 (@mulD (4 * k)) (sq1 (@mulD (4 * k)) wClass)
      (fun g₁ g₂ g₃ => cup21 wClass xClass g₁ g₂ g₃ + cup21 wClass yClass g₁ g₂ g₃) := by
    intro h
    have hwx0 : Cohom3 (@mulD (4 * k)) (cup21 wClass xClass) (fun _ _ _ => 0) := by
      obtain ⟨η₁, h₁⟩ := hwy
      obtain ⟨η₂, h₂⟩ := h
      refine ⟨fun x y => η₁ x y - η₂ x y, fun g₁ g₂ g₃ => ?_⟩
      have e1 := h₁ g₁ g₂ g₃
      have e2 := h₂ g₁ g₂ g₃
      unfold d2 at e1 e2 ⊢
      linear_combination e1 - e2
    let c : Dihedral (4 * k) := ⟨⟨1, by omega⟩, false⟩
    have hac : mulD a c = mulD c a := by
      unfold mulD a c
      simp only [Bool.false_eq_true, ↓reduceIte, Dihedral.mk.injEq, Fin.mk.injEq]
      have : 2 * k + 1 = 1 + 2 * k := by omega
      rw [this]
      exact ⟨rfl, trivial⟩
    refine not_cohom3_zero_of_shuffle hn (cup21 wClass xClass) a c haa hac ?_ hwx0
    unfold cup21 wClass xClass a c oneD
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hxa : ((2 * k : ℕ) : ZMod 2) = 0 := by
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
    have hxc : ((1 : ℕ) : ZMod 2) = 1 := by simp
    have hx0 : ((0 : ℕ) : ZMod 2) = 0 := by simp
    have h1 : 4 * k ≤ 2 * k + 2 * k := by omega
    have h2 : ¬ (4 * k ≤ 0 + 0) := by omega
    simp [hxa, hxc, hx0, h1, h2]
  exact ⟨hwy, hyw, hnot0, hnotxy⟩

end OMA.P_mo_257964_R1_H4

theorem OMA.solution : OMA.R_mo_257964_R1.H4 := OMA.P_mo_257964_R1_H4.main
