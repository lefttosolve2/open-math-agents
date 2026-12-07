import OMAStatements.S_mo_50257
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.MetricSpace.Basic

noncomputable section

namespace MO50257Proof

open OMA.S_mo_50257

/-! ### Section 1: The non-split epimorphism `ℤ/4 → ℤ/2`, the Pauli group `G₁₆`, and `Γ̄ = G₁₆ ⋊ ℤ/4` -/

abbrev Gbar : Type := Multiplicative (ZMod 4)
abbrev G2 : Type := Multiplicative (ZMod 2)

def mod2Map : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (⟨2, rfl⟩ : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

def fHom : Gbar →* G2 where
  toFun g := Multiplicative.ofAdd (mod2Map (Multiplicative.toAdd g))
  map_one' := by change Multiplicative.ofAdd (mod2Map 0) = 1; rw [map_zero]; rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (mod2Map (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
    rw [map_add]; rfl

lemma zmod4_ne {a b : ZMod 4} (h : a.val ≠ b.val) : a ≠ b :=
  fun e => h (congrArg ZMod.val e)

lemma zmod2_ne {a b : ZMod 2} (h : a.val ≠ b.val) : a ≠ b :=
  fun e => h (congrArg ZMod.val e)

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

lemma fHom_nonSplitEpi : IsNonSplitEpimorphism fHom := by
  refine ⟨?_, ?_⟩
  · intro y
    refine ⟨Multiplicative.ofAdd (if Multiplicative.toAdd y = 0 then 0 else 1), ?_⟩
    apply Multiplicative.toAdd.injective
    rcases zmod2_cases (Multiplicative.toAdd y) with hy | hy
    · change mod2Map (if Multiplicative.toAdd y = 0 then 0 else 1) = Multiplicative.toAdd y
      rw [hy]; rfl
    · change mod2Map (if Multiplicative.toAdd y = 0 then 0 else 1) = Multiplicative.toAdd y
      rw [hy]; rfl
  · rintro ⟨s, hs⟩
    let g1 : G2 := Multiplicative.ofAdd 1
    have h1 : fHom (s g1) = g1 := congrArg (fun φ : G2 →* G2 => φ g1) hs
    have hsq : s g1 * s g1 = 1 := by
      rw [← map_mul]
      have hg : g1 * g1 = 1 := by
        apply Multiplicative.toAdd.injective
        change (1 : ZMod 2) + 1 = 0
        rfl
      rw [hg, map_one]
    have ha1 : mod2Map (Multiplicative.toAdd (s g1)) = 1 := congrArg Multiplicative.toAdd h1
    have ha2 : Multiplicative.toAdd (s g1) + Multiplicative.toAdd (s g1) = 0 :=
      congrArg Multiplicative.toAdd hsq
    rcases zmod4_cases (Multiplicative.toAdd (s g1)) with ha | ha | ha | ha <;> rw [ha] at ha1 ha2
    · exact zmod2_ne (by change (0 : ℕ) ≠ 1; omega) ha1
    · exact zmod4_ne (by change (2 : ℕ) ≠ 0; omega) ha2
    · exact zmod2_ne (by change (0 : ℕ) ≠ 1; omega) ha1
    · exact zmod4_ne (by change (2 : ℕ) ≠ 0; omega) ha2

/-- The 16-element Pauli group `⟨i, X, Z | i⁴ = X² = Z² = 1, i central, Z X = i² X Z⟩`. -/
structure Pauli16 where
  c : ZMod 4
  a : ZMod 2
  b : ZMod 2

namespace Pauli16

lemma ext {u v : Pauli16} (hc : u.c = v.c) (ha : u.a = v.a) (hb : u.b = v.b) : u = v := by
  cases u; cases v; cases hc; cases ha; cases hb; rfl

def lift2 (x : ZMod 2) : ZMod 4 := if x = 0 then 0 else 1

def shift2 (x : ZMod 2) : ZMod 4 := if x = 0 then 0 else 2

def twoMul (x y : ZMod 2) : ZMod 4 := if x = 0 ∨ y = 0 then 0 else 2

lemma twoMul_add_left (x₁ x₂ y : ZMod 2) :
    twoMul (x₁ + x₂) y = twoMul x₁ y + twoMul x₂ y := by
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y <;> rfl

lemma twoMul_add_right (x y₁ y₂ : ZMod 2) :
    twoMul x (y₁ + y₂) = twoMul x y₁ + twoMul x y₂ := by
  fin_cases x <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl

lemma twoMul_self_add (x y : ZMod 2) : twoMul x y + twoMul x y = 0 := by
  fin_cases x <;> fin_cases y <;> rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

instance : Group Pauli16 where
  mul u v := ⟨u.c + v.c + twoMul u.b v.a, u.a + v.a, u.b + v.b⟩
  one := ⟨0, 0, 0⟩
  inv u := ⟨-u.c + twoMul u.b u.a, u.a, u.b⟩
  mul_assoc u v w := ext
    (by
      change (u.c + v.c + twoMul u.b v.a) + w.c + twoMul (u.b + v.b) w.a =
        u.c + (v.c + w.c + twoMul v.b w.a) + twoMul u.b (v.a + w.a)
      rw [twoMul_add_left, twoMul_add_right]; ring)
    (add_assoc _ _ _) (add_assoc _ _ _)
  one_mul u := ext
    (by change (0 : ZMod 4) + u.c + twoMul 0 u.a = u.c; simp [twoMul])
    (zero_add _) (zero_add _)
  mul_one u := ext
    (by change u.c + 0 + twoMul u.b 0 = u.c; simp [twoMul])
    (add_zero _) (add_zero _)
  inv_mul_cancel u := ext
    (by
      calc -u.c + twoMul u.b u.a + u.c + twoMul u.b u.a
          = twoMul u.b u.a + twoMul u.b u.a := by ring
        _ = 0 := twoMul_self_add u.b u.a)
    (zmod2_add_self u.a) (zmod2_add_self u.b)

lemma mul_def (u v : Pauli16) :
    u * v = ⟨u.c + v.c + twoMul u.b v.a, u.a + v.a, u.b + v.b⟩ := rfl

lemma inv_def (u : Pauli16) :
    u⁻¹ = ⟨-u.c + twoMul u.b u.a, u.a, u.b⟩ := rfl

/-- The involution `Z = (0, 0, 1) ∈ G₁₆`. -/
def zElem : Pauli16 := ⟨0, 0, 1⟩

lemma zElem_sq : zElem * zElem = 1 := rfl

lemma zElem_inv : zElem⁻¹ = zElem := rfl

/-- The order-4 automorphism `α(i) = i⁻¹, α(X) = i X Z, α(Z) = i² Z` of `G₁₆`. -/
def alphaFun (u : Pauli16) : Pauli16 :=
  ⟨-u.c + lift2 u.a + shift2 u.b, u.a, u.a + u.b⟩

lemma alphaFun_mul (u v : Pauli16) : alphaFun (u * v) = alphaFun u * alphaFun v := by
  rcases u with ⟨c₁, a₁, b₁⟩
  rcases v with ⟨c₂, a₂, b₂⟩
  have h10 : (1 : ZMod 2) ≠ 0 := zmod2_ne (by change (1 : ℕ) ≠ 0; omega)
  refine ext ?_ rfl (by dsimp [alphaFun, mul_def]; ring)
  rcases zmod2_cases a₁ with rfl | rfl <;> rcases zmod2_cases b₁ with rfl | rfl <;>
    rcases zmod2_cases a₂ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl <;>
    simp only [alphaFun, mul_def, lift2, shift2, twoMul, h10, if_true, if_false, or_self,
      or_true, true_or, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero, zero_add] <;>
    apply sub_eq_zero.mp <;> ring_nf <;> rfl

lemma alphaFun_sq (u : Pauli16) : alphaFun (alphaFun u) = zElem * u * zElem⁻¹ := by
  rcases u with ⟨c, a, b⟩
  have h10 : (1 : ZMod 2) ≠ 0 := zmod2_ne (by change (1 : ℕ) ≠ 0; omega)
  have h22 : (2 : ZMod 4) + 2 = 0 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · refine ext ?_ rfl (show (0 : ZMod 2) + (0 + 0) = 0 + 0 + 1 + 1 by simp [h11])
    dsimp [alphaFun, zElem, mul_def, inv_def, lift2, shift2, twoMul]; ring
  · refine ext ?_ rfl (show (0 : ZMod 2) + (0 + 1) = 0 + 1 + 1 + 1 by simp [h11])
    simp only [alphaFun, zElem, mul_def, inv_def, lift2, shift2, twoMul, h10, if_true, if_false,
      or_self, or_true, h11, add_zero, zero_add, neg_zero]
    ring
  · refine ext ?_ rfl (show (1 : ZMod 2) + (1 + 0) = 0 + 0 + 1 + 1 by simp [h11])
    simp only [alphaFun, zElem, mul_def, inv_def, lift2, shift2, twoMul, h10, if_true, if_false,
      or_self, or_true, h11, add_zero, zero_add, neg_zero]
    ring
  · refine ext ?_ rfl (show (1 : ZMod 2) + (1 + 1) = 0 + 1 + 1 + 1 by simp [h11])
    simp only [alphaFun, zElem, mul_def, inv_def, lift2, shift2, twoMul, h10, if_true, if_false,
      or_self, or_true, h11, add_zero, zero_add, neg_zero]
    calc -(-c + 1 + 2) + 1 = c + 2 - ((2 : ZMod 4) + 2) := by ring
      _ = c + 2 := by rw [h22, sub_zero]

lemma alphaFun_four (u : Pauli16) : alphaFun (alphaFun (alphaFun (alphaFun u))) = u := by
  rw [alphaFun_sq, alphaFun_sq, zElem_inv, ← mul_assoc, ← mul_assoc, zElem_sq, one_mul,
    mul_assoc, zElem_sq, mul_one]

/-- No involution `z ∈ G₁₆` inducing `α²` by conjugation is fixed by `α`. -/
lemma no_invariant_sqrt (z : Pauli16) (hsq : z * z = 1)
    (hconj : ∀ u : Pauli16, z * u * z⁻¹ = alphaFun (alphaFun u))
    (hfix : alphaFun z = z) : False := by
  rcases z with ⟨c, a, b⟩
  have hx : (⟨c, a, b⟩ * ⟨0, 1, 0⟩ * (⟨c, a, b⟩ : Pauli16)⁻¹).c =
      (alphaFun (alphaFun ⟨0, 1, 0⟩)).c := congrArg Pauli16.c (hconj ⟨0, 1, 0⟩)
  have hz : (⟨c, a, b⟩ * ⟨0, 0, 1⟩ * (⟨c, a, b⟩ : Pauli16)⁻¹).c =
      (alphaFun (alphaFun ⟨0, 0, 1⟩)).c := congrArg Pauli16.c (hconj ⟨0, 0, 1⟩)
  have h2 : ((⟨c, a, b⟩ : Pauli16) * ⟨c, a, b⟩).c = 0 := congrArg Pauli16.c hsq
  have hf : (alphaFun ⟨c, a, b⟩).c = c := congrArg Pauli16.c hfix
  have h10 : (1 : ZMod 2) ≠ 0 := zmod2_ne (by change (1 : ℕ) ≠ 0; omega)
  have hb : b = 1 := by
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · exfalso
      have hx' : (0 : ZMod 4) = 2 := by
        have h1 : (⟨c, 0, 0⟩ * ⟨0, 1, 0⟩ * (⟨c, 0, 0⟩ : Pauli16)⁻¹).c = 0 := by
          dsimp [mul_def, inv_def, twoMul]; ring
        exact h1.symm.trans hx
      exact zmod4_ne (by change (0 : ℕ) ≠ 2; omega) hx'
    · rfl
    · exfalso
      have hx' : (0 : ZMod 4) = 2 := by
        have h1 : (⟨c, 1, 0⟩ * ⟨0, 1, 0⟩ * (⟨c, 1, 0⟩ : Pauli16)⁻¹).c = 0 := by
          dsimp [mul_def, inv_def, twoMul]; ring
        exact h1.symm.trans hx
      exact zmod4_ne (by change (0 : ℕ) ≠ 2; omega) hx'
    · rfl
  subst hb
  have ha : a = 0 := by
    rcases zmod2_cases a with rfl | rfl
    · rfl
    · exfalso
      have hz' : (2 : ZMod 4) = 0 := by
        have h1 : (⟨c, 1, 1⟩ * ⟨0, 0, 1⟩ * (⟨c, 1, 1⟩ : Pauli16)⁻¹).c = 2 := by
          simp only [mul_def, inv_def, twoMul, h10, if_true, if_false, or_self, or_true, true_or,
            show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
          ring
        exact h1.symm.trans hz
      exact zmod4_ne (by change (2 : ℕ) ≠ 0; omega) hz'
  subst ha
  dsimp only [mul_def, twoMul] at h2
  rw [if_pos (Or.inr rfl), add_zero] at h2
  simp only [alphaFun, lift2, shift2, h10, if_true, if_false, add_zero] at hf
  rcases zmod4_cases c with rfl | rfl | rfl | rfl
  · exact zmod4_ne (by change (2 : ℕ) ≠ 0; omega) hf
  · exact zmod4_ne (by change (2 : ℕ) ≠ 0; omega) h2
  · exact zmod4_ne (by change (0 : ℕ) ≠ 2; omega) hf
  · exact zmod4_ne (by change (2 : ℕ) ≠ 0; omega) h2

lemma alphaIter_add (m n : ℕ) (u : Pauli16) :
    alphaFun^[m + n] u = alphaFun^[m] (alphaFun^[n] u) :=
  Function.iterate_add_apply alphaFun m n u

lemma alphaIter_mod4 (m : ℕ) (u : Pauli16) :
    alphaFun^[m] u = alphaFun^[m % 4] u := by
  have h4 : ∀ q : ℕ, alphaFun^[4 * q] u = u := by
    intro q; induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]; exact alphaFun_four u
  conv_lhs => rw [← Nat.div_add_mod m 4, add_comm, Function.iterate_add_apply, h4]

def alphaPow (k : ZMod 4) (u : Pauli16) : Pauli16 := alphaFun^[k.val] u

lemma alphaPow_zero (u : Pauli16) : alphaPow 0 u = u := rfl

lemma alphaPow_one (u : Pauli16) : alphaPow 1 u = alphaFun u := rfl

lemma alphaPow_two (u : Pauli16) : alphaPow 2 u = zElem * u * zElem := alphaFun_sq u

lemma alphaPow_add (k₁ k₂ : ZMod 4) (u : Pauli16) :
    alphaPow (k₁ + k₂) u = alphaPow k₁ (alphaPow k₂ u) := by
  dsimp [alphaPow]
  rw [ZMod.val_add, ← alphaIter_mod4, Function.iterate_add_apply]

lemma alphaPow_mul (k : ZMod 4) (u v : Pauli16) :
    alphaPow k (u * v) = alphaPow k u * alphaPow k v := by
  dsimp [alphaPow]
  induction k.val with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, alphaFun_mul]

lemma alphaPow_one_elem (k : ZMod 4) : alphaPow k 1 = 1 := by
  have h := alphaPow_mul k 1 1
  rwa [mul_one, left_eq_mul] at h

lemma alphaPow_inv (k : ZMod 4) (u : Pauli16) :
    alphaPow k u⁻¹ = (alphaPow k u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← alphaPow_mul, inv_mul_cancel, alphaPow_one_elem])

end Pauli16

/-- The 64-element semidirect product `Γ̄ = G₁₆ ⋊_α (ℤ/4)`. -/
structure GammaBar where
  h : Pauli16
  k : ZMod 4

namespace GammaBar

open Pauli16

lemma ext {x y : GammaBar} (hh : x.h = y.h) (hk : x.k = y.k) : x = y := by
  cases x; cases y; cases hh; cases hk; rfl

def equivTuple : GammaBar ≃ (ZMod 4 × ZMod 2 × ZMod 2) × ZMod 4 where
  toFun x := ((x.h.c, x.h.a, x.h.b), x.k)
  invFun t := ⟨⟨t.1.1, t.1.2.1, t.1.2.2⟩, t.2⟩
  left_inv x := by cases x with | mk h k => cases h; rfl
  right_inv t := by rcases t with ⟨⟨_, _, _⟩, _⟩; rfl

instance : DecidableEq GammaBar :=
  fun x y => decidable_of_iff (equivTuple x = equivTuple y) equivTuple.injective.eq_iff

instance : Fintype GammaBar := Fintype.ofEquiv _ equivTuple.symm

instance : Group GammaBar where
  mul x y := ⟨x.h * alphaPow x.k y.h, x.k + y.k⟩
  one := ⟨1, 0⟩
  inv x := ⟨alphaPow (-x.k) x.h⁻¹, -x.k⟩
  mul_assoc x y z := ext
    (by
      change (x.h * alphaPow x.k y.h) * alphaPow (x.k + y.k) z.h =
        x.h * alphaPow x.k (y.h * alphaPow y.k z.h)
      rw [alphaPow_mul, alphaPow_add, mul_assoc])
    (add_assoc _ _ _)
  one_mul x := ext
    (by change (1 : Pauli16) * alphaPow 0 x.h = x.h; rw [alphaPow_zero, one_mul])
    (zero_add _)
  mul_one x := ext
    (by change x.h * alphaPow x.k 1 = x.h; rw [alphaPow_one_elem, mul_one])
    (add_zero _)
  inv_mul_cancel x := ext
    (by
      change alphaPow (-x.k) x.h⁻¹ * alphaPow (-x.k) x.h = 1
      rw [← alphaPow_mul, inv_mul_cancel, alphaPow_one_elem])
    (neg_add_cancel _)

lemma mul_def (x y : GammaBar) : x * y = ⟨x.h * alphaPow x.k y.h, x.k + y.k⟩ := rfl
lemma one_def : (1 : GammaBar) = ⟨1, 0⟩ := rfl
lemma inv_def (x : GammaBar) : x⁻¹ = ⟨alphaPow (-x.k) x.h⁻¹, -x.k⟩ := rfl

/-- Normal subgroup `H = G₁₆ × {0} ◁ Γ̄` of index 4. -/
def HSub : Subgroup GammaBar where
  carrier := {x | x.k = 0}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by change x.k + y.k = 0; rw [hx, hy, add_zero]
  inv_mem' {x} hx := by change -x.k = 0; rw [hx, neg_zero]

/-- Normal subgroup `Π = G₁₆ ⋊_{α²} (2ℤ/4) ◁ Γ̄` of index 2 containing `HSub`. -/
def PiSub : Subgroup GammaBar where
  carrier := {x | mod2Map x.k = 0}
  one_mem' := map_zero mod2Map
  mul_mem' {x y} hx hy := by change mod2Map (x.k + y.k) = 0; rw [map_add, hx, hy, add_zero]
  inv_mem' {x} hx := by change mod2Map (-x.k) = 0; rw [map_neg, hx, neg_zero]

lemma HSub_le_PiSub : HSub ≤ PiSub := fun x hx => by
  change mod2Map x.k = 0; rw [hx, map_zero]

lemma piSub_cases {p : GammaBar} (hp : p ∈ PiSub) : p.k = 0 ∨ p.k = 2 := by
  change mod2Map p.k = 0 at hp
  rcases zmod4_cases p.k with hk | hk | hk | hk
  · exact Or.inl hk
  · exfalso; rw [hk] at hp; exact zmod2_ne (by change (1 : ℕ) ≠ 0; omega) hp
  · exact Or.inr hk
  · exfalso; rw [hk] at hp; exact zmod2_ne (by change (1 : ℕ) ≠ 0; omega) hp

/-- Retraction `ρ : Π → G₁₆` extending `id_{G₁₆}` with `ρ(1, 2) = Z`. -/
def rho (p : GammaBar) : Pauli16 :=
  if p.k = 0 then p.h else p.h * zElem

/-- Left-`Π`-equivariant map `ψ : Γ̄ → Γ̄` extending `id_H` with values in `H`. -/
def psi (g : GammaBar) : GammaBar :=
  ⟨if g.k = 0 ∨ g.k = 1 then g.h else g.h * zElem, 0⟩

lemma psi_eq_mul_rho {p : GammaBar} (hp : p ∈ PiSub) (g : GammaBar) :
    psi (p * g) = ⟨rho p, 0⟩ * psi g := by
  rcases p with ⟨h₁, k₁⟩
  rcases g with ⟨h₂, k₂⟩
  rcases piSub_cases hp with hk₁ | hk₁ <;> dsimp at hk₁ <;> subst hk₁
  · refine ext ?_ rfl
    simp only [psi, rho, mul_def, if_true, alphaPow_zero, zero_add]
    split_ifs <;> simp only [mul_assoc]
  · have h2ne : (2 : ZMod 4) ≠ 0 := zmod4_ne (by change (2 : ℕ) ≠ 0; omega)
    refine ext ?_ rfl
    simp only [psi, rho, mul_def, h2ne, if_false, alphaPow_two, alphaPow_zero]
    rcases zmod4_cases k₂ with rfl | rfl | rfl | rfl
    · have hc1 : ¬ ((2 : ZMod 4) + 0 = 0 ∨ (2 : ZMod 4) + 0 = 1) := by
        rintro (h | h)
        · exact zmod4_ne (by change (2 : ℕ) ≠ 0; omega) h
        · exact zmod4_ne (by change (2 : ℕ) ≠ 1; omega) h
      rw [if_neg hc1, if_pos (Or.inl rfl)]
      simp only [mul_assoc, zElem_sq, mul_one]
    · have hc1 : ¬ ((2 : ZMod 4) + 1 = 0 ∨ (2 : ZMod 4) + 1 = 1) := by
        rintro (h | h)
        · exact zmod4_ne (by change (3 : ℕ) ≠ 0; omega) h
        · exact zmod4_ne (by change (3 : ℕ) ≠ 1; omega) h
      rw [if_neg hc1, if_pos (Or.inr rfl)]
      simp only [mul_assoc, zElem_sq, mul_one]
    · have hc1 : (2 : ZMod 4) + 2 = 0 ∨ (2 : ZMod 4) + 2 = 1 := Or.inl rfl
      have hc2 : ¬ ((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1) := by
        rintro (h | h)
        · exact zmod4_ne (by change (2 : ℕ) ≠ 0; omega) h
        · exact zmod4_ne (by change (2 : ℕ) ≠ 1; omega) h
      rw [if_pos hc1, if_neg hc2]
      simp only [mul_assoc]
    · have hc1 : (2 : ZMod 4) + 3 = 0 ∨ (2 : ZMod 4) + 3 = 1 := Or.inr rfl
      have hc2 : ¬ ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1) := by
        rintro (h | h)
        · exact zmod4_ne (by change (3 : ℕ) ≠ 0; omega) h
        · exact zmod4_ne (by change (3 : ℕ) ≠ 1; omega) h
      rw [if_pos hc1, if_neg hc2]
      simp only [mul_assoc]

lemma psi_mul_hSub {p : GammaBar} (hp : p ∈ HSub) (g : GammaBar) :
    psi (p * g) = p * psi g := by
  rw [psi_eq_mul_rho (HSub_le_PiSub hp) g]
  have hp0 : p.k = 0 := hp
  have heq : (⟨rho p, 0⟩ : GammaBar) = p := ext (by simp [rho, hp0]) hp0.symm
  rw [heq]

lemma tGen_pow (n : ℕ) : (⟨1, 1⟩ : GammaBar) ^ n = ⟨1, (n : ZMod 4)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, mul_def, alphaPow_one_elem, mul_one, Nat.cast_succ]

lemma tGen_four : (⟨1, 1⟩ : GammaBar) ^ 4 = 1 := by
  rw [tGen_pow]; rfl

lemma tGen_conj (u : Pauli16) :
    (⟨1, 1⟩ : GammaBar) * ⟨u, 0⟩ = ⟨alphaFun u, 0⟩ * ⟨1, 1⟩ := by
  refine ext ?_ rfl
  dsimp [mul_def]
  rw [alphaPow_one, alphaPow_zero, one_mul, mul_one]

end GammaBar

/-! ### Section 2: Milnor's contractible free `Γ̄`-join `EG` -/

abbrev Idx := ℕ × GammaBar

/-- Milnor's infinite join `E Γ̄` with the `ℓ¹` metric: finitely supported probability weights on
`ℕ × Γ̄` with at most one active group element in each level `n : ℕ`. -/
structure EG where
  w : Idx →₀ ℝ
  nonneg : ∀ p : Idx, 0 ≤ w p
  sum_one : (∑ p ∈ w.support, w p) = 1
  one_per_level : ∀ (n : ℕ) (g₁ g₂ : GammaBar), w (n, g₁) ≠ 0 → w (n, g₂) ≠ 0 → g₁ = g₂

namespace EG

lemma ext {u v : EG} (h : u.w = v.w) : u = v := by
  cases u; cases v; cases h; rfl

def l1Norm (f : Idx →₀ ℝ) : ℝ := ∑ p ∈ f.support, |f p|

lemma l1Norm_eq_sum (f : Idx →₀ ℝ) {S : Finset Idx} (hS : f.support ⊆ S) :
    l1Norm f = ∑ p ∈ S, |f p| :=
  Finset.sum_subset hS fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, abs_zero]

lemma l1Norm_nonneg (f : Idx →₀ ℝ) : 0 ≤ l1Norm f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1Norm_zero : l1Norm 0 = 0 := by simp [l1Norm]

lemma l1Norm_neg (f : Idx →₀ ℝ) : l1Norm (-f) = l1Norm f := by
  have hS : (-f).support ⊆ f.support := by rw [Finsupp.support_neg]
  rw [l1Norm_eq_sum (-f) hS, l1Norm]
  exact Finset.sum_congr rfl fun p _ => by simp

lemma l1Norm_add_le (f g : Idx →₀ ℝ) : l1Norm (f + g) ≤ l1Norm f + l1Norm g := by
  let S := f.support ∪ g.support
  have hfg : (f + g).support ⊆ S := Finsupp.support_add
  rw [l1Norm_eq_sum (f + g) hfg, l1Norm_eq_sum f Finset.subset_union_left,
    l1Norm_eq_sum g Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by simpa using abs_add_le (f p) (g p)

lemma l1Norm_smul (c : ℝ) (f : Idx →₀ ℝ) : l1Norm (c • f) = |c| * l1Norm f := by
  rw [l1Norm_eq_sum (c • f) Finsupp.support_smul, l1Norm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by simp [abs_mul]

lemma eq_zero_of_l1Norm_eq_zero {f : Idx →₀ ℝ} (h : l1Norm f = 0) : f = 0 := by
  ext p
  by_cases hp : p ∈ f.support
  · have hle : |f p| ≤ l1Norm f :=
      Finset.single_le_sum (fun q _ => abs_nonneg (f q)) hp
    exact abs_eq_zero.mp (le_antisymm (h ▸ hle) (abs_nonneg _))
  · exact Finsupp.notMem_support_iff.mp hp

lemma term_le_l1Norm (f : Idx →₀ ℝ) (p : Idx) : |f p| ≤ l1Norm f := by
  by_cases hp : p ∈ f.support
  · exact Finset.single_le_sum (fun q _ => abs_nonneg (f q)) hp
  · rw [Finsupp.notMem_support_iff.mp hp, abs_zero]; exact l1Norm_nonneg f

lemma l1Norm_finset_sum_le {ι : Type} (S : Finset ι) (φ : ι → Idx →₀ ℝ) :
    l1Norm (∑ i ∈ S, φ i) ≤ ∑ i ∈ S, l1Norm (φ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (add_le_add_right ih _)

lemma l1Norm_single (p : Idx) (r : ℝ) : l1Norm (Finsupp.single p r) = |r| := by
  rw [l1Norm_eq_sum _ Finsupp.support_single_subset]; simp

instance : MetricSpace EG where
  dist u v := l1Norm (u.w - v.w)
  dist_self u := by rw [sub_self, l1Norm_zero]
  dist_comm u v := by rw [← l1Norm_neg, neg_sub]
  dist_triangle u v z := by
    rw [show u.w - z.w = (u.w - v.w) + (v.w - z.w) by abel]
    exact l1Norm_add_le _ _
  eq_of_dist_eq_zero h := ext (sub_eq_zero.mp (eq_zero_of_l1Norm_eq_zero h))

lemma dist_def (u v : EG) : dist u v = l1Norm (u.w - v.w) := rfl

lemma sum_eq_of_subset (f : Idx →₀ ℝ) {S : Finset Idx} (hS : f.support ⊆ S) :
    (∑ p ∈ f.support, f p) = ∑ p ∈ S, f p :=
  Finset.sum_subset hS fun _ _ hp => Finsupp.notMem_support_iff.mp hp

def basePt : EG where
  w := Finsupp.single (0, 1) 1
  nonneg p := by
    by_cases h : p = (0, 1)
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne h]
  sum_one := by rw [sum_eq_of_subset _ Finsupp.support_single_subset]; simp
  one_per_level n g₁ g₂ h₁ h₂ := by
    have e₁ : (n, g₁) = (0, 1) := by
      by_contra hc; exact h₁ (Finsupp.single_eq_of_ne hc)
    have e₂ : (n, g₂) = (0, 1) := by
      by_contra hc; exact h₂ (Finsupp.single_eq_of_ne hc)
    exact (Prod.mk.inj e₁).2.trans (Prod.mk.inj e₂).2.symm

def permIdx (g : GammaBar) : Idx ≃ Idx :=
  Equiv.prodCongr (Equiv.refl ℕ) (Equiv.mulLeft g)

def smulFinsupp (g : GammaBar) (f : Idx →₀ ℝ) : Idx →₀ ℝ :=
  f.equivMapDomain (permIdx g)

lemma smulFinsupp_apply (g : GammaBar) (f : Idx →₀ ℝ) (n : ℕ) (x : GammaBar) :
    smulFinsupp g f (n, x) = f (n, g⁻¹ * x) := by
  change f ((permIdx g).symm (n, x)) = f (n, g⁻¹ * x); rfl

lemma smulFinsupp_sub (g : GammaBar) (f₁ f₂ : Idx →₀ ℝ) :
    smulFinsupp g (f₁ - f₂) = smulFinsupp g f₁ - smulFinsupp g f₂ := by
  ext ⟨n, x⟩; simp [smulFinsupp_apply]

lemma smulFinsupp_single (g : GammaBar) (n : ℕ) (x : GammaBar) (r : ℝ) :
    smulFinsupp g (Finsupp.single (n, x) r) = Finsupp.single (n, g * x) r := by
  ext ⟨m, y⟩
  rw [smulFinsupp_apply]
  by_cases h : (m, y) = (n, g * x)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · have h' : (m, g⁻¹ * y) ≠ (n, x) := by
      intro e; rcases Prod.mk.inj e with ⟨rfl, hy⟩
      exact h (Prod.ext rfl (by rw [← hy, mul_inv_cancel_left]))
    rw [Finsupp.single_eq_of_ne h', Finsupp.single_eq_of_ne h]

lemma smulFinsupp_sum_eq (g : GammaBar) (f : Idx →₀ ℝ) (φ : ℝ → ℝ) :
    (∑ p ∈ (smulFinsupp g f).support, φ (smulFinsupp g f p)) =
      ∑ p ∈ f.support, φ (f p) := by
  refine Finset.sum_bij' (fun p _ => (permIdx g).symm p) (fun q _ => permIdx g q)
    (fun ⟨n, x⟩ hp => ?_) (fun ⟨n, x⟩ hq => ?_)
    (fun p _ => (permIdx g).apply_symm_apply p)
    (fun q _ => (permIdx g).symm_apply_apply q)
    (fun ⟨n, x⟩ _ => rfl)
  · rw [Finsupp.mem_support_iff] at hp ⊢; rwa [smulFinsupp_apply] at hp
  · rw [Finsupp.mem_support_iff] at hq ⊢
    change f (n, g⁻¹ * (g * x)) ≠ 0; rwa [inv_mul_cancel_left]

instance : MulAction GammaBar EG where
  smul g u :=
    { w := smulFinsupp g u.w
      nonneg := fun ⟨n, x⟩ => by rw [smulFinsupp_apply]; exact u.nonneg _
      sum_one := (smulFinsupp_sum_eq g u.w id).trans u.sum_one
      one_per_level := fun n g₁ g₂ h₁ h₂ => by
        rw [smulFinsupp_apply] at h₁ h₂
        exact mul_left_cancel (u.one_per_level n _ _ h₁ h₂) }
  one_smul u := ext <| by
    ext ⟨n, x⟩; change smulFinsupp 1 u.w (n, x) = u.w (n, x)
    rw [smulFinsupp_apply, inv_one, one_mul]
  mul_smul g₁ g₂ u := ext <| by
    ext ⟨n, x⟩; change smulFinsupp (g₁ * g₂) u.w (n, x) = smulFinsupp g₁ (smulFinsupp g₂ u.w) (n, x)
    rw [smulFinsupp_apply, smulFinsupp_apply, smulFinsupp_apply, mul_inv_rev, mul_assoc]

lemma smul_w (g : GammaBar) (u : EG) : (g • u).w = smulFinsupp g u.w := rfl

lemma dist_smul (g : GammaBar) (u v : EG) : dist (g • u) (g • v) = dist u v := by
  rw [dist_def, dist_def, smul_w, smul_w, ← smulFinsupp_sub]
  exact smulFinsupp_sum_eq g (u.w - v.w) abs

instance : ContinuousConstSMul GammaBar EG where
  continuous_const_smul g := Metric.continuous_iff.mpr fun u ε hε =>
    ⟨ε, hε, fun v hv => by rwa [dist_smul]⟩

/-- Uniform orbit separation: `Γ̄` acts freely and properly discontinuously on `EG`. -/
lemma orbit_separated (u : EG) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : GammaBar, g ≠ 1 → ε ≤ dist u (g • u) := by
  have hne : u.w.support.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    have := u.sum_one; rw [he, Finset.sum_empty] at this; norm_num at this
  obtain ⟨⟨n₀, g₀⟩, hm⟩ := hne
  have hpos : 0 < u.w (n₀, g₀) :=
    lt_of_le_of_ne (u.nonneg _) (Ne.symm (Finsupp.mem_support_iff.mp hm))
  refine ⟨u.w (n₀, g₀), hpos, fun g hg => ?_⟩
  have h0 : (g • u).w (n₀, g₀) = 0 := by
    rw [smul_w, smulFinsupp_apply]
    by_contra hnz
    have heq := u.one_per_level n₀ g₀ (g⁻¹ * g₀) (Finsupp.mem_support_iff.mp hm) hnz
    have hginv : g⁻¹ = 1 := mul_right_cancel (b := g₀) (by rw [one_mul]; exact heq.symm)
    exact hg (inv_eq_one.mp hginv)
  have hle := term_le_l1Norm (u.w - (g • u).w) (n₀, g₀)
  simp only [Finsupp.coe_sub, Pi.sub_apply, h0, sub_zero, abs_of_pos hpos] at hle
  exact hle

lemma smul_free {g : GammaBar} {u : EG} (h : g • u = u) : g = 1 := by
  by_contra hg
  obtain ⟨ε, hε, hsep⟩ := orbit_separated u
  have hle := hsep g hg
  rw [h, dist_self] at hle
  linarith

/-- Functorial pushforward on `EG` induced by a map `φ : ℕ → ℕ` (injective) and `ψ : Γ̄ → Γ̄`. -/
def mapEG (φ : ℕ → ℕ) (hφ : Function.Injective φ) (ψ : GammaBar → GammaBar) (u : EG) : EG where
  w := ∑ p ∈ u.w.support, Finsupp.single (φ p.1, ψ p.2) (u.w p)
  nonneg q := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun p _ => ?_
    by_cases h : q = (φ p.1, ψ p.2)
    · subst h; rw [Finsupp.single_eq_same]; exact u.nonneg p
    · rw [Finsupp.single_eq_of_ne h]
  sum_one := by
    have hsum : ∀ S : Finset Idx,
        (let f := ∑ p ∈ S, Finsupp.single (φ p.1, ψ p.2) (u.w p)
         ∑ q ∈ f.support, f q) = ∑ p ∈ S, u.w p := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        dsimp only at ih ⊢
        set f₁ : Idx →₀ ℝ := Finsupp.single (φ a.1, ψ a.2) (u.w a)
        set f₂ : Idx →₀ ℝ := ∑ p ∈ s, Finsupp.single (φ p.1, ψ p.2) (u.w p)
        have hlin : (∑ q ∈ (f₁ + f₂).support, (f₁ + f₂) q) =
            (∑ q ∈ f₁.support, f₁ q) + (∑ q ∈ f₂.support, f₂ q) := by
          rw [sum_eq_of_subset (f₁ + f₂) Finsupp.support_add]
          simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
          rw [← sum_eq_of_subset f₁ Finset.subset_union_left,
            ← sum_eq_of_subset f₂ Finset.subset_union_right]
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih,
          sum_eq_of_subset f₁ Finsupp.support_single_subset]
        simp [f₁]
    exact (hsum u.w.support).trans u.sum_one
  one_per_level n g₁ g₂ h₁ h₂ := by
    simp only [Finsupp.finsetSum_apply] at h₁ h₂
    obtain ⟨p₁, hp₁, hnz₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
    obtain ⟨p₂, hp₂, hnz₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₂
    have e₁ : (n, g₁) = (φ p₁.1, ψ p₁.2) := by
      by_contra hc; exact hnz₁ (Finsupp.single_eq_of_ne hc)
    have e₂ : (n, g₂) = (φ p₂.1, ψ p₂.2) := by
      by_contra hc; exact hnz₂ (Finsupp.single_eq_of_ne hc)
    have hn : p₁.1 = p₂.1 := hφ ((Prod.mk.inj e₁).1.symm.trans (Prod.mk.inj e₂).1)
    have hg : p₁.2 = p₂.2 := by
      rcases p₁ with ⟨m₁, x₁⟩; rcases p₂ with ⟨m₂, x₂⟩
      dsimp at hn; subst hn
      exact u.one_per_level m₁ x₁ x₂
        (Finsupp.mem_support_iff.mp hp₁) (Finsupp.mem_support_iff.mp hp₂)
    exact (Prod.mk.inj e₁).2.trans (by rw [hg]; exact (Prod.mk.inj e₂).2.symm)

lemma mapEG_w_eq (φ : ℕ → ℕ) (hφ : Function.Injective φ) (ψ : GammaBar → GammaBar)
    (u : EG) {S : Finset Idx} (hS : u.w.support ⊆ S) :
    (mapEG φ hφ ψ u).w = ∑ p ∈ S, Finsupp.single (φ p.1, ψ p.2) (u.w p) := by
  dsimp [mapEG]
  exact Finset.sum_subset hS fun p _ hp => by
    rw [Finsupp.notMem_support_iff.mp hp, Finsupp.single_zero]

lemma continuous_mapEG (φ : ℕ → ℕ) (hφ : Function.Injective φ) (ψ : GammaBar → GammaBar) :
    Continuous (mapEG φ hφ ψ) := by
  refine Metric.continuous_iff.mpr fun u ε hε => ⟨ε, hε, fun v hv => ?_⟩
  let S := u.w.support ∪ v.w.support
  have hdiff : (mapEG φ hφ ψ v).w - (mapEG φ hφ ψ u).w =
      ∑ p ∈ S, Finsupp.single (φ p.1, ψ p.2) ((v.w - u.w) p) := by
    rw [mapEG_w_eq φ hφ ψ v Finset.subset_union_right,
      mapEG_w_eq φ hφ ψ u Finset.subset_union_left, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      simp [Finsupp.single_sub]
  have hle : dist (mapEG φ hφ ψ v) (mapEG φ hφ ψ u) ≤ dist v u := by
    rw [dist_def, hdiff]
    refine (l1Norm_finset_sum_le S _).trans ?_
    simp_rw [l1Norm_single]
    have hsupp : (v.w - u.w).support ⊆ S := fun p hp => by
      rcases Finset.mem_union.mp (Finsupp.support_sub hp) with h | h
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ h
    rw [dist_def, l1Norm_eq_sum (v.w - u.w) hsupp]
  exact lt_of_le_of_lt hle hv

lemma mapEG_equivariant (φ : ℕ → ℕ) (hφ : Function.Injective φ) (ψ : GammaBar → GammaBar)
    (g₁ g₂ : GammaBar) (hψ : ∀ x, ψ (g₁ * x) = g₂ * ψ x) (u : EG) :
    mapEG φ hφ ψ (g₁ • u) = g₂ • mapEG φ hφ ψ u := by
  refine ext ?_
  have hsmul_sum : smulFinsupp g₂ (∑ p ∈ u.w.support, Finsupp.single (φ p.1, ψ p.2) (u.w p)) =
      ∑ p ∈ u.w.support, Finsupp.single (φ p.1, g₂ * ψ p.2) (u.w p) := by
    have hadd : ∀ a b : Idx →₀ ℝ, smulFinsupp g₂ (a + b) = smulFinsupp g₂ a + smulFinsupp g₂ b :=
      fun a b => by ext ⟨n, x⟩; simp [smulFinsupp_apply]
    induction u.w.support using Finset.induction_on with
    | empty => ext ⟨n, x⟩; simp [smulFinsupp_apply]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih, smulFinsupp_single]
  dsimp only [mapEG, smul_w]
  rw [hsmul_sum]
  refine Finset.sum_bij' (fun p _ => (permIdx g₁).symm p) (fun q _ => permIdx g₁ q)
    (fun ⟨n, x⟩ hp => by rw [Finsupp.mem_support_iff] at hp ⊢; rwa [smulFinsupp_apply] at hp)
    (fun ⟨n, x⟩ hq => by
      rw [Finsupp.mem_support_iff] at hq ⊢
      change u.w (n, g₁⁻¹ * (g₁ * x)) ≠ 0; rwa [inv_mul_cancel_left])
    (fun p _ => (permIdx g₁).apply_symm_apply p)
    (fun q _ => (permIdx g₁).symm_apply_apply q)
    (fun ⟨n, x⟩ _ => by
      have hp1 : ((permIdx g₁).symm (n, x)).1 = n := rfl
      have hp2 : ((permIdx g₁).symm (n, x)).2 = g₁⁻¹ * x := rfl
      have hp0 : (permIdx g₁).symm (n, x) = (n, g₁⁻¹ * x) := rfl
      rw [smulFinsupp_apply, hp1, hp2, hp0, ← hψ, mul_inv_cancel_left])

/-- Piecewise-linear schedule `τ_n(s) = min(1, max(0, 2^(n+1) s - 1))` sliding level `n` during
`(2^{-(n+1)}, 2^{-n})` so larger levels vacate before smaller levels move. -/
def slideRamp (n : ℕ) (s : ℝ) : ℝ :=
  min 1 (max 0 ((2 : ℝ) ^ (n + 1) * s - 1))

lemma slideRamp_zero (n : ℕ) : slideRamp n 0 = 0 := by
  simp only [slideRamp, mul_zero, zero_sub]
  rw [max_eq_left (by norm_num), min_eq_right (by norm_num)]

lemma slideRamp_one (n : ℕ) : slideRamp n 1 = 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith [show (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 from pow_succ 2 n]
  simp only [slideRamp, mul_one]
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

lemma slideRamp_bounds (n : ℕ) (s : ℝ) : 0 ≤ slideRamp n s ∧ slideRamp n s ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

lemma continuous_slideRamp (n : ℕ) : Continuous (slideRamp n) :=
  continuous_const.min (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))

lemma slideRamp_disjoint {n₁ n₂ : ℕ} {s : ℝ}
    (h₁ : 1 - slideRamp n₁ s ≠ 0) (h₂ : slideRamp n₂ s ≠ 0) : n₁ ≤ n₂ := by
  have hlt1 : slideRamp n₁ s < 1 :=
    lt_of_le_of_ne (slideRamp_bounds n₁ s).2 (fun e => h₁ (by linarith))
  have hgt0 : 0 < slideRamp n₂ s :=
    lt_of_le_of_ne (slideRamp_bounds n₂ s).1 (Ne.symm h₂)
  have ha : (2 : ℝ) ^ (n₁ + 1) * s - 1 < 1 := by
    by_contra hge
    have : slideRamp n₁ s = 1 := by
      simp only [slideRamp]
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    linarith
  have hb : 0 < (2 : ℝ) ^ (n₂ + 1) * s - 1 := by
    by_contra hle
    have : slideRamp n₂ s = 0 := by
      simp only [slideRamp]
      rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    linarith
  have hs_pos : 0 < s := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ (n₂ + 1) := by positivity
    nlinarith
  by_contra hgt
  have hle_n : n₂ + 2 ≤ n₁ + 1 := by omega
  have hpow : (2 : ℝ) ^ (n₂ + 2) ≤ (2 : ℝ) ^ (n₁ + 1) :=
    pow_le_pow_right₀ (by norm_num) hle_n
  have hmul : (2 : ℝ) ^ (n₂ + 2) * s ≤ (2 : ℝ) ^ (n₁ + 1) * s :=
    mul_le_mul_of_nonneg_right hpow hs_pos.le
  rw [show (2 : ℝ) ^ (n₂ + 2) = 2 * (2 : ℝ) ^ (n₂ + 1) by ring] at hmul
  linarith

def slideFinsupp (φ : ℕ → ℕ) (s : ℝ) (f : Idx →₀ ℝ) : Idx →₀ ℝ :=
  ∑ p ∈ f.support,
    (Finsupp.single p ((1 - slideRamp p.1 s) * f p) +
      Finsupp.single (φ p.1, p.2) (slideRamp p.1 s * f p))

lemma slideFinsupp_eq_sum (φ : ℕ → ℕ) (s : ℝ) (f : Idx →₀ ℝ) {S : Finset Idx}
    (hS : f.support ⊆ S) :
    slideFinsupp φ s f =
      ∑ p ∈ S, (Finsupp.single p ((1 - slideRamp p.1 s) * f p) +
        Finsupp.single (φ p.1, p.2) (slideRamp p.1 s * f p)) :=
  Finset.sum_subset hS fun p _ hp => by
    rw [Finsupp.notMem_support_iff.mp hp, mul_zero, mul_zero, Finsupp.single_zero,
      Finsupp.single_zero, add_zero]

/-- `Γ̄`-equivariant homotopy sliding `id_{EG}` to `mapEG φ hφ id` for any strictly increasing `φ`. -/
def slideHom (φ : ℕ → ℕ) (hφ : Function.Injective φ) (hgt : ∀ n, n < φ n)
    (s : unitInterval) (u : EG) : EG where
  w := slideFinsupp φ (s : ℝ) u.w
  nonneg q := by
    rw [slideFinsupp, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun p _ => ?_
    obtain ⟨h0, h1⟩ := slideRamp_bounds p.1 (s : ℝ)
    have hup := u.nonneg p
    rw [Finsupp.coe_add, Pi.add_apply]
    refine add_nonneg ?_ ?_
    · by_cases h : q = p
      · subst h; rw [Finsupp.single_eq_same]; exact mul_nonneg (sub_nonneg.mpr h1) hup
      · rw [Finsupp.single_eq_of_ne h]
    · by_cases h : q = (φ p.1, p.2)
      · subst h; rw [Finsupp.single_eq_same]; exact mul_nonneg h0 hup
      · rw [Finsupp.single_eq_of_ne h]
  sum_one := by
    have hsum : ∀ S : Finset Idx,
        (let f := ∑ p ∈ S,
           (Finsupp.single p ((1 - slideRamp p.1 (s : ℝ)) * u.w p) +
             Finsupp.single (φ p.1, p.2) (slideRamp p.1 (s : ℝ) * u.w p))
         ∑ q ∈ f.support, f q) = ∑ p ∈ S, u.w p := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        dsimp only at ih ⊢
        set f₁ : Idx →₀ ℝ := Finsupp.single a ((1 - slideRamp a.1 (s : ℝ)) * u.w a)
        set f₂ : Idx →₀ ℝ := Finsupp.single (φ a.1, a.2) (slideRamp a.1 (s : ℝ) * u.w a)
        set f₃ : Idx →₀ ℝ := ∑ p ∈ t,
          (Finsupp.single p ((1 - slideRamp p.1 (s : ℝ)) * u.w p) +
            Finsupp.single (φ p.1, p.2) (slideRamp p.1 (s : ℝ) * u.w p))
        have hlin : ∀ x y : Idx →₀ ℝ,
            (∑ q ∈ (x + y).support, (x + y) q) =
              (∑ q ∈ x.support, x q) + (∑ q ∈ y.support, y q) := fun x y => by
          rw [sum_eq_of_subset (x + y) Finsupp.support_add]
          simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
          rw [← sum_eq_of_subset x Finset.subset_union_left,
            ← sum_eq_of_subset y Finset.subset_union_right]
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, hlin, ih,
          sum_eq_of_subset f₁ Finsupp.support_single_subset,
          sum_eq_of_subset f₂ Finsupp.support_single_subset]
        simp only [f₁, f₂, Finset.sum_singleton, Finsupp.single_eq_same]
        ring
    exact (hsum u.w.support).trans u.sum_one
  one_per_level n g₁ g₂ h₁ h₂ := by
    have hextract : ∀ (g : GammaBar), slideFinsupp φ (s : ℝ) u.w (n, g) ≠ 0 →
        (u.w (n, g) ≠ 0 ∧ 1 - slideRamp n (s : ℝ) ≠ 0) ∨
        (∃ m : ℕ, φ m = n ∧ u.w (m, g) ≠ 0 ∧ slideRamp m (s : ℝ) ≠ 0) := by
      intro g hg
      simp only [slideFinsupp, Finsupp.finsetSum_apply, Finsupp.coe_add, Pi.add_apply] at hg
      obtain ⟨⟨m, x⟩, hmx, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      have hu : u.w (m, x) ≠ 0 := Finsupp.mem_support_iff.mp hmx
      by_cases ha : Finsupp.single (m, x) ((1 - slideRamp m (s : ℝ)) * u.w (m, x)) (n, g) ≠ 0
      · have he : (n, g) = (m, x) := by
          by_contra hc; exact ha (Finsupp.single_eq_of_ne hc)
        rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        rw [Finsupp.single_eq_same] at ha
        exact Or.inl ⟨hu, left_ne_zero_of_mul ha⟩
      · rw [not_not] at ha
        rw [ha, zero_add] at hnz
        have he : (n, g) = (φ m, x) := by
          by_contra hc; exact hnz (Finsupp.single_eq_of_ne hc)
        rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        rw [Finsupp.single_eq_same] at hnz
        exact Or.inr ⟨m, rfl, hu, left_ne_zero_of_mul hnz⟩
    rcases hextract g₁ h₁ with ⟨hu₁, hr₁⟩ | ⟨m₁, hm₁, hu₁, hr₁⟩ <;>
      rcases hextract g₂ h₂ with ⟨hu₂, hr₂⟩ | ⟨m₂, hm₂, hu₂, hr₂⟩
    · exact u.one_per_level n g₁ g₂ hu₁ hu₂
    · exfalso; have hle := slideRamp_disjoint hr₁ hr₂; have := hgt m₂; omega
    · exfalso; have hle := slideRamp_disjoint hr₂ hr₁; have := hgt m₁; omega
    · have hm : m₁ = m₂ := hφ (hm₁.trans hm₂.symm)
      subst hm; exact u.one_per_level m₁ g₁ g₂ hu₁ hu₂

lemma slideHom_zero (φ : ℕ → ℕ) (hφ : Function.Injective φ) (hgt : ∀ n, n < φ n) (u : EG) :
    slideHom φ hφ hgt 0 u = u := by
  refine ext ?_
  dsimp only [slideHom]
  change slideFinsupp φ 0 u.w = u.w
  simp only [slideFinsupp, slideRamp_zero, sub_zero, one_mul, zero_mul, Finsupp.single_zero,
    add_zero]
  ext q
  simp only [Finsupp.finsetSum_apply]
  by_cases hq : q ∈ u.w.support
  · rw [Finset.sum_eq_single q (fun p _ hp => Finsupp.single_eq_of_ne (Ne.symm hp))
      (fun h => absurd hq h), Finsupp.single_eq_same]
  · rw [Finsupp.notMem_support_iff.mp hq]
    exact Finset.sum_eq_zero fun p hp =>
      Finsupp.single_eq_of_ne (fun e => hq (e ▸ hp))

lemma slideHom_one (φ : ℕ → ℕ) (hφ : Function.Injective φ) (hgt : ∀ n, n < φ n) (u : EG) :
    slideHom φ hφ hgt 1 u = mapEG φ hφ id u := by
  refine ext ?_
  dsimp only [slideHom, mapEG]
  change slideFinsupp φ 1 u.w = _
  simp [slideFinsupp, slideRamp_one]

lemma slideHom_smul (φ : ℕ → ℕ) (hφ : Function.Injective φ) (hgt : ∀ n, n < φ n)
    (s : unitInterval) (g : GammaBar) (u : EG) :
    slideHom φ hφ hgt s (g • u) = g • slideHom φ hφ hgt s u := by
  refine ext ?_
  dsimp only [slideHom, smul_w]
  have hsmul : smulFinsupp g (slideFinsupp φ (s : ℝ) u.w) =
      ∑ p ∈ u.w.support,
        (Finsupp.single (p.1, g * p.2) ((1 - slideRamp p.1 (s : ℝ)) * u.w p) +
          Finsupp.single (φ p.1, g * p.2) (slideRamp p.1 (s : ℝ) * u.w p)) := by
    have hadd : ∀ a b : Idx →₀ ℝ, smulFinsupp g (a + b) = smulFinsupp g a + smulFinsupp g b :=
      fun a b => by ext ⟨n, x⟩; simp [smulFinsupp_apply]
    dsimp only [slideFinsupp]
    induction u.w.support using Finset.induction_on with
    | empty => ext ⟨n, x⟩; simp [smulFinsupp_apply]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, hadd, ih,
        smulFinsupp_single, smulFinsupp_single]
  rw [hsmul]
  dsimp only [slideFinsupp]
  refine Finset.sum_bij' (fun p _ => (permIdx g).symm p) (fun q _ => permIdx g q)
    (fun ⟨n, x⟩ hp => by rw [Finsupp.mem_support_iff] at hp ⊢; rwa [smulFinsupp_apply] at hp)
    (fun ⟨n, x⟩ hq => by
      rw [Finsupp.mem_support_iff] at hq ⊢
      change u.w (n, g⁻¹ * (g * x)) ≠ 0; rwa [inv_mul_cancel_left])
    (fun p _ => (permIdx g).apply_symm_apply p)
    (fun q _ => (permIdx g).symm_apply_apply q)
    (fun ⟨n, x⟩ _ => by
      have hp1 : ((permIdx g).symm (n, x)).1 = n := rfl
      have hp2 : ((permIdx g).symm (n, x)).2 = g⁻¹ * x := rfl
      have hp0 : (permIdx g).symm (n, x) = (n, g⁻¹ * x) := rfl
      rw [smulFinsupp_apply, hp1, hp2, hp0, mul_inv_cancel_left])

lemma continuous_slideHom (φ : ℕ → ℕ) (hφ : Function.Injective φ) (hgt : ∀ n, n < φ n) :
    Continuous (fun p : unitInterval × EG => slideHom φ hφ hgt p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, u₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h1lip : ∀ (s : unitInterval) (u v : EG),
      dist (slideHom φ hφ hgt s u) (slideHom φ hφ hgt s v) ≤ dist u v := by
    intro s u v
    let S := u.w.support ∪ v.w.support
    have hdiff : slideFinsupp φ (s : ℝ) u.w - slideFinsupp φ (s : ℝ) v.w =
        ∑ p ∈ S, (Finsupp.single p ((1 - slideRamp p.1 (s : ℝ)) * (u.w - v.w) p) +
          Finsupp.single (φ p.1, p.2) (slideRamp p.1 (s : ℝ) * (u.w - v.w) p)) := by
      rw [slideFinsupp_eq_sum φ _ u.w Finset.subset_union_left,
        slideFinsupp_eq_sum φ _ v.w Finset.subset_union_right, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finsupp.coe_sub, Pi.sub_apply, mul_sub, Finsupp.single_sub]
      abel
    rw [dist_def]; dsimp only [slideHom]; rw [hdiff]
    refine (l1Norm_finset_sum_le S _).trans ?_
    rw [dist_def, l1Norm_eq_sum (u.w - v.w) Finsupp.support_sub]
    refine Finset.sum_le_sum fun p _ => ?_
    obtain ⟨h0, h1⟩ := slideRamp_bounds p.1 (s : ℝ)
    refine (l1Norm_add_le _ _).trans ?_
    rw [l1Norm_single, l1Norm_single, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1),
      abs_of_nonneg h0]
    linarith
  let ψs : unitInterval → ℝ := fun s =>
    ∑ p ∈ u₀.w.support, 2 * |slideRamp p.1 (s : ℝ) - slideRamp p.1 (s₀ : ℝ)| * |u₀.w p|
  have hψ_cont : Continuous ψs :=
    continuous_finsetSum _ fun p _ =>
      (continuous_const.mul
        (((continuous_slideRamp p.1).comp continuous_subtype_val).sub continuous_const).abs).mul
        continuous_const
  have hψ0 : ψs s₀ = 0 := by simp [ψs]
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hψ_cont.continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), ?_⟩
  rintro ⟨s, u⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hs_bound : dist (slideHom φ hφ hgt s u₀) (slideHom φ hφ hgt s₀ u₀) ≤ ψs s := by
    have hdiff : slideFinsupp φ (s : ℝ) u₀.w - slideFinsupp φ (s₀ : ℝ) u₀.w =
        ∑ p ∈ u₀.w.support,
          (Finsupp.single p (-(slideRamp p.1 (s : ℝ) - slideRamp p.1 (s₀ : ℝ)) * u₀.w p) +
            Finsupp.single (φ p.1, p.2)
              ((slideRamp p.1 (s : ℝ) - slideRamp p.1 (s₀ : ℝ)) * u₀.w p)) := by
      dsimp only [slideFinsupp]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ext q
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_apply]
      split_ifs <;> ring
    rw [dist_def]; dsimp only [slideHom]; rw [hdiff]
    refine (l1Norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine (l1Norm_add_le _ _).trans ?_
    rw [l1Norm_single, l1Norm_single, abs_mul, abs_mul, abs_neg]
    linarith
  have hψ_lt : ψs s < ε / 2 := by
    have := hball (lt_of_lt_of_le hdist.1 (min_le_left _ _))
    rw [Real.dist_eq, hψ0, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hu_lt : dist u u₀ < ε / 2 := lt_of_lt_of_le hdist.2 (min_le_right _ _)
  calc dist (slideHom φ hφ hgt s u) (slideHom φ hφ hgt s₀ u₀)
      ≤ dist (slideHom φ hφ hgt s u) (slideHom φ hφ hgt s u₀) +
          dist (slideHom φ hφ hgt s u₀) (slideHom φ hφ hgt s₀ u₀) := dist_triangle _ _ _
    _ ≤ dist u u₀ + ψs s := add_le_add (h1lip s u u₀) hs_bound
    _ < ε / 2 + ε / 2 := add_lt_add hu_lt hψ_lt
    _ = ε := add_halves ε

def oddShift : ℕ → ℕ := fun n => 2 * n + 1
def posEvShift : ℕ → ℕ := fun n => 2 * n + 2

lemma oddShift_inj : Function.Injective oddShift := fun _ _ h => by dsimp [oddShift] at h; omega
lemma posEvShift_inj : Function.Injective posEvShift := fun _ _ h => by dsimp [posEvShift] at h; omega
lemma oddShift_gt (n : ℕ) : n < oddShift n := by dsimp [oddShift]; omega
lemma posEvShift_gt (n : ℕ) : n < posEvShift n := by dsimp [posEvShift]; omega

/-- Convex combination of two `EG` points supported on even vs. odd levels. -/
def parityJoin (s : unitInterval) (u v : EG)
    (hu : ∀ n g, Odd n → u.w (n, g) = 0)
    (hv : ∀ n g, Even n → v.w (n, g) = 0) : EG where
  w := (1 - (s : ℝ)) • u.w + (s : ℝ) • v.w
  nonneg p := add_nonneg
    (mul_nonneg (sub_nonneg.mpr s.2.2) (u.nonneg p))
    (mul_nonneg s.2.1 (v.nonneg p))
  sum_one := by
    let f₁ := (1 - (s : ℝ)) • u.w
    let f₂ := (s : ℝ) • v.w
    rw [sum_eq_of_subset (f₁ + f₂) Finsupp.support_add]
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    rw [← sum_eq_of_subset f₁ Finset.subset_union_left,
      ← sum_eq_of_subset f₂ Finset.subset_union_right,
      sum_eq_of_subset f₁ Finsupp.support_smul,
      sum_eq_of_subset f₂ Finsupp.support_smul]
    simp only [f₁, f₂, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      u.sum_one, v.sum_one, mul_one]
    ring
  one_per_level n g₁ g₂ h₁ h₂ := by
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h₁ h₂
    rcases Nat.even_or_odd n with he | ho
    · rw [hv n g₁ he, mul_zero, add_zero] at h₁
      rw [hv n g₂ he, mul_zero, add_zero] at h₂
      exact u.one_per_level n g₁ g₂ (right_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₂)
    · rw [hu n g₁ ho, mul_zero, zero_add] at h₁
      rw [hu n g₂ ho, mul_zero, zero_add] at h₂
      exact v.one_per_level n g₁ g₂ (right_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₂)

lemma continuous_parityJoin {α : Type} [TopologicalSpace α]
    (s : α → unitInterval) (u v : α → EG)
    (hs : Continuous s) (hu : Continuous u) (hv : Continuous v)
    (hupar : ∀ a n g, Odd n → (u a).w (n, g) = 0)
    (hvpar : ∀ a n g, Even n → (v a).w (n, g) = 0) :
    Continuous (fun a => parityJoin (s a) (u a) (v a) (hupar a) (hvpar a)) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have hmem := Filter.inter_mem
    (Filter.inter_mem
      (hs.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (s a₀) (by linarith : 0 < ε / 6)))
      (hu.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (u a₀) (by linarith : 0 < ε / 3))))
    (hv.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (v a₀) (by linarith : 0 < ε / 3)))
  refine Filter.mem_of_superset hmem fun a ha => ?_
  obtain ⟨⟨hsa, hua⟩, hva⟩ := ha
  rw [Set.mem_preimage, Metric.mem_ball] at hsa hua hva
  have hnorm1 : ∀ x : EG, l1Norm x.w = 1 := fun x => by
    rw [l1Norm, Finset.sum_congr rfl fun p _ => abs_of_nonneg (x.nonneg p), x.sum_one]
  have hdecomp :
      ((1 - (s a : ℝ)) • (u a).w + (s a : ℝ) • (v a).w) -
        ((1 - (s a₀ : ℝ)) • (u a₀).w + (s a₀ : ℝ) • (v a₀).w) =
      (1 - (s a : ℝ)) • ((u a).w - (u a₀).w) +
        (s a : ℝ) • ((v a).w - (v a₀).w) +
        ((s a₀ : ℝ) - (s a : ℝ)) • (u a₀).w +
        ((s a : ℝ) - (s a₀ : ℝ)) • (v a₀).w := by
    ext p; simp; ring
  have hle : dist (parityJoin (s a) (u a) (v a) (hupar a) (hvpar a))
      (parityJoin (s a₀) (u a₀) (v a₀) (hupar a₀) (hvpar a₀)) ≤
      dist (u a) (u a₀) + dist (v a) (v a₀) + 2 * |(s a : ℝ) - (s a₀ : ℝ)| := by
    rw [dist_def]; dsimp only [parityJoin]; rw [hdecomp]
    let v₁ := (1 - (s a : ℝ)) • ((u a).w - (u a₀).w)
    let v₂ := (s a : ℝ) • ((v a).w - (v a₀).w)
    let v₃ := ((s a₀ : ℝ) - (s a : ℝ)) • (u a₀).w
    let v₄ := ((s a : ℝ) - (s a₀ : ℝ)) • (v a₀).w
    have h1 : l1Norm (v₁ + v₂ + v₃ + v₄) ≤
        l1Norm v₁ + l1Norm v₂ + l1Norm v₃ + l1Norm v₄ :=
      (l1Norm_add_le (v₁ + v₂ + v₃) v₄).trans
        (add_le_add ((l1Norm_add_le (v₁ + v₂) v₃).trans
          (add_le_add (l1Norm_add_le v₁ v₂) le_rfl)) le_rfl)
    refine h1.trans ?_
    simp only [v₁, v₂, v₃, v₄, l1Norm_smul, hnorm1, mul_one, abs_sub_comm (s a₀ : ℝ) (s a : ℝ)]
    have hb1 : |1 - (s a : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (s a).2.2)]; linarith [(s a).2.1]
    have hb2 : |(s a : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (s a).2.1]; exact (s a).2.2
    have hm1 : |1 - (s a : ℝ)| * dist (u a) (u a₀) ≤ 1 * dist (u a) (u a₀) :=
      mul_le_mul_of_nonneg_right hb1 dist_nonneg
    have hm2 : |(s a : ℝ)| * dist (v a) (v a₀) ≤ 1 * dist (v a) (v a₀) :=
      mul_le_mul_of_nonneg_right hb2 dist_nonneg
    rw [← dist_def, ← dist_def]
    linarith
  have hs' : |(s a : ℝ) - (s a₀ : ℝ)| < ε / 6 := by
    rwa [Subtype.dist_eq, Real.dist_eq] at hsa
  exact lt_of_le_of_lt hle (by linarith)

lemma oddShift_zero_on_even (ψ : GammaBar → GammaBar) (u : EG) (n : ℕ) (g : GammaBar)
    (hn : Even n) : (mapEG oddShift oddShift_inj ψ u).w (n, g) = 0 := by
  dsimp [mapEG, oddShift]
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p _ => Finsupp.single_eq_of_ne fun e => ?_
  have := (Prod.mk.inj e).1
  rcases hn with ⟨k, hk⟩; omega

lemma posEvShift_zero_on_odd (ψ : GammaBar → GammaBar) (u : EG) (n : ℕ) (g : GammaBar)
    (hn : Odd n) : (mapEG posEvShift posEvShift_inj ψ u).w (n, g) = 0 := by
  dsimp [mapEG, posEvShift]
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p _ => Finsupp.single_eq_of_ne fun e => ?_
  have := (Prod.mk.inj e).1
  rcases hn with ⟨k, hk⟩; omega

lemma basePt_zero_on_odd (n : ℕ) (g : GammaBar) (hn : Odd n) : basePt.w (n, g) = 0 := by
  refine Finsupp.single_eq_of_ne fun e => ?_
  have := (Prod.mk.inj e).1
  rcases hn with ⟨k, hk⟩; omega

/-- Continuity of parametric `Path.trans` on `A × I`. -/
lemma continuous_param_trans {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {x y z : A → B} (p : ∀ a, Path (x a) (y a)) (q : ∀ a, Path (y a) (z a))
    (hp : Continuous (fun r : A × unitInterval => p r.1 r.2))
    (hq : Continuous (fun r : A × unitInterval => q r.1 r.2)) :
    Continuous (fun r : A × unitInterval => ((p r.1).trans (q r.1)) r.2) := by
  have hf : Continuous (fun r : A × unitInterval =>
      p r.1 ⟨min 1 (2 * (r.2 : ℝ)),
        ⟨le_min zero_le_one (mul_nonneg (by norm_num) r.2.2.1), min_le_left _ _⟩⟩) :=
    hp.comp (continuous_fst.prodMk (Continuous.subtype_mk
      (continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_snd))) _))
  have hg : Continuous (fun r : A × unitInterval =>
      q r.1 ⟨max 0 (2 * (r.2 : ℝ) - 1),
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [r.2.2.2])⟩⟩) :=
    hq.comp (continuous_fst.prodMk (Continuous.subtype_mk
      (continuous_const.max
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)) _))
  have hpiece : Continuous (fun r : A × unitInterval =>
      if (r.2 : ℝ) ≤ 1 / 2 then
        p r.1 ⟨min 1 (2 * (r.2 : ℝ)),
          ⟨le_min zero_le_one (mul_nonneg (by norm_num) r.2.2.1), min_le_left _ _⟩⟩
      else
        q r.1 ⟨max 0 (2 * (r.2 : ℝ) - 1),
          ⟨le_max_left _ _, max_le zero_le_one (by linarith [r.2.2.2])⟩⟩) := by
    refine Continuous.if_le hf hg (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    rintro ⟨a, t⟩ ht
    dsimp only at ht
    have h1 : (⟨min 1 (2 * (t : ℝ)),
        ⟨le_min zero_le_one (mul_nonneg (by norm_num) t.2.1), min_le_left _ _⟩⟩ :
        unitInterval) = 1 := Subtype.ext (by dsimp; rw [ht]; norm_num)
    have h0 : (⟨max 0 (2 * (t : ℝ) - 1),
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩⟩ :
        unitInterval) = 0 := Subtype.ext (by dsimp; rw [ht]; norm_num)
    rw [h1, h0, (p a).target, (q a).source]
  refine hpiece.congr fun ⟨a, t⟩ => ?_
  dsimp only
  rw [Path.trans_apply]
  split_ifs with h
  · have ht : (t : ℝ) ≤ (1 : ℝ) / 2 := h
    have h2 : 2 * (t : ℝ) ≤ 1 := by linarith
    exact congrArg (p a) (Subtype.ext (min_eq_right h2))
  · have ht : (1 : ℝ) / 2 < (t : ℝ) := lt_of_not_ge h
    have h2 : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
    exact congrArg (q a) (Subtype.ext (max_eq_right h2))

/-- First stage of contraction of `EG`: slide all coordinates to odd levels. -/
def contractHom1 : ContinuousMap.Homotopy (ContinuousMap.id EG)
    ⟨mapEG oddShift oddShift_inj id, continuous_mapEG oddShift oddShift_inj id⟩ where
  toFun p := slideHom oddShift oddShift_inj oddShift_gt p.1 p.2
  continuous_toFun := continuous_slideHom oddShift oddShift_inj oddShift_gt
  map_zero_left := slideHom_zero oddShift oddShift_inj oddShift_gt
  map_one_left := slideHom_one oddShift oddShift_inj oddShift_gt

/-- Second stage of contraction of `EG`: linear join from odd levels to `basePt`. -/
def contractHom2 : ContinuousMap.Homotopy
    (⟨mapEG oddShift oddShift_inj id, continuous_mapEG oddShift oddShift_inj id⟩ : C(EG, EG))
    (ContinuousMap.const EG basePt) where
  toFun p := parityJoin (unitInterval.symm p.1) basePt
    (mapEG oddShift oddShift_inj id p.2) basePt_zero_on_odd (oddShift_zero_on_even id p.2)
  continuous_toFun := continuous_parityJoin
    (fun p : unitInterval × EG => unitInterval.symm p.1)
    (fun _ : unitInterval × EG => basePt)
    (fun p : unitInterval × EG => mapEG oddShift oddShift_inj id p.2)
    (unitInterval.continuous_symm.comp continuous_fst) continuous_const
    ((continuous_mapEG oddShift oddShift_inj id).comp continuous_snd)
    (fun _ => basePt_zero_on_odd) (fun p => oddShift_zero_on_even id p.2)
  map_zero_left u := ext <| by dsimp [parityJoin]; norm_num
  map_one_left u := ext <| by dsimp [parityJoin]; norm_num

/-- Explicit contraction `id_{EG} ≃ const basePt` of `EG`. -/
def contractHom : ContinuousMap.Homotopy (ContinuousMap.id EG) (ContinuousMap.const EG basePt) :=
  contractHom1.trans contractHom2

/-- Every point of `EG` is connected to `basePt` by a continuous path. -/
def pathFromBase (u : EG) : Path basePt u where
  toFun t := contractHom (unitInterval.symm t, u)
  continuous_toFun :=
    contractHom.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)
  source' := by rw [unitInterval.symm_zero]; exact contractHom.map_one_left u
  target' := by rw [unitInterval.symm_one]; exact contractHom.map_zero_left u

/-- `EG` is simply connected: any two paths in `EG` with common endpoints are path-homotopic. -/
lemma path_homotopic_all {a b : EG} (p q : Path a b) : p.Homotopic q := by
  let H := contractHom
  have hcap : ∀ γ : Path a b,
      γ.Homotopic ((pathFromBase a).symm.trans (pathFromBase b)) := by
    intro γ
    let left : ∀ s : unitInterval, Path a (H (s, a)) := fun s =>
      { toFun := fun t => H (⟨(s : ℝ) * (t : ℝ),
          ⟨mul_nonneg s.2.1 t.2.1, mul_le_one₀ s.2.2 t.2.1 t.2.2⟩⟩, a)
        continuous_toFun := H.continuous.comp
          ((Continuous.subtype_mk
            (continuous_const.mul continuous_subtype_val) _).prodMk continuous_const)
        source' := by
          have h0 : (⟨(s : ℝ) * (0 : unitInterval),
              ⟨mul_nonneg s.2.1 (0 : unitInterval).2.1,
               mul_le_one₀ s.2.2 (0 : unitInterval).2.1 (0 : unitInterval).2.2⟩⟩ :
              unitInterval) = 0 := Subtype.ext (mul_zero _)
          rw [h0]; exact H.map_zero_left a
        target' := by
          have h1 : (⟨(s : ℝ) * (1 : unitInterval),
              ⟨mul_nonneg s.2.1 (1 : unitInterval).2.1,
               mul_le_one₀ s.2.2 (1 : unitInterval).2.1 (1 : unitInterval).2.2⟩⟩ :
              unitInterval) = s := Subtype.ext (mul_one _)
          exact congrArg (fun r => H (r, a)) h1 }
    let mid : ∀ s : unitInterval, Path (H (s, a)) (H (s, b)) := fun s =>
      { toFun := fun t => H (s, γ t)
        continuous_toFun := H.continuous.comp (continuous_const.prodMk γ.continuous)
        source' := by rw [γ.source]
        target' := by rw [γ.target] }
    let right : ∀ s : unitInterval, Path (H (s, b)) b := fun s =>
      { toFun := fun t => H (⟨(s : ℝ) * (1 - (t : ℝ)),
          ⟨mul_nonneg s.2.1 (sub_nonneg.mpr t.2.2),
           mul_le_one₀ s.2.2 (sub_nonneg.mpr t.2.2) (by linarith [t.2.1])⟩⟩, b)
        continuous_toFun := H.continuous.comp
          ((Continuous.subtype_mk
            (continuous_const.mul (continuous_const.sub continuous_subtype_val)) _).prodMk
            continuous_const)
        source' := by
          have h0 : (⟨(s : ℝ) * (1 - ((0 : unitInterval) : ℝ)),
              ⟨mul_nonneg s.2.1 (sub_nonneg.mpr (0 : unitInterval).2.2),
               mul_le_one₀ s.2.2 (sub_nonneg.mpr (0 : unitInterval).2.2)
                 (by linarith [(0 : unitInterval).2.1])⟩⟩ :
              unitInterval) = s := Subtype.ext (by change (s : ℝ) * (1 - 0) = s; ring)
          rw [h0]
        target' := by
          have h1 : (⟨(s : ℝ) * (1 - ((1 : unitInterval) : ℝ)),
              ⟨mul_nonneg s.2.1 (sub_nonneg.mpr (1 : unitInterval).2.2),
               mul_le_one₀ s.2.2 (sub_nonneg.mpr (1 : unitInterval).2.2)
                 (by linarith [(1 : unitInterval).2.1])⟩⟩ :
              unitInterval) = 0 := Subtype.ext (by change (s : ℝ) * (1 - 1) = 0; ring)
          rw [h1]; exact H.map_zero_left b }
    let c : unitInterval → Path a b := fun s => ((left s).trans (mid s)).trans (right s)
    have hleft : Continuous (fun r : unitInterval × unitInterval => left r.1 r.2) :=
      H.continuous.comp
        ((Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd)) _).prodMk continuous_const)
    have hmid : Continuous (fun r : unitInterval × unitInterval => mid r.1 r.2) :=
      H.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
    have hright : Continuous (fun r : unitInterval × unitInterval => right r.1 r.2) :=
      H.continuous.comp
        ((Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_const.sub (continuous_subtype_val.comp continuous_snd))) _).prodMk
          continuous_const)
    have hcont : Continuous (fun r : unitInterval × unitInterval => c r.1 r.2) :=
      continuous_param_trans (fun s => (left s).trans (mid s)) right
        (continuous_param_trans left mid hleft hmid) hright
    have h01 : (c 0).Homotopic (c 1) :=
      ⟨{ toFun := fun r => c r.1 r.2
         continuous_toFun := hcont
         map_zero_left := fun _ => rfl
         map_one_left := fun _ => rfl
         prop' := fun s t ht => by
           rcases ht with rfl | rfl
           · exact ((c s).source).trans (c 0).source.symm
           · exact ((c s).target).trans (c 0).target.symm }⟩
    have hc0 : γ.Homotopic (c 0) := by
      have hl0 : (left 0).cast rfl (H.map_zero_left a).symm = Path.refl a := by
        ext u; change H (⟨(0 : ℝ) * (u : ℝ), _⟩, a) = a
        have he : (⟨(0 : ℝ) * (u : ℝ),
            ⟨mul_nonneg (0 : unitInterval).2.1 u.2.1,
             mul_le_one₀ (0 : unitInterval).2.2 u.2.1 u.2.2⟩⟩ : unitInterval) = 0 :=
          Subtype.ext (zero_mul _)
        rw [he]; exact H.map_zero_left a
      have hr0 : (right 0).cast (H.map_zero_left b).symm rfl = Path.refl b := by
        ext u; change H (⟨(0 : ℝ) * (1 - (u : ℝ)), _⟩, b) = b
        have he : (⟨(0 : ℝ) * (1 - (u : ℝ)),
            ⟨mul_nonneg (0 : unitInterval).2.1 (sub_nonneg.mpr u.2.2),
             mul_le_one₀ (0 : unitInterval).2.2 (sub_nonneg.mpr u.2.2) (by linarith [u.2.1])⟩⟩ :
            unitInterval) = 0 := Subtype.ext (zero_mul _)
        rw [he]; exact H.map_zero_left b
      have hceq0 : c 0 = ((Path.refl a).trans γ).trans (Path.refl b) := by
        have hlm : (left 0).trans (mid 0) = ((Path.refl a).trans γ).cast rfl (H.map_zero_left b) := by
          rw [← hl0]; ext t
          have hL := Path.trans_apply (left 0) (mid 0) t
          have hR := Path.trans_apply ((left 0).cast rfl (H.map_zero_left a).symm) γ t
          change ((left 0).trans (mid 0)) t = (((left 0).cast rfl (H.map_zero_left a).symm).trans γ) t
          rw [hL, hR]
          split_ifs
          · rfl
          · exact H.map_zero_left _
        change ((left 0).trans (mid 0)).trans (right 0) = _
        rw [hlm, ← hr0]; rfl
      rw [hceq0]
      exact ((Path.Homotopic.refl_trans γ).symm).trans (Path.Homotopic.trans_refl _).symm
    have hc1 : (c 1).Homotopic ((pathFromBase a).symm.trans (pathFromBase b)) := by
      have hl1 : (left 1).cast rfl (H.map_one_left a).symm = (pathFromBase a).symm := by
        ext u
        change H (⟨(1 : ℝ) * (u : ℝ), _⟩, a) = H (unitInterval.symm (unitInterval.symm u), a)
        rw [unitInterval.symm_symm]
        congr 2; exact Subtype.ext (one_mul _)
      have hr1 : (right 1).cast (H.map_one_left b).symm rfl = pathFromBase b := by
        ext u
        change H (⟨(1 : ℝ) * (1 - (u : ℝ)), _⟩, b) = H (unitInterval.symm u, b)
        congr 2; exact Subtype.ext (one_mul _)
      have hceq : c 1 =
          (((pathFromBase a).symm.trans (Path.refl basePt)).trans (pathFromBase b)) := by
        have hlm : (left 1).trans (mid 1) =
            ((pathFromBase a).symm.trans (Path.refl basePt)).cast rfl (H.map_one_left b) := by
          rw [← hl1]; ext t
          have hL := Path.trans_apply (left 1) (mid 1) t
          have hR := Path.trans_apply ((left 1).cast rfl (H.map_one_left a).symm) (Path.refl basePt) t
          change ((left 1).trans (mid 1)) t =
            (((left 1).cast rfl (H.map_one_left a).symm).trans (Path.refl basePt)) t
          rw [hL, hR]
          split_ifs
          · rfl
          · exact H.map_one_left _
        change ((left 1).trans (mid 1)).trans (right 1) = _
        rw [hlm, ← hr1]; rfl
      rw [hceq]
      exact Path.Homotopic.hcomp (Path.Homotopic.trans_refl _) (Path.Homotopic.refl _)
    exact (hc0.trans h01).trans hc1
  exact (hcap p).trans (hcap q).symm

/-- The left-`Π`-equivariant map `mapPsi : EG → EG` induced by `GammaBar.psi`. -/
def mapPsi : EG → EG := mapEG id Function.injective_id GammaBar.psi

lemma continuous_mapPsi : Continuous mapPsi := continuous_mapEG id Function.injective_id _

lemma mapPsi_piSub {p : GammaBar} (hp : p ∈ GammaBar.PiSub) (u : EG) :
    mapPsi (p • u) = (⟨GammaBar.rho p, 0⟩ : GammaBar) • mapPsi u :=
  mapEG_equivariant id Function.injective_id GammaBar.psi p ⟨GammaBar.rho p, 0⟩
    (GammaBar.psi_eq_mul_rho hp) u

lemma mapPsi_hSub {p : GammaBar} (hp : p ∈ GammaBar.HSub) (u : EG) :
    mapPsi (p • u) = p • mapPsi u :=
  mapEG_equivariant id Function.injective_id GammaBar.psi p p
    (GammaBar.psi_mul_hSub hp) u

/-- Concatenation of two `H`-equivariant homotopies on `EG`. -/
lemma concat_hSub_homotopy (A B : C(unitInterval × EG, EG))
    (hAB : ∀ u, A (1, u) = B (0, u))
    (hAe : ∀ s (p : GammaBar), p ∈ GammaBar.HSub → ∀ u, A (s, p • u) = p • A (s, u))
    (hBe : ∀ s (p : GammaBar), p ∈ GammaBar.HSub → ∀ u, B (s, p • u) = p • B (s, u)) :
    ∃ C : C(unitInterval × EG, EG),
      (∀ u, C (0, u) = A (0, u)) ∧ (∀ u, C (1, u) = B (1, u)) ∧
      (∀ s (p : GammaBar), p ∈ GammaBar.HSub → ∀ u, C (s, p • u) = p • C (s, u)) := by
  let sL : unitInterval → unitInterval := fun s =>
    ⟨min 1 (2 * (s : ℝ)),
     ⟨le_min zero_le_one (mul_nonneg zero_le_two s.2.1), min_le_left _ _⟩⟩
  let sR : unitInterval → unitInterval := fun s =>
    ⟨max 0 (2 * (s : ℝ) - 1),
     ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩⟩
  have hsL : Continuous sL :=
    Continuous.subtype_mk (continuous_const.min (continuous_const.mul continuous_subtype_val)) _
  have hsR : Continuous sR :=
    Continuous.subtype_mk
      (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _
  let fn : unitInterval × EG → EG := fun q =>
    if (q.1 : ℝ) ≤ 1 / 2 then A (sL q.1, q.2) else B (sR q.1, q.2)
  have hcont : Continuous fn := by
    refine Continuous.if_le
      (A.continuous.comp ((hsL.comp continuous_fst).prodMk continuous_snd))
      (B.continuous.comp ((hsR.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun q hq => ?_
    have h1 : sL q.1 = 1 := Subtype.ext (by dsimp [sL]; rw [hq]; norm_num)
    have h0 : sR q.1 = 0 := Subtype.ext (by dsimp [sR]; rw [hq]; norm_num)
    rw [h1, h0, hAB]
  refine ⟨⟨fn, hcont⟩, fun u => ?_, fun u => ?_, fun s p hp u => ?_⟩
  · dsimp [fn]; rw [if_pos (by norm_num)]
    have h0 : sL 0 = 0 := Subtype.ext (by dsimp [sL]; norm_num)
    rw [h0]
  · dsimp [fn]; rw [if_neg (by norm_num)]
    have h1 : sR 1 = 1 := Subtype.ext (by dsimp [sR]; norm_num)
    rw [h1]
  · dsimp [fn]; split_ifs
    · exact hAe (sL s) p hp u
    · exact hBe (sR s) p hp u

/-- Middle parity-interleaving stage of the `H`-equivariant homotopy on `EG`. -/
def psiJoinStage : C(unitInterval × EG, EG) where
  toFun q := parityJoin q.1
    (mapEG posEvShift posEvShift_inj id (mapPsi q.2))
    (mapEG oddShift oddShift_inj id q.2)
    (posEvShift_zero_on_odd id (mapPsi q.2))
    (oddShift_zero_on_even id q.2)
  continuous_toFun := continuous_parityJoin
    (fun q : unitInterval × EG => q.1)
    (fun q : unitInterval × EG => mapEG posEvShift posEvShift_inj id (mapPsi q.2))
    (fun q : unitInterval × EG => mapEG oddShift oddShift_inj id q.2)
    continuous_fst
    ((continuous_mapEG posEvShift posEvShift_inj id).comp (continuous_mapPsi.comp continuous_snd))
    ((continuous_mapEG oddShift oddShift_inj id).comp continuous_snd)
    (fun q => posEvShift_zero_on_odd id (mapPsi q.2))
    (fun q => oddShift_zero_on_even id q.2)

lemma psiJoinStage_w (s : unitInterval) (u : EG) :
    (psiJoinStage (s, u)).w =
      (1 - (s : ℝ)) • (mapEG posEvShift posEvShift_inj id (mapPsi u)).w +
        (s : ℝ) • (mapEG oddShift oddShift_inj id u).w := rfl

lemma psiJoinStage_hSub (s : unitInterval) {p : GammaBar} (hp : p ∈ GammaBar.HSub) (u : EG) :
    psiJoinStage (s, p • u) = p • psiJoinStage (s, u) := by
  refine ext ?_
  have hev : mapEG posEvShift posEvShift_inj id (mapPsi (p • u)) =
      p • mapEG posEvShift posEvShift_inj id (mapPsi u) := by
    rw [mapPsi_hSub hp]; exact mapEG_equivariant _ _ id p p (fun _ => rfl) _
  have hodd : mapEG oddShift oddShift_inj id (p • u) =
      p • mapEG oddShift oddShift_inj id u :=
    mapEG_equivariant _ _ id p p (fun _ => rfl) _
  rw [psiJoinStage_w, smul_w, psiJoinStage_w, hev, hodd, smul_w, smul_w]
  ext ⟨n, x⟩; simp [smulFinsupp_apply]

/-- First sliding stage of the `H`-equivariant homotopy on `EG`. -/
def psiSlide1 : C(unitInterval × EG, EG) where
  toFun q := slideHom posEvShift posEvShift_inj posEvShift_gt q.1 (mapPsi q.2)
  continuous_toFun := (continuous_slideHom posEvShift posEvShift_inj posEvShift_gt).comp
    (continuous_fst.prodMk (continuous_mapPsi.comp continuous_snd))

/-- Third sliding stage of the `H`-equivariant homotopy on `EG`. -/
def psiSlide3 : C(unitInterval × EG, EG) where
  toFun q := slideHom oddShift oddShift_inj oddShift_gt (unitInterval.symm q.1) q.2
  continuous_toFun :=
    @Continuous.comp (unitInterval × EG) (unitInterval × EG) EG _ _ _
      (fun q => (unitInterval.symm q.1, q.2))
      (fun q => slideHom oddShift oddShift_inj oddShift_gt q.1 q.2)
      (continuous_slideHom oddShift oddShift_inj oddShift_gt)
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)

/-- Explicit `H`-equivariant homotopy `mapPsi ≃ id_{EG}` via even/odd level interleaving. -/
lemma exists_hSub_homotopy_mapPsi :
    ∃ F : C(unitInterval × EG, EG),
      (∀ u, F (0, u) = mapPsi u) ∧
      (∀ u, F (1, u) = u) ∧
      (∀ (s : unitInterval) (p : GammaBar), p ∈ GammaBar.HSub →
        ∀ u, F (s, p • u) = p • F (s, u)) := by
  have hF1e : ∀ s (p : GammaBar), p ∈ GammaBar.HSub →
      ∀ u, psiSlide1 (s, p • u) = p • psiSlide1 (s, u) := fun s p hp u => by
    change slideHom posEvShift posEvShift_inj posEvShift_gt s (mapPsi (p • u)) =
      p • slideHom posEvShift posEvShift_inj posEvShift_gt s (mapPsi u)
    rw [mapPsi_hSub hp, slideHom_smul]
  have hF3e : ∀ s (p : GammaBar), p ∈ GammaBar.HSub →
      ∀ u, psiSlide3 (s, p • u) = p • psiSlide3 (s, u) :=
    fun s p _ u => slideHom_smul oddShift oddShift_inj oddShift_gt (unitInterval.symm s) p u
  have hjoin1 : ∀ u, psiSlide1 (1, u) = psiJoinStage (0, u) := fun u => ext <| by
    rw [psiJoinStage_w]
    change (slideHom posEvShift posEvShift_inj posEvShift_gt 1 (mapPsi u)).w = _
    rw [slideHom_one]; simp
  obtain ⟨F12, h12_0, h12_1, h12_e⟩ := concat_hSub_homotopy psiSlide1 psiJoinStage
    hjoin1 hF1e (fun s _ hp u => psiJoinStage_hSub s hp u)
  have hjoin2 : ∀ u, F12 (1, u) = psiSlide3 (0, u) := fun u => by
    rw [h12_1]; refine ext ?_; rw [psiJoinStage_w]
    change _ = (slideHom oddShift oddShift_inj oddShift_gt (unitInterval.symm 0) u).w
    rw [unitInterval.symm_zero, slideHom_one]; simp
  obtain ⟨F123, h0, h1, he⟩ := concat_hSub_homotopy F12 psiSlide3 hjoin2 h12_e hF3e
  refine ⟨F123, fun u => ?_, fun u => ?_, he⟩
  · rw [h0, h12_0]; exact slideHom_zero posEvShift posEvShift_inj posEvShift_gt (mapPsi u)
  · rw [h1]; change slideHom oddShift oddShift_inj oddShift_gt (unitInterval.symm 1) u = u
    rw [unitInterval.symm_one]; exact slideHom_zero oddShift oddShift_inj oddShift_gt u

end EG

/-! ### Section 3: The free quotient spaces `X = EG / H`, `Y = EG / Π`, domination, and covering -/

def QuotSetoid (K : Subgroup GammaBar) : Setoid EG := MulAction.orbitRel K EG

abbrev XSpace : Type := Quotient (QuotSetoid GammaBar.HSub)
abbrev YSpace : Type := Quotient (QuotSetoid GammaBar.PiSub)

def projX : EG → XSpace := Quotient.mk (QuotSetoid GammaBar.HSub)
def projY : EG → YSpace := Quotient.mk (QuotSetoid GammaBar.PiSub)

lemma continuous_projX : Continuous projX := continuous_quotient_mk'
lemma continuous_projY : Continuous projY := continuous_quotient_mk'

lemma projX_eq_iff {u v : EG} : projX u = projX v ↔ ∃ p ∈ GammaBar.HSub, p • v = u := by
  change Quotient.mk (QuotSetoid GammaBar.HSub) u = Quotient.mk _ v ↔ _
  rw [Quotient.eq]
  exact ⟨fun ⟨⟨p, hp⟩, h⟩ => ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩

lemma projY_eq_iff {u v : EG} : projY u = projY v ↔ ∃ p ∈ GammaBar.PiSub, p • v = u := by
  change Quotient.mk (QuotSetoid GammaBar.PiSub) u = Quotient.mk _ v ↔ _
  rw [Quotient.eq]
  exact ⟨fun ⟨⟨p, hp⟩, h⟩ => ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩

lemma projX_smul_hSub {p : GammaBar} (hp : p ∈ GammaBar.HSub) (u : EG) :
    projX (p • u) = projX u :=
  projX_eq_iff.mpr ⟨p, hp, rfl⟩

lemma isOpenMap_projX : IsOpenMap projX := by
  intro U hU
  rw [isOpen_coinduced]
  have hpre : projX ⁻¹' (projX '' U) = ⋃ p : GammaBar.HSub, (fun u : EG => p.1 • u) '' U := by
    ext u; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, projX_eq_iff]
    constructor
    · rintro ⟨w, hw, p, hp, hpw⟩
      exact ⟨⟨p⁻¹, Subgroup.inv_mem _ hp⟩, w, hw, by rw [← hpw, inv_smul_smul]⟩
    · rintro ⟨⟨p, hp⟩, w, hw, hpw⟩
      exact ⟨w, hw, p⁻¹, Subgroup.inv_mem _ hp, by rw [← hpw, inv_smul_smul]⟩
  change IsOpen (projX ⁻¹' (projX '' U))
  rw [hpre]
  refine isOpen_iUnion fun p => ?_
  have heq : (fun u : EG => p.1 • u) '' U = (fun u : EG => p.1⁻¹ • u) ⁻¹' U := by
    ext u; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨w, hw, h⟩ => by rw [← h, inv_smul_smul]; exact hw,
      fun h => ⟨p.1⁻¹ • u, h, smul_inv_smul _ _⟩⟩
  rw [heq]; exact hU.preimage (continuous_const_smul p.1⁻¹)

/-- Free continuous action of `Gbar = ℤ/4` on `XSpace = EG / H`. -/
def gbarSmulX (g : Gbar) : XSpace → XSpace :=
  Quotient.lift (fun u => projX ((⟨1, Multiplicative.toAdd g⟩ : GammaBar) • u)) fun u v huv => by
    obtain ⟨⟨p, hp⟩, hpu⟩ := huv
    have hpu' : p • v = u := hpu
    change projX _ = projX _
    rw [← hpu']
    have hp0 : p.k = 0 := hp
    set k := Multiplicative.toAdd g
    have hcomm : (⟨1, k⟩ : GammaBar) * p = ⟨Pauli16.alphaPow k p.h, 0⟩ * ⟨1, k⟩ := by
      refine GammaBar.ext ?_ ?_
      · dsimp [GammaBar.mul_def]; rw [one_mul, Pauli16.alphaPow_zero, mul_one]
      · dsimp [GammaBar.mul_def]; rw [hp0, add_zero, zero_add]
    rw [← mul_smul, hcomm, mul_smul]
    exact projX_smul_hSub rfl _

instance : MulAction Gbar XSpace where
  smul := gbarSmulX
  one_smul x := Quotient.inductionOn x fun u => by
    change projX ((1 : GammaBar) • u) = projX u
    rw [one_smul]
  mul_smul g₁ g₂ x := Quotient.inductionOn x fun u => by
    change projX ((⟨1, Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂⟩ : GammaBar) • u) =
      projX ((⟨1, Multiplicative.toAdd g₁⟩ : GammaBar) •
        ((⟨1, Multiplicative.toAdd g₂⟩ : GammaBar) • u))
    rw [← mul_smul]
    have hm : (⟨1, Multiplicative.toAdd g₁⟩ : GammaBar) * ⟨1, Multiplicative.toAdd g₂⟩ =
        ⟨1, Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂⟩ :=
      GammaBar.ext (by dsimp [GammaBar.mul_def]; rw [Pauli16.alphaPow_one_elem, mul_one]) rfl
    rw [hm]

instance : ContinuousConstSMul Gbar XSpace where
  continuous_const_smul _ :=
    continuous_coinduced_dom.mpr (continuous_projX.comp (continuous_const_smul _))

lemma free_Gbar_X : IsFreeAction Gbar XSpace := by
  intro g x hx
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x
  obtain ⟨p, hp, heq⟩ := projX_eq_iff.mp hx
  have hmul : (⟨1, Multiplicative.toAdd g⟩ : GammaBar) = p :=
    eq_of_inv_mul_eq_one (EG.smul_free (by rw [mul_smul, inv_smul_eq_iff]; exact heq))
  have hk : Multiplicative.toAdd g = 0 := (congrArg GammaBar.k hmul).trans hp
  exact Multiplicative.toAdd.injective hk

/-- Free continuous action of `G2 = ℤ/2` on `YSpace = EG / Π`. -/
def g2Lift (g : G2) : GammaBar := ⟨1, Pauli16.lift2 (Multiplicative.toAdd g)⟩

lemma g2SmulY_wd (g : G2) :
    ∀ u v : EG, (QuotSetoid GammaBar.PiSub).r u v → projY (g2Lift g • u) = projY (g2Lift g • v) := by
  intro u v huv
  obtain ⟨⟨p, hp⟩, hpu⟩ := huv
  rw [← hpu]
  set l := g2Lift g
  refine projY_eq_iff.mpr ⟨l * p * l⁻¹, ?_, by simp [mul_smul]⟩
  change mod2Map (l * p * l⁻¹).k = 0
  have hk : (l * p * l⁻¹).k = l.k + p.k + -l.k := rfl
  have hp0 : mod2Map p.k = 0 := hp
  rw [hk, map_add, map_add, map_neg, hp0]; abel

instance : MulAction G2 YSpace where
  smul g := Quotient.lift (fun u => projY (g2Lift g • u)) (g2SmulY_wd g)
  one_smul y := Quotient.inductionOn y fun u => by
    change projY ((1 : GammaBar) • u) = projY u; rw [one_smul]
  mul_smul g₁ g₂ y := Quotient.inductionOn y fun u => by
    change projY (g2Lift (g₁ * g₂) • u) = projY (g2Lift g₁ • (g2Lift g₂ • u))
    rw [← mul_smul]
    refine projY_eq_iff.mpr ⟨g2Lift (g₁ * g₂) * (g2Lift g₁ * g2Lift g₂)⁻¹, ?_, ?_⟩
    · change mod2Map (g2Lift (g₁ * g₂) * (g2Lift g₁ * g2Lift g₂)⁻¹).k = 0
      rcases zmod2_cases (Multiplicative.toAdd g₁) with h₁ | h₁ <;>
        rcases zmod2_cases (Multiplicative.toAdd g₂) with h₂ | h₂ <;>
        (have hg₁ : g₁ = Multiplicative.ofAdd _ := Multiplicative.toAdd.injective h₁
         have hg₂ : g₂ = Multiplicative.ofAdd _ := Multiplicative.toAdd.injective h₂
         subst hg₁; subst hg₂; rfl)
    · simp [mul_smul]

instance : ContinuousConstSMul G2 YSpace where
  continuous_const_smul _ :=
    continuous_coinduced_dom.mpr (continuous_projY.comp (continuous_const_smul _))

lemma free_G2_Y : IsFreeAction G2 YSpace := by
  intro g y hy
  obtain ⟨u, rfl⟩ := Quotient.exists_rep y
  obtain ⟨p, hp, heq⟩ := projY_eq_iff.mp hy
  have hmul : g2Lift g = p :=
    eq_of_inv_mul_eq_one (EG.smul_free (by rw [mul_smul, inv_smul_eq_iff]; exact heq))
  have hm : mod2Map (Pauli16.lift2 (Multiplicative.toAdd g)) = 0 := by
    change mod2Map (g2Lift g).k = 0; rw [hmul]; exact hp
  rcases zmod2_cases (Multiplicative.toAdd g) with ha | ha
  · exact Multiplicative.toAdd.injective ha
  · exfalso; rw [ha] at hm; exact zmod2_ne (by change (1 : ℕ) ≠ 0; omega) hm

/-- The `fHom`-equivariant covering projection `uMap : C(XSpace, YSpace)`. -/
def uMap : C(XSpace, YSpace) where
  toFun := Quotient.lift projY fun _ _ huv => by
    obtain ⟨⟨p, hp⟩, h⟩ := huv
    exact projY_eq_iff.mpr ⟨p, GammaBar.HSub_le_PiSub hp, h⟩
  continuous_toFun := continuous_coinduced_dom.mpr continuous_projY

lemma uMap_equivariant (g : Gbar) (x : XSpace) : uMap (g • x) = fHom g • uMap x := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x
  change projY ((⟨1, Multiplicative.toAdd g⟩ : GammaBar) • u) = projY (g2Lift (fHom g) • u)
  refine projY_eq_iff.mpr ⟨⟨1, Multiplicative.toAdd g⟩ * (g2Lift (fHom g))⁻¹, ?_, by simp [mul_smul]⟩
  change mod2Map ((⟨1, Multiplicative.toAdd g⟩ : GammaBar) * (g2Lift (fHom g))⁻¹).k = 0
  rcases zmod4_cases (Multiplicative.toAdd g) with hk | hk | hk | hk <;>
    (have hg : g = Multiplicative.ofAdd _ := Multiplicative.toAdd.injective hk
     subst hg; rfl)

/-- The non-equivariant homotopy retraction `dMap : C(YSpace, XSpace)`. -/
def dMap : C(YSpace, XSpace) where
  toFun := Quotient.lift (fun u => projX (EG.mapPsi u)) fun _ v huv => by
    obtain ⟨⟨p, hp⟩, h⟩ := huv
    have h' : p • v = _ := h
    rw [← h', EG.mapPsi_piSub hp]
    exact projX_smul_hSub rfl _
  continuous_toFun := continuous_coinduced_dom.mpr (continuous_projX.comp EG.continuous_mapPsi)

lemma dMap_comp_uMap_homotopic :
    (dMap.comp uMap).Homotopic (ContinuousMap.id XSpace) := by
  obtain ⟨F, hF0, hF1, hFe⟩ := EG.exists_hSub_homotopy_mapPsi
  let Hfun : unitInterval × XSpace → XSpace := fun q =>
    Quotient.lift (fun u => projX (F (q.1, u)))
      (fun _ v huv => by
        obtain ⟨⟨p, hp⟩, h⟩ := huv
        have h' : p • v = _ := h
        rw [← h', hFe q.1 p hp]; exact projX_smul_hSub hp _) q.2
  have hopen : IsOpenMap (fun q : unitInterval × EG => (q.1, projX q.2)) :=
    IsOpenMap.id.prodMap isOpenMap_projX
  have hqmap : Topology.IsQuotientMap (fun q : unitInterval × EG => (q.1, projX q.2)) :=
    hopen.isQuotientMap
      (continuous_fst.prodMk (continuous_projX.comp continuous_snd))
      (fun ⟨s, x⟩ => by obtain ⟨u, rfl⟩ := Quotient.exists_rep x; exact ⟨(s, u), rfl⟩)
  have hcont : Continuous Hfun :=
    hqmap.continuous_iff.mpr (continuous_projX.comp F.continuous)
  exact ⟨{ toFun := Hfun
           continuous_toFun := hcont
           map_zero_left := fun x => Quotient.inductionOn x fun u => by
             change projX (F (0, u)) = projX (EG.mapPsi u); rw [hF0]
           map_one_left := fun x => Quotient.inductionOn x fun u => by
             change projX (F (1, u)) = projX u; rw [hF1] }⟩

/-- `projX : EG → XSpace` is an evenly covered covering map with discrete fiber `HSub`. -/
lemma isCoveringMap_projX : IsCoveringMap projX := by
  let _ : TopologicalSpace GammaBar.HSub := ⊥
  have _ : DiscreteTopology GammaBar.HSub := ⟨rfl⟩
  intro x
  obtain ⟨u₀, rfl⟩ := Quotient.exists_rep x
  obtain ⟨ε, hε, hsep⟩ := EG.orbit_separated u₀
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let B : Set EG := Metric.ball u₀ r
  let U : Set XSpace := projX '' B
  have hU_open : IsOpen U := isOpenMap_projX B Metric.isOpen_ball
  have hdisj : ∀ (p₁ p₂ : GammaBar.HSub) (z : EG),
      z ∈ Metric.ball (p₁.1 • u₀) r → z ∈ Metric.ball (p₂.1 • u₀) r → p₁ = p₂ := by
    intro p₁ p₂ z hz₁ hz₂
    by_contra hne
    have hg : p₁.1⁻¹ * p₂.1 ≠ 1 := fun e =>
      hne (Subtype.ext (inv_mul_eq_one.mp e))
    have hlt : dist u₀ ((p₁.1⁻¹ * p₂.1) • u₀) < ε := by
      rw [← EG.dist_smul p₁.1, mul_smul, smul_inv_smul]
      calc dist (p₁.1 • u₀) (p₂.1 • u₀)
          ≤ dist (p₁.1 • u₀) z + dist z (p₂.1 • u₀) := dist_triangle _ _ _
        _ < r + r := add_lt_add (by rwa [dist_comm]) hz₂
        _ = ε := add_halves ε
    linarith [hsep _ hg]
  have hpre : projX ⁻¹' U = ⋃ p : GammaBar.HSub, Metric.ball (p.1 • u₀) r := by
    ext z; simp only [U, B, Set.mem_preimage, Set.mem_image, Set.mem_iUnion,
      Metric.mem_ball, projX_eq_iff]
    constructor
    · rintro ⟨v, hv, p, hp, hzv⟩
      refine ⟨⟨p⁻¹, Subgroup.inv_mem _ hp⟩, ?_⟩
      change dist z (p⁻¹ • u₀) < r
      rw [← EG.dist_smul p, hzv, smul_inv_smul]; exact hv
    · rintro ⟨⟨p, hp⟩, hz⟩
      change dist z (p • u₀) < r at hz
      refine ⟨p⁻¹ • z, ?_, p⁻¹, Subgroup.inv_mem _ hp, rfl⟩
      rwa [← EG.dist_smul p, smul_inv_smul]
  classical
  have hmem_sheet : ∀ z ∈ projX ⁻¹' U, ∃ p : GammaBar.HSub, z ∈ Metric.ball (p.1 • u₀) r :=
    fun z hz => Set.mem_iUnion.mp (hpre ▸ hz)
  let sheet : EG → GammaBar.HSub := fun z =>
    if hz : z ∈ projX ⁻¹' U then Classical.choose (hmem_sheet z hz) else 1
  have hsheet_eq : ∀ (p : GammaBar.HSub) {z : EG},
      z ∈ Metric.ball (p.1 • u₀) r → sheet z = p := by
    intro p z hz
    have hmem : z ∈ projX ⁻¹' U := hpre ▸ Set.mem_iUnion.mpr ⟨p, hz⟩
    dsimp only [sheet]; rw [dif_pos hmem]
    exact hdisj _ p z (Classical.choose_spec (hmem_sheet z hmem)) hz
  have hinv_wd : ∀ (v₁ v₂ : EG),
      v₁ ∈ B → v₂ ∈ B → projX v₁ = projX v₂ → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂ heq
    obtain ⟨q, hq, hqv⟩ := projX_eq_iff.mp heq
    rw [← hqv] at hv₁ ⊢
    have hb1 : q • v₂ ∈ Metric.ball ((⟨q, hq⟩ : GammaBar.HSub).1 • u₀) r := by
      change dist (q • v₂) (q • u₀) < r; rw [EG.dist_smul]; exact hv₂
    have hb2 : q • v₂ ∈ Metric.ball ((1 : GammaBar.HSub).1 • u₀) r := by
      change dist (q • v₂) ((1 : GammaBar) • u₀) < r; rw [one_smul]; exact hv₁
    have h1 : (⟨q, hq⟩ : GammaBar.HSub) = 1 := hdisj ⟨q, hq⟩ 1 (q • v₂) hb1 hb2
    have hq1 : q = 1 := congrArg Subtype.val h1
    rw [hq1, one_smul]
  let invPt : XSpace → EG := fun y =>
    if hy : y ∈ U then Classical.choose hy else u₀
  have hinvPt_eq : ∀ {v : EG}, v ∈ B → invPt (projX v) = v := by
    intro v hv
    have hy : projX v ∈ U := ⟨v, hv, rfl⟩
    dsimp only [invPt]; rw [dif_pos hy]
    obtain ⟨hB, hpr⟩ := Classical.choose_spec hy
    exact hinv_wd _ v hB hv hpr
  let Hhomeo : (projX ⁻¹' U) ≃ₜ U × GammaBar.HSub :=
    { toFun := fun z => (⟨projX z.1, z.2⟩, sheet z.1)
      invFun := fun q => ⟨q.2.1 • invPt q.1.1, by
        obtain ⟨v, hv, hvy⟩ := q.1.2
        change projX (q.2.1 • invPt q.1.1) ∈ U
        rw [← hvy, hinvPt_eq hv, projX_smul_hSub q.2.2]
        exact ⟨v, hv, rfl⟩⟩
      left_inv := fun ⟨z, hz⟩ => Subtype.ext <| by
        dsimp only
        obtain ⟨p, hp⟩ := hmem_sheet z hz
        rw [hsheet_eq p hp]
        have hv : p.1⁻¹ • z ∈ B := by
          change dist (p.1⁻¹ • z) u₀ < r
          rwa [← EG.dist_smul p.1, smul_inv_smul]
        have hpr : projX z = projX (p.1⁻¹ • z) :=
          (projX_smul_hSub (Subgroup.inv_mem _ p.2) z).symm
        rw [hpr, hinvPt_eq hv, smul_inv_smul]
      right_inv := fun ⟨⟨y, hy⟩, p⟩ => by
        obtain ⟨v, hv, rfl⟩ := hy
        have hball : p.1 • v ∈ Metric.ball (p.1 • u₀) r := by
          change dist (p.1 • v) (p.1 • u₀) < r; rw [EG.dist_smul]; exact hv
        refine Prod.ext (Subtype.ext ?_) ?_
        · dsimp only; rw [hinvPt_eq hv]; exact projX_smul_hSub p.2 v
        · dsimp only; rw [hinvPt_eq hv]; exact hsheet_eq p hball
      continuous_toFun := by
        refine (Continuous.subtype_mk (continuous_projX.comp continuous_subtype_val) _).prodMk ?_
        rw [continuous_iff_continuousAt]
        rintro ⟨z, hz⟩
        obtain ⟨p, hp⟩ := hmem_sheet z hz
        have hmem : (Subtype.val ⁻¹' Metric.ball (p.1 • u₀) r : Set (projX ⁻¹' U)) ∈
            nhds ⟨z, hz⟩ :=
          (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds hp
        exact continuousAt_const.congr_of_eventuallyEq
          (Filter.eventually_of_mem hmem fun w hw => hsheet_eq p hw)
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        rintro ⟨⟨y, hy⟩, p⟩ W hW
        obtain ⟨v, hv, rfl⟩ := hy
        have hW' : (Subtype.val '' W : Set EG) ∈ nhds (p.1 • v) := by
          have ho : IsOpen (projX ⁻¹' U) := hU_open.preimage continuous_projX
          obtain ⟨O, hsub, hO, hmem⟩ := mem_nhds_iff.mp hW
          have hmem' : (⟨p.1 • invPt (projX v), _⟩ : projX ⁻¹' U) ∈ O := hmem
          refine Filter.mem_of_superset
            ((ho.isOpenMap_subtype_val O hO).mem_nhds ⟨_, hmem', by dsimp; rw [hinvPt_eq hv]⟩)
            (Set.image_mono hsub)
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hW'
        let V : Set EG := B ∩ Metric.ball v δ
        have hV_open : IsOpen V := Metric.isOpen_ball.inter Metric.isOpen_ball
        have hvV : v ∈ V := ⟨hv, Metric.mem_ball_self hδ⟩
        have hopenU : IsOpen ((Subtype.val ⁻¹' (projX '' V) : Set U) ×ˢ ({p} : Set GammaBar.HSub)) :=
          ((isOpenMap_projX V hV_open).preimage continuous_subtype_val).prod (isOpen_discrete {p})
        rw [Filter.mem_map]
        refine Filter.mem_of_superset
          (hopenU.mem_nhds (x := (⟨projX v, ⟨v, hv, rfl⟩⟩, p))
            ⟨⟨v, hvV, rfl⟩, Set.mem_singleton p⟩) ?_
        rintro ⟨⟨y', hy'⟩, p'⟩ ⟨⟨w, ⟨hwB, hwδ⟩, hwy'⟩, hp'⟩
        have hpeq : p' = p := Set.mem_singleton_iff.mp hp'
        rw [hpeq]
        dsimp only at hwy'
        have hball : p.1 • w ∈ Metric.ball (p.1 • v) δ := by
          change dist (p.1 • w) (p.1 • v) < δ; rw [EG.dist_smul]; exact hwδ
        obtain ⟨⟨z', hz'⟩, hzW, hzeq⟩ := hsub hball
        dsimp only at hzeq
        rw [Set.mem_preimage]
        convert hzW using 1
        exact Subtype.ext (by dsimp; rw [← hwy', hinvPt_eq hwB, hzeq]) }
  have hev : IsEvenlyCovered projX (projX u₀) GammaBar.HSub :=
    ⟨⟨rfl⟩, U, ⟨u₀, Metric.mem_ball_self hr, rfl⟩, hU_open,
      hU_open.preimage continuous_projX, Hhomeo, fun _ => rfl⟩
  exact ⟨hev.discreteTopology_fiber, U, ⟨u₀, Metric.mem_ball_self hr, rfl⟩, hU_open,
    hU_open.preimage continuous_projX,
    Hhomeo.trans ((Homeomorph.refl U).prodCongr hev.fiberHomeomorph), fun _ => rfl⟩

def x0 : XSpace := projX EG.basePt

/-- Two loops in `XSpace` at `x0` are path-homotopic iff their lifts starting at `basePt` have the
same endpoint in `EG`. -/
lemma loop_homotopic_iff_lift_end {p₁ p₂ : Path x0 x0}
    {l₁ l₂ : C(unitInterval, EG)}
    (hl₁ : ∀ t, projX (l₁ t) = p₁ t) (hl₂ : ∀ t, projX (l₂ t) = p₂ t)
    (h0₁ : l₁ 0 = EG.basePt) (h0₂ : l₂ 0 = EG.basePt) :
    p₁.Homotopic p₂ ↔ l₁ 1 = l₂ 1 := by
  constructor
  · intro hhom
    have h0a : p₁.toContinuousMap 0 = projX EG.basePt := p₁.source
    have h0b : p₂.toContinuousMap 0 = projX EG.basePt := p₂.source
    have he1 : l₁ = isCoveringMap_projX.liftPath p₁.toContinuousMap EG.basePt h0a :=
      (isCoveringMap_projX.eq_liftPath_iff' h0a).mpr ⟨funext hl₁, h0₁⟩
    have he2 : l₂ = isCoveringMap_projX.liftPath p₂.toContinuousMap EG.basePt h0b :=
      (isCoveringMap_projX.eq_liftPath_iff' h0b).mpr ⟨funext hl₂, h0₂⟩
    rw [he1, he2]
    exact isCoveringMap_projX.liftPath_apply_one_eq_of_homotopicRel hhom EG.basePt h0a h0b
  · intro hend
    let q₁ : Path EG.basePt (l₁ 1) := ⟨l₁, h0₁, rfl⟩
    let q₂ : Path EG.basePt (l₁ 1) := ⟨l₂, h0₂, hend.symm⟩
    have htarg : projX (l₁ 1) = x0 := (hl₁ 1).trans p₁.target
    have hhom : ((q₁.map continuous_projX).cast rfl htarg.symm).Homotopic
        ((q₂.map continuous_projX).cast rfl htarg.symm) := by
      obtain ⟨H⟩ := (EG.path_homotopic_all q₁ q₂).map ⟨projX, continuous_projX⟩
      exact ⟨{ toFun := H.toFun
               continuous_toFun := H.continuous
               map_zero_left := H.map_zero_left
               map_one_left := H.map_one_left
               prop' := H.prop' }⟩
    have he1 : (q₁.map continuous_projX).cast rfl htarg.symm = p₁ := Path.ext (funext hl₁)
    have he2 : (q₂.map continuous_projX).cast rfl htarg.symm = p₂ := Path.ext (funext hl₂)
    rwa [he1, he2] at hhom

/-! ### Section 4: Path-algebra refutation of any equivariant homotopy equivalence `X → Y'` -/

/-- Change-of-basepoint conjugation along a free homotopy between continuous maps. -/
lemma free_homotopy_loop_conj {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f g : C(A, B)} (H : ContinuousMap.Homotopy f g) {a : A} (p : Path a a) :
    let tr : Path (f a) (g a) :=
      { toFun := fun s => H (s, a)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := H.map_zero_left a
        target' := H.map_one_left a }
    ((tr.symm.trans (p.map f.continuous)).trans tr).Homotopic (p.map g.continuous) := by
  intro tr
  let tail : ∀ s : unitInterval, Path (H (s, a)) (g a) := fun s =>
    { toFun := fun t => H (⟨(1 - (t : ℝ)) * (s : ℝ) + (t : ℝ),
        ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) s.2.1) t.2.1,
         by nlinarith [t.2.1, t.2.2, s.2.2]⟩⟩, a)
      continuous_toFun := H.continuous.comp
        ((Continuous.subtype_mk
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            continuous_subtype_val) _).prodMk continuous_const)
      source' := by
        have h0 : (⟨(1 - ((0 : unitInterval) : ℝ)) * (s : ℝ) + ((0 : unitInterval) : ℝ),
            ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr (0 : unitInterval).2.2) s.2.1)
               (0 : unitInterval).2.1,
             by nlinarith [(0 : unitInterval).2.1, (0 : unitInterval).2.2, s.2.2]⟩⟩ :
            unitInterval) = s := Subtype.ext (by change (1 - 0) * (s : ℝ) + 0 = s; ring)
        rw [h0]
      target' := by
        have h1 : (⟨(1 - ((1 : unitInterval) : ℝ)) * (s : ℝ) + ((1 : unitInterval) : ℝ),
            ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr (1 : unitInterval).2.2) s.2.1)
               (1 : unitInterval).2.1,
             by nlinarith [(1 : unitInterval).2.1, (1 : unitInterval).2.2, s.2.2]⟩⟩ :
            unitInterval) = 1 := Subtype.ext (by change (1 - 1) * (s : ℝ) + 1 = 1; ring)
        rw [h1]; exact H.map_one_left a }
  let mid : ∀ s : unitInterval, Path (H (s, a)) (H (s, a)) := fun s =>
    { toFun := fun t => H (s, p t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk p.continuous)
      source' := by rw [p.source]
      target' := by rw [p.target] }
  let fam : unitInterval → Path (g a) (g a) := fun s => ((tail s).symm.trans (mid s)).trans (tail s)
  have htail_cont : Continuous (fun q : unitInterval × unitInterval => tail q.1 q.2) :=
    H.continuous.comp
      ((Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
          (continuous_subtype_val.comp continuous_fst)).add
          (continuous_subtype_val.comp continuous_snd)) _).prodMk continuous_const)
  have htail_symm_cont :
      Continuous (fun q : unitInterval × unitInterval => (tail q.1).symm q.2) :=
    htail_cont.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  have hmid_cont : Continuous (fun q : unitInterval × unitInterval => mid q.1 q.2) :=
    H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))
  have h01 : (fam 0).Homotopic (fam 1) :=
    ⟨{ toFun := fun q => fam q.1 q.2
       continuous_toFun :=
         EG.continuous_param_trans (fun s => (tail s).symm.trans (mid s)) tail
           (EG.continuous_param_trans (fun s => (tail s).symm) mid htail_symm_cont hmid_cont)
           htail_cont
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl
       prop' := fun s t ht => by
         rcases ht with rfl | rfl
         · exact ((fam s).source).trans (fam 0).source.symm
         · exact ((fam s).target).trans (fam 0).target.symm }⟩
  have hf0 : fam 0 = (tr.symm.trans (p.map f.continuous)).trans tr := by
    have ht0 : (tail 0).cast (H.map_zero_left a).symm rfl = tr := by
      ext u
      change H (⟨(1 - (u : ℝ)) * 0 + (u : ℝ), _⟩, a) = H (u, a)
      congr 2; exact Subtype.ext (by ring)
    rw [← ht0]
    ext t; simp only [fam, Path.trans_apply, Path.symm_apply, Path.cast_coe]
    split_ifs with h1 h2
    · rfl
    · exact H.map_zero_left _
    · rfl
  have hf1 : fam 1 = ((Path.refl (g a)).trans (p.map g.continuous)).trans (Path.refl (g a)) := by
    have ht1 : ∀ u : unitInterval, tail 1 u = g a := fun u => by
      change H (⟨(1 - (u : ℝ)) * 1 + (u : ℝ), _⟩, a) = g a
      have h1 : (⟨(1 - (u : ℝ)) * 1 + (u : ℝ),
          ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) (1 : unitInterval).2.1) u.2.1,
           by nlinarith [u.2.1, u.2.2, (1 : unitInterval).2.2]⟩⟩ :
          unitInterval) = 1 := Subtype.ext (by change (1 - (u : ℝ)) * 1 + (u : ℝ) = 1; ring)
      rw [h1]; exact H.map_one_left a
    ext t; simp only [fam, Path.trans_apply, Path.symm_apply, Path.refl_apply]
    split_ifs
    · exact ht1 _
    · exact H.map_one_left _
    · exact ht1 _
  rw [hf0, hf1] at h01
  exact h01.trans ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _))

/-- A homotopy equivalence `(u', d')` induces a bijection `π₁(A, a) → π₁(B, u' a)`. -/
lemma pi1_bijective_of_homotopyEquiv {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (u' : C(A, B)) (d' : C(B, A))
    (hdu : (d'.comp u').Homotopic (ContinuousMap.id A))
    (hud : (u'.comp d').Homotopic (ContinuousMap.id B)) (a : A) :
    Function.Bijective
      (Quotient.lift (s := Path.Homotopic.setoid a a)
        (fun p : Path a a => (Quotient.mk (Path.Homotopic.setoid (u' a) (u' a))
          (p.map u'.continuous) : Path.Homotopic.Quotient (u' a) (u' a)))
        fun _ _ h => Quotient.sound (Path.Homotopic.map h u')) := by
  let QA := Path.Homotopic.Quotient a a
  let QB := Path.Homotopic.Quotient (u' a) (u' a)
  let uStar : QA → QB :=
    Quotient.lift (s := Path.Homotopic.setoid a a)
      (fun p : Path a a => Quotient.mk (Path.Homotopic.setoid (u' a) (u' a)) (p.map u'.continuous))
      fun _ _ h => Quotient.sound (Path.Homotopic.map h u')
  have hmul : ∀ α β : QA, uStar (α.trans β) = (uStar α).trans (uStar β) := by
    intro α β
    obtain ⟨p, rfl⟩ := Quotient.exists_rep α
    obtain ⟨q, rfl⟩ := Quotient.exists_rep β
    exact congrArg (Quotient.mk _) (Path.map_trans p q u'.continuous)
  have hsymm : ∀ α : QA, uStar α.symm = (uStar α).symm := by
    intro α; obtain ⟨p, rfl⟩ := Quotient.exists_rep α
    exact congrArg (Quotient.mk _) (Path.map_symm p u'.continuous)
  have hcancel_conj : ∀ {z₁ z₂ : B}
      (pc : Path z₁ z₂) (px : Path z₂ z₂),
      (((pc.symm.trans (pc.trans px)).trans pc.symm).trans pc).Homotopic px := by
    intro z₁ z₂ pc px
    exact ((Path.Homotopic.trans_assoc (pc.symm.trans (pc.trans px)) pc.symm pc).trans
      ((Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.symm_trans pc)).trans
        (Path.Homotopic.trans_refl _))).trans
      (((Path.Homotopic.trans_assoc pc.symm pc px).symm.trans
        (Path.Homotopic.hcomp (Path.Homotopic.symm_trans pc) (Path.Homotopic.refl _))).trans
        (Path.Homotopic.refl_trans _))
  obtain ⟨H₁⟩ := hdu
  obtain ⟨H₂⟩ := hud
  let tr₁ : Path (d' (u' a)) a :=
    ⟨⟨fun s => H₁ (s, a), H₁.continuous.comp (continuous_id.prodMk continuous_const)⟩,
     H₁.map_zero_left a, H₁.map_one_left a⟩
  let tr₂ : Path (u' (d' (u' a))) (u' a) :=
    ⟨⟨fun s => H₂ (s, u' a), H₂.continuous.comp (continuous_id.prodMk continuous_const)⟩,
     H₂.map_zero_left (u' a), H₂.map_one_left (u' a)⟩
  refine ⟨?_, ?_⟩
  · intro α β hαβ
    obtain ⟨p, rfl⟩ := Quotient.exists_rep α
    obtain ⟨q, rfl⟩ := Quotient.exists_rep β
    have hpq : (p.map u'.continuous).Homotopic (q.map u'.continuous) := Quotient.exact hαβ
    have hd : (p.map (d'.comp u').continuous).Homotopic (q.map (d'.comp u').continuous) := by
      simpa [Path.map_map] using hpq.map d'
    have hp := free_homotopy_loop_conj H₁ p
    have hq := free_homotopy_loop_conj H₁ q
    exact Quotient.sound <|
      hp.symm.trans
        ((Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl tr₁.symm) hd)
          (Path.Homotopic.refl tr₁)).trans hq)
  · intro γ
    let conjMap : Path (u' a) (u' a) → Path a a := fun q =>
      (tr₁.symm.trans (q.map d'.continuous)).trans tr₁
    let δ : Path (u' a) (u' a) := (tr₁.map u'.continuous).symm.trans tr₂
    have hconj : ∀ q : Path (u' a) (u' a),
        uStar (Quotient.mk _ (conjMap q)) =
          Quotient.mk _ ((δ.trans q).trans δ.symm) := by
      intro q
      have hq2 := free_homotopy_loop_conj H₂ q
      have hmap : (conjMap q).map u'.continuous =
          ((tr₁.map u'.continuous).symm.trans (q.map (u'.comp d').continuous)).trans
            (tr₁.map u'.continuous) := by
        simp [conjMap, Path.map_trans, Path.map_symm, Path.map_map]
      apply Quotient.sound
      rw [hmap]
      let a₁ := tr₁.map u'.continuous
      have hmid : (q.map (u'.comp d').continuous).Homotopic ((tr₂.trans q).trans tr₂.symm) := by
        let r := q.map (u'.comp d').continuous
        have hstep1 : r.Homotopic ((tr₂.trans tr₂.symm).trans (r.trans (tr₂.trans tr₂.symm))) :=
          ((Path.Homotopic.refl_trans r).symm.trans
            (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_refl r).symm)).trans
            (Path.Homotopic.hcomp (Path.Homotopic.trans_symm tr₂).symm
              (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_symm tr₂).symm))
        have hstep2 : ((tr₂.trans tr₂.symm).trans (r.trans (tr₂.trans tr₂.symm))).Homotopic
            ((tr₂.trans ((tr₂.symm.trans r).trans tr₂)).trans tr₂.symm) := by
          have hA := Path.Homotopic.trans_assoc tr₂ tr₂.symm (r.trans (tr₂.trans tr₂.symm))
          have hB := (Path.Homotopic.trans_assoc r tr₂ tr₂.symm).symm
          have hC := (Path.Homotopic.trans_assoc tr₂.symm (r.trans tr₂) tr₂.symm).symm
          have hD := (Path.Homotopic.trans_assoc tr₂.symm r tr₂).symm
          have hE := (Path.Homotopic.trans_assoc tr₂
            ((tr₂.symm.trans r).trans tr₂) tr₂.symm).symm
          exact hA.trans ((Path.Homotopic.hcomp (Path.Homotopic.refl tr₂)
            ((Path.Homotopic.hcomp (Path.Homotopic.refl tr₂.symm) hB).trans
              (hC.trans (Path.Homotopic.hcomp hD (Path.Homotopic.refl tr₂.symm))))).trans hE)
        exact (hstep1.trans hstep2).trans
          (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl tr₂) hq2)
            (Path.Homotopic.refl tr₂.symm))
      have hds : δ.symm = tr₂.symm.trans a₁ := by
        ext t; simp only [δ, a₁, Path.trans_symm, Path.symm_symm]
      rw [hds]
      exact (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _) hmid)
        (Path.Homotopic.refl _)).trans
        ((Path.Homotopic.hcomp (Path.Homotopic.trans_assoc a₁.symm (tr₂.trans q) tr₂.symm).symm
          (Path.Homotopic.refl a₁)).trans
          ((Path.Homotopic.trans_assoc (a₁.symm.trans (tr₂.trans q)) tr₂.symm a₁).trans
            (Path.Homotopic.hcomp (Path.Homotopic.trans_assoc a₁.symm tr₂ q).symm
              (Path.Homotopic.refl _))))
    obtain ⟨q, rfl⟩ := Quotient.exists_rep γ
    have hconj_q := hconj q
    have hconj_d := hconj δ
    let p₁ : QA := Quotient.mk _ (conjMap q)
    let p₀ : QA := Quotient.mk _ (conjMap δ)
    have hp₀ : uStar p₀ = Quotient.mk _ δ := by
      rw [hconj_d]
      exact Quotient.sound
        ((Path.Homotopic.trans_assoc δ δ δ.symm).trans
          ((Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_symm δ)).trans
            (Path.Homotopic.trans_refl _)))
    refine ⟨Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.trans p₀.symm p₁) p₀, ?_⟩
    change uStar ((p₀.symm.trans p₁).trans p₀) = Quotient.mk _ q
    rw [hmul, hmul, hsymm, hp₀, hconj_q]
    exact Quotient.sound
      ((Path.Homotopic.hcomp (Path.Homotopic.trans_assoc δ.symm (δ.trans q) δ.symm).symm
        (Path.Homotopic.refl δ)).trans (hcancel_conj δ q))

def loopLift (u : Pauli16) : Path EG.basePt ((⟨u, 0⟩ : GammaBar) • EG.basePt) :=
  EG.pathFromBase ((⟨u, 0⟩ : GammaBar) • EG.basePt)

def loopX (u : Pauli16) : Path x0 x0 :=
  { toFun := fun t => projX (loopLift u t)
    continuous_toFun := continuous_projX.comp (loopLift u).continuous
    source' := by rw [(loopLift u).source]; rfl
    target' := by rw [(loopLift u).target]; exact projX_smul_hSub rfl EG.basePt }

lemma loopX_homotopic_iff {u v : Pauli16} : (loopX u).Homotopic (loopX v) ↔ u = v := by
  rw [loop_homotopic_iff_lift_end (l₁ := (loopLift u).toContinuousMap)
    (l₂ := (loopLift v).toContinuousMap) (fun _ => rfl) (fun _ => rfl)
    (loopLift u).source (loopLift v).source]
  change (loopLift u 1 = loopLift v 1) ↔ u = v
  rw [(loopLift u).target, (loopLift v).target]
  constructor
  · intro h
    have hg : (⟨u, 0⟩ : GammaBar) = ⟨v, 0⟩ :=
      eq_of_inv_mul_eq_one (EG.smul_free (by rw [mul_smul, inv_smul_eq_iff]; exact h.symm))
    exact congrArg GammaBar.h hg
  · rintro rfl; rfl

lemma loopX_mul (u v : Pauli16) : (loopX (u * v)).Homotopic ((loopX u).trans (loopX v)) := by
  let second : Path ((⟨u, 0⟩ : GammaBar) • EG.basePt) ((⟨u * v, 0⟩ : GammaBar) • EG.basePt) :=
    { toFun := fun t => (⟨u, 0⟩ : GammaBar) • loopLift v t
      continuous_toFun := (continuous_const_smul _).comp (loopLift v).continuous
      source' := by rw [(loopLift v).source]
      target' := by
        rw [(loopLift v).target, ← mul_smul]
        have hm : (⟨u, 0⟩ : GammaBar) * ⟨v, 0⟩ = ⟨u * v, 0⟩ :=
          GammaBar.ext (by dsimp [GammaBar.mul_def]; rw [Pauli16.alphaPow_zero]) (add_zero 0)
        rw [hm] }
  let comb := (loopLift u).trans second
  refine (loop_homotopic_iff_lift_end (l₁ := (loopLift (u * v)).toContinuousMap)
    (l₂ := comb.toContinuousMap) (fun _ => rfl) ?_ (loopLift (u * v)).source comb.source).mpr ?_
  · intro t
    change projX (comb t) = ((loopX u).trans (loopX v)) t
    dsimp [comb, Path.trans]
    split_ifs
    · rfl
    · exact projX_smul_hSub rfl _
  · change loopLift (u * v) 1 = comb 1
    rw [(loopLift (u * v)).target, comb.target]

lemma loopX_one : (loopX 1).Homotopic (Path.refl x0) := by
  refine (loop_homotopic_iff_lift_end (l₁ := (loopLift 1).toContinuousMap)
    (l₂ := ContinuousMap.const unitInterval EG.basePt)
    (fun _ => rfl) (fun _ => rfl) (loopLift 1).source rfl).mpr ?_
  change loopLift 1 1 = EG.basePt
  rw [(loopLift 1).target]; exact one_smul GammaBar EG.basePt

lemma loopX_inv (u : Pauli16) : (loopX u⁻¹).Homotopic (loopX u).symm := by
  have h : ((loopX u⁻¹).trans (loopX u)).Homotopic (Path.refl x0) :=
    (loopX_mul u⁻¹ u).symm.trans (by rw [inv_mul_cancel]; exact loopX_one)
  exact ((Path.Homotopic.trans_refl (loopX u⁻¹)).symm.trans
    (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_symm (loopX u)).symm)).trans
    (((Path.Homotopic.trans_assoc (loopX u⁻¹) (loopX u) (loopX u).symm).symm.trans
      (Path.Homotopic.hcomp h (Path.Homotopic.refl _))).trans
      (Path.Homotopic.refl_trans _))

lemma loopX_surjective (p : Path x0 x0) : ∃ u : Pauli16, p.Homotopic (loopX u) := by
  have h0p : p.toContinuousMap 0 = projX EG.basePt := p.source
  let lp : C(unitInterval, EG) := isCoveringMap_projX.liftPath p.toContinuousMap EG.basePt h0p
  have hproj : ∀ t, projX (lp t) = p t :=
    congrFun (isCoveringMap_projX.liftPath_lifts p.toContinuousMap EG.basePt h0p)
  have h0 : lp 0 = EG.basePt := isCoveringMap_projX.liftPath_zero p.toContinuousMap EG.basePt h0p
  have hend : projX (lp 1) = projX EG.basePt := (hproj 1).trans p.target
  obtain ⟨g, hg, hsmul⟩ := projX_eq_iff.mp hend
  have hgeq : g = ⟨g.h, 0⟩ := GammaBar.ext rfl hg
  refine ⟨g.h, (loop_homotopic_iff_lift_end (l₁ := lp) (l₂ := (loopLift g.h).toContinuousMap)
    hproj (fun _ => rfl) h0 (loopLift g.h).source).mpr ?_⟩
  change lp 1 = loopLift g.h 1
  rw [(loopLift g.h).target, ← hgeq, hsmul]

def tBar : Gbar := Multiplicative.ofAdd 1
def tGamma : GammaBar := ⟨1, 1⟩

def gamLift : Path EG.basePt (tGamma • EG.basePt) := EG.pathFromBase (tGamma • EG.basePt)

def smulPath {A : Type*} [TopologicalSpace A] {K : Type*} [Group K] [MulAction K A]
    [ContinuousConstSMul K A] (k : K) {a b : A} (p : Path a b) : Path (k • a) (k • b) :=
  p.map (continuous_const_smul k)

def gamX : Path x0 (tBar • x0) :=
  { toFun := fun t => projX (gamLift t)
    continuous_toFun := continuous_projX.comp gamLift.continuous
    source' := by rw [gamLift.source]; rfl
    target' := by rw [gamLift.target]; rfl }

/-- Four-fold twisted concatenation of `gamX` is nullhomotopic in `XSpace`. -/
lemma gamX_four_null :
    let g1 : Path (tBar • x0) ((tBar * tBar) • x0) :=
      (smulPath tBar gamX).cast rfl (mul_smul tBar tBar x0)
    let g2 : Path ((tBar * tBar) • x0) ((tBar * tBar * tBar) • x0) :=
      (smulPath (tBar * tBar) gamX).cast rfl (mul_smul (tBar * tBar) tBar x0)
    let g3 : Path ((tBar * tBar * tBar) • x0) x0 :=
      (smulPath (tBar * tBar * tBar) gamX).cast rfl (by
        rw [← mul_smul]
        have h4 : tBar * tBar * tBar * tBar = 1 :=
          Multiplicative.toAdd.injective (show (1 : ZMod 4) + 1 + 1 + 1 = 0 from rfl)
        rw [h4, one_smul])
    (((gamX.trans g1).trans g2).trans g3).Homotopic (Path.refl x0) := by
  intro g1 g2 g3
  let l1 : Path (tGamma • EG.basePt) ((tGamma ^ 2) • EG.basePt) :=
    (smulPath tGamma gamLift).cast rfl (by rw [← mul_smul, ← sq])
  let l2 : Path ((tGamma ^ 2) • EG.basePt) ((tGamma ^ 3) • EG.basePt) :=
    (smulPath (tGamma ^ 2) gamLift).cast rfl (by rw [← mul_smul, ← pow_succ])
  let l3 : Path ((tGamma ^ 3) • EG.basePt) EG.basePt :=
    (smulPath (tGamma ^ 3) gamLift).cast rfl (by
      have h4 : (tGamma ^ 3 * tGamma) • EG.basePt = EG.basePt :=
        (congrArg (· • EG.basePt) GammaBar.tGen_four).trans (one_smul _ _)
      rw [← mul_smul, h4])
  let ltot : Path EG.basePt EG.basePt := ((gamLift.trans l1).trans l2).trans l3
  have hproj_k : ∀ (n : ℕ) (g : Gbar),
      Multiplicative.toAdd g = (n : ZMod 4) →
      ∀ t, projX ((tGamma ^ n) • gamLift t) = g • projX (gamLift t) := by
    intro n g hg t
    change projX (((⟨1, 1⟩ : GammaBar) ^ n) • gamLift t) =
      projX ((⟨1, Multiplicative.toAdd g⟩ : GammaBar) • gamLift t)
    rw [GammaBar.tGen_pow n, hg]
  refine (loop_homotopic_iff_lift_end (l₁ := ltot.toContinuousMap)
    (l₂ := ContinuousMap.const unitInterval EG.basePt)
    ?_ (fun _ => rfl) ltot.source rfl).mpr ltot.target
  intro t
  change projX (ltot t) = (((gamX.trans g1).trans g2).trans g3) t
  simp only [ltot, l1, l2, l3, g1, g2, g3, Path.trans_apply, Path.cast_coe]
  split_ifs
  · rfl
  · exact hproj_k 1 tBar rfl _
  · exact hproj_k 2 (tBar * tBar) (show (1 : ZMod 4) + 1 = (2 : ℕ) from rfl) _
  · exact hproj_k 3 (tBar * tBar * tBar) (show (1 : ZMod 4) + 1 + 1 = (3 : ℕ) from rfl) _

/-- Conjugating `tBar • loopX u` by `gamX` produces `loopX (α u)`. -/
lemma gamX_conj_loopX (u : Pauli16) :
    ((gamX.trans (smulPath tBar (loopX u))).trans gamX.symm).Homotopic
      (loopX (Pauli16.alphaFun u)) := by
  let leg2 : Path (tGamma • EG.basePt)
      ((⟨Pauli16.alphaFun u, 0⟩ : GammaBar) • (tGamma • EG.basePt)) :=
    (smulPath tGamma (loopLift u)).cast rfl
      (by rw [← mul_smul, ← mul_smul]; exact congrArg (· • EG.basePt) (GammaBar.tGen_conj u).symm)
  let leg3 : Path ((⟨Pauli16.alphaFun u, 0⟩ : GammaBar) • (tGamma • EG.basePt))
      ((⟨Pauli16.alphaFun u, 0⟩ : GammaBar) • EG.basePt) :=
    smulPath (⟨Pauli16.alphaFun u, 0⟩ : GammaBar) gamLift.symm
  let ltot := (gamLift.trans leg2).trans leg3
  refine (loop_homotopic_iff_lift_end (l₁ := ltot.toContinuousMap)
    (l₂ := (loopLift (Pauli16.alphaFun u)).toContinuousMap)
    ?_ (fun _ => rfl) ltot.source (loopLift _).source).mpr ?_
  · intro t
    change projX (ltot t) = ((gamX.trans (smulPath tBar (loopX u))).trans gamX.symm) t
    simp only [ltot, leg2, leg3, Path.trans_apply, Path.cast_coe]
    split_ifs
    · rfl
    · rfl
    · exact projX_smul_hSub (p := ⟨Pauli16.alphaFun u, 0⟩) rfl _
  · change ltot 1 = loopLift (Pauli16.alphaFun u) 1
    rw [ltot.target, (loopLift _).target]

/-- No topological space `Y'` (in any universe) with a continuous `ℤ/2`-action admits an
`fHom`-equivariant homotopy equivalence from `XSpace`. -/
theorem not_admits_equivariant_hequiv_any {Y' : Type*} [TopologicalSpace Y']
    [MulAction G2 Y'] [ContinuousConstSMul G2 Y']
    (u' : C(XSpace, Y')) (d' : C(Y', XSpace))
    (heq : ∀ (g : Gbar) (x : XSpace), u' (g • x) = fHom g • u' x)
    (hdu : (d'.comp u').Homotopic (ContinuousMap.id XSpace))
    (hud : (u'.comp d').Homotopic (ContinuousMap.id Y')) : False := by
  let y0 : Y' := u' x0
  let tau : G2 := fHom tBar
  have htau_sq : tau * tau = 1 :=
    Multiplicative.toAdd.injective (show (1 : ZMod 2) + 1 = 0 from rfl)
  have htau_inv : ∀ y : Y', tau • (tau • y) = y := fun y => by rw [← mul_smul, htau_sq, one_smul]
  have hbij := pi1_bijective_of_homotopyEquiv u' d' hdu hud x0
  let QY := Path.Homotopic.Quotient y0 y0
  let mapL : Pauli16 → QY := fun u => Quotient.mk _ ((loopX u).map u'.continuous)
  have hmapL_inj : Function.Injective mapL := fun u v huv =>
    loopX_homotopic_iff.mp (Quotient.exact (hbij.1 huv))
  have hmapL_mul : ∀ u v : Pauli16, mapL (u * v) = (mapL u).trans (mapL v) := fun u v =>
    Quotient.sound <| by
      have h := (loopX_mul u v).map u'
      rwa [Path.map_trans] at h
  have hmapL_one : mapL 1 = Quotient.mk _ (Path.refl y0) :=
    Quotient.sound (loopX_one.map u')
  have hmapL_inv : ∀ u : Pauli16, mapL u⁻¹ = (mapL u).symm := fun u =>
    Quotient.sound (by
      have h : ((loopX u⁻¹).map u'.continuous).Homotopic (((loopX u).map u'.continuous).symm) := by
        have h0 := (loopX_inv u).map u'
        have hs : ((loopX u).symm).map u'.continuous = ((loopX u).map u'.continuous).symm :=
          Path.map_symm (loopX u) u'.continuous
        exact hs ▸ h0
      exact h)
  have hmapL_surj : Function.Surjective mapL := fun q => by
    obtain ⟨α, rfl⟩ := hbij.2 q
    obtain ⟨p, rfl⟩ := Quotient.exists_rep α
    obtain ⟨u, hu⟩ := loopX_surjective p
    exact ⟨u, Quotient.sound (hu.symm.map u')⟩
  -- Push `gamX` forward to a path `beta : y0 ⇝ tau • y0` in `Y'`, and form the loop `zeta`.
  let beta : Path y0 (tau • y0) := (gamX.map u'.continuous).cast rfl (heq tBar x0).symm
  let tBeta : Path (tau • y0) y0 := (smulPath tau beta).cast rfl (htau_inv y0).symm
  let zeta : Path y0 y0 := beta.trans tBeta
  obtain ⟨z, hz⟩ := hmapL_surj (Quotient.mk _ zeta)
  -- Helper: conjugation in `Y'` realizes `mapL (alphaFun u)`.
  have hconj1 : ∀ (u : Pauli16) (q : Path y0 y0),
      mapL u = Quotient.mk _ q →
      mapL (Pauli16.alphaFun u) =
        Quotient.mk _ ((beta.trans (smulPath tau q)).trans beta.symm) := by
    intro u q huq
    have h1 := (gamX_conj_loopX u).symm.map u'
    have hpath :
        (((gamX.trans (smulPath tBar (loopX u))).trans gamX.symm).map u'.continuous) =
          (beta.trans (smulPath tau ((loopX u).map u'.continuous))).trans beta.symm := by
      ext t
      simp only [Path.map_trans, Path.trans_apply, Path.symm_apply, beta, Path.cast_coe]
      split_ifs
      · rfl
      · exact heq tBar (loopX u _)
      · rfl
    rw [hpath] at h1
    have hsm : (smulPath tau ((loopX u).map u'.continuous)).Homotopic (smulPath tau q) :=
      (Quotient.exact huq).map ⟨fun y => tau • y, continuous_const_smul tau⟩
    exact Quotient.sound <| h1.trans <|
      Path.Homotopic.hcomp
        (Path.Homotopic.hcomp (Path.Homotopic.refl beta) hsm)
        (Path.Homotopic.refl beta.symm)
  -- (1) `z * z = 1` from `gamX_four_null`.
  have hz_sq : z * z = 1 := hmapL_inj <| by
    rw [hmapL_mul, hz, hmapL_one]
    have h4 : ((((gamX.trans ((smulPath tBar gamX).cast rfl (mul_smul tBar tBar x0))).trans
          ((smulPath (tBar * tBar) gamX).cast rfl (mul_smul (tBar * tBar) tBar x0))).trans
          ((smulPath (tBar * tBar * tBar) gamX).cast rfl (by
            rw [← mul_smul]
            have h : tBar * tBar * tBar * tBar = 1 :=
              Multiplicative.toAdd.injective (show (1 : ZMod 4) + 1 + 1 + 1 = 0 from rfl)
            rw [h, one_smul]))).map u'.continuous).Homotopic (Path.refl y0) :=
      gamX_four_null.map u'
    have hf2 : fHom (tBar * tBar) = 1 :=
      Multiplicative.toAdd.injective (show mod2Map ((1 : ZMod 4) + 1) = 0 from rfl)
    have hf3 : fHom (tBar * tBar * tBar) = tau :=
      Multiplicative.toAdd.injective (show mod2Map ((1 : ZMod 4) + 1 + 1) = 1 from rfl)
    have hpath :
        ((((gamX.trans ((smulPath tBar gamX).cast rfl (mul_smul tBar tBar x0))).trans
          ((smulPath (tBar * tBar) gamX).cast rfl (mul_smul (tBar * tBar) tBar x0))).trans
          ((smulPath (tBar * tBar * tBar) gamX).cast rfl (by
            rw [← mul_smul]
            have h : tBar * tBar * tBar * tBar = 1 :=
              Multiplicative.toAdd.injective (show (1 : ZMod 4) + 1 + 1 + 1 = 0 from rfl)
            rw [h, one_smul]))).map u'.continuous) =
          ((beta.trans tBeta).trans beta).trans tBeta := by
      ext t
      simp only [Path.map_trans, Path.trans_apply, Path.cast_coe, beta, tBeta]
      split_ifs
      · rfl
      · exact heq tBar (gamX _)
      · change u' ((tBar * tBar) • gamX _) = u' (gamX _)
        rw [heq (tBar * tBar), hf2, one_smul]
      · change u' ((tBar * tBar * tBar) • gamX _) = tau • u' (gamX _)
        rw [heq (tBar * tBar * tBar), hf3]
    rw [hpath] at h4
    exact Quotient.sound ((Path.Homotopic.trans_assoc zeta beta tBeta).symm.trans h4)
  -- (2) `z * u * z⁻¹ = α²(u)` for every `u ∈ Pauli16`.
  have hz_conj : ∀ u : Pauli16, z * u * z⁻¹ = Pauli16.alphaFun (Pauli16.alphaFun u) := by
    intro u
    refine hmapL_inj ?_
    let qu := (loopX u).map u'.continuous
    have hc1 := hconj1 u qu rfl
    have hc2 := hconj1 (Pauli16.alphaFun u) _ hc1
    rw [hc2, hmapL_mul, hmapL_mul, hmapL_inv, hz]
    have hsm_eq :
        (beta.trans (smulPath tau ((beta.trans (smulPath tau qu)).trans beta.symm))).trans
          beta.symm =
        (beta.trans ((tBeta.trans qu).trans tBeta.symm)).trans beta.symm := by
      have hinner : smulPath tau ((beta.trans (smulPath tau qu)).trans beta.symm) =
          (tBeta.trans qu).trans tBeta.symm := by
        ext t
        simp only [smulPath, Path.map_trans, Path.trans_apply, Path.symm_apply,
          tBeta, Path.cast_coe]
        split_ifs
        · rfl
        · exact htau_inv _
        · rfl
      rw [hinner]
    symm; apply Quotient.sound; rw [hsm_eq]
    have h1 := (Path.Homotopic.trans_assoc beta (tBeta.trans qu) tBeta.symm).symm
    have h2 := Path.Homotopic.trans_assoc (beta.trans (tBeta.trans qu)) tBeta.symm beta.symm
    have h3 := (Path.Homotopic.trans_assoc beta tBeta qu).symm
    have hzs : zeta.symm = tBeta.symm.trans beta.symm := by simp [zeta, Path.trans_symm]
    rw [hzs]
    exact (Path.Homotopic.hcomp h1 (Path.Homotopic.refl beta.symm)).trans
      (h2.trans (Path.Homotopic.hcomp h3 (Path.Homotopic.refl _)))
  -- (3) `α(z) = z` from `zeta = beta.trans tBeta`.
  have hz_fix : Pauli16.alphaFun z = z := hmapL_inj <| by
    rw [hconj1 z zeta hz, hz]
    have hsm_z : smulPath tau zeta = tBeta.trans beta := by
      ext t
      simp only [zeta, smulPath, Path.map_trans, Path.trans_apply, tBeta, Path.cast_coe]
      split_ifs
      · rfl
      · exact htau_inv _
    rw [hsm_z]
    exact Quotient.sound
      ((Path.Homotopic.hcomp (Path.Homotopic.trans_assoc beta tBeta beta).symm
        (Path.Homotopic.refl beta.symm)).trans
        ((Path.Homotopic.trans_assoc zeta beta beta.symm).trans
          ((Path.Homotopic.hcomp (Path.Homotopic.refl zeta)
            (Path.Homotopic.trans_symm beta)).trans
            (Path.Homotopic.trans_refl zeta))))
  exact Pauli16.no_invariant_sqrt z hz_sq hz_conj hz_fix

/-! ### Section 5: Universe-polymorphic lifting to every `Type u` -/

section ULiftCounterexample

universe u

instance uliftGroup {K : Type} [Group K] : Group (ULift.{u} K) where
  mul a b := ULift.up (a.down * b.down)
  one := ULift.up 1
  inv a := ULift.up a.down⁻¹
  div a b := ULift.up (a.down / b.down)
  npow n a := ULift.up (a.down ^ n)
  zpow n a := ULift.up (a.down ^ n)
  mul_assoc a b c := congrArg ULift.up (mul_assoc a.down b.down c.down)
  one_mul a := congrArg ULift.up (one_mul a.down)
  mul_one a := congrArg ULift.up (mul_one a.down)
  npow_zero a := congrArg ULift.up (pow_zero a.down)
  npow_succ n a := congrArg ULift.up (pow_succ a.down n)
  div_eq_mul_inv a b := congrArg ULift.up (div_eq_mul_inv a.down b.down)
  zpow_zero' a := congrArg ULift.up (zpow_zero a.down)
  zpow_succ' n a := congrArg ULift.up (by simp [Nat.succ_eq_add_one, zpow_add])
  zpow_neg' n a := congrArg ULift.up (by
    change a.down ^ Int.negSucc n = (a.down ^ ((n + 1 : ℕ) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast])
  inv_mul_cancel a := congrArg ULift.up (inv_mul_cancel a.down)

instance uliftMulAction {K A : Type} [Group K] [MulAction K A] :
    MulAction (ULift.{u} K) (ULift.{u} A) where
  smul k a := ULift.up (k.down • a.down)
  one_smul a := congrArg ULift.up (one_smul K a.down)
  mul_smul k₁ k₂ a := congrArg ULift.up (mul_smul k₁.down k₂.down a.down)

instance uliftContSMul {K A : Type} [Group K] [TopologicalSpace A]
    [MulAction K A] [ContinuousConstSMul K A] :
    ContinuousConstSMul (ULift.{u} K) (ULift.{u} A) where
  continuous_const_smul k :=
    continuous_uliftUp.comp ((continuous_const_smul k.down).comp continuous_uliftDown)

def fHomU : ULift.{u} Gbar →* ULift.{u} G2 where
  toFun g := ULift.up (fHom g.down)
  map_one' := congrArg ULift.up fHom.map_one
  map_mul' a b := congrArg ULift.up (fHom.map_mul a.down b.down)

lemma fHomU_nonSplitEpi : IsNonSplitEpimorphism fHomU.{u} := by
  refine ⟨fun y => ?_, fun ⟨s, hs⟩ => fHom_nonSplitEpi.2 ?_⟩
  · obtain ⟨x, hx⟩ := fHom_nonSplitEpi.1 y.down
    exact ⟨ULift.up x, congrArg ULift.up hx⟩
  · refine ⟨{ toFun := fun y => (s (ULift.up y)).down
              map_one' := congrArg ULift.down s.map_one
              map_mul' := fun a b => congrArg ULift.down (s.map_mul (ULift.up a) (ULift.up b)) },
            MonoidHom.ext fun y => ?_⟩
    exact congrArg ULift.down (congrArg (fun φ => φ (ULift.up y)) hs)

theorem disproof : ¬ (type_of% @OMA.S_mo_50257.main.{u}) := by
  intro hmain
  have hfreeX : IsFreeAction (ULift.{u} Gbar) (ULift.{u} XSpace) :=
    fun g x h => congrArg ULift.up (free_Gbar_X g.down x.down (congrArg ULift.down h))
  have hfreeY : IsFreeAction (ULift.{u} G2) (ULift.{u} YSpace) :=
    fun g y h => congrArg ULift.up (free_G2_Y g.down y.down (congrArg ULift.down h))
  let upX : C(XSpace, ULift.{u} XSpace) := ⟨ULift.up, continuous_uliftUp⟩
  let dnX : C(ULift.{u} XSpace, XSpace) := ⟨ULift.down, continuous_uliftDown⟩
  let uU : C(ULift.{u} XSpace, ULift.{u} YSpace) :=
    ⟨fun x => ULift.up (uMap x.down),
     continuous_uliftUp.comp (uMap.continuous.comp continuous_uliftDown)⟩
  let dU : C(ULift.{u} YSpace, ULift.{u} XSpace) :=
    ⟨fun y => ULift.up (dMap y.down),
     continuous_uliftUp.comp (dMap.continuous.comp continuous_uliftDown)⟩
  have hduU : (dU.comp uU).Homotopic (ContinuousMap.id (ULift.{u} XSpace)) := by
    obtain ⟨H⟩ := dMap_comp_uMap_homotopic
    exact ⟨{ toFun := fun q => ULift.up (H (q.1, q.2.down))
             continuous_toFun := continuous_uliftUp.comp
               (H.continuous.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
             map_zero_left := fun x => congrArg ULift.up (H.map_zero_left x.down)
             map_one_left := fun x => congrArg ULift.up (H.map_one_left x.down) }⟩
  have hadm := hmain (ULift.{u} Gbar) (ULift.{u} G2) fHomU.{u} fHomU_nonSplitEpi.{u}
    (ULift.{u} XSpace) (ULift.{u} YSpace) hfreeX hfreeY uU dU
    (fun g x => congrArg ULift.up (uMap_equivariant g.down x.down)) hduU
  cases hadm with
  | @intro Y' tY mY cY _ u' d' heq' hdu' hud' =>
    let _ : MulAction G2 Y' :=
      { smul := fun g y => (ULift.up g : ULift.{u} G2) • y
        one_smul := fun y => one_smul (ULift.{u} G2) y
        mul_smul := fun g₁ g₂ y => mul_smul (ULift.up g₁ : ULift.{u} G2) (ULift.up g₂) y }
    have _ : ContinuousConstSMul G2 Y' :=
      ⟨fun g => continuous_const_smul (ULift.up g : ULift.{u} G2)⟩
    have hdu0 : ((dnX.comp d').comp (u'.comp upX)).Homotopic (ContinuousMap.id XSpace) := by
      obtain ⟨H⟩ := hdu'
      exact ⟨{ toFun := fun q => (H (q.1, ULift.up q.2)).down
               continuous_toFun := continuous_uliftDown.comp
                 (H.continuous.comp (continuous_fst.prodMk (continuous_uliftUp.comp continuous_snd)))
               map_zero_left := fun x => congrArg ULift.down (H.map_zero_left (ULift.up x))
               map_one_left := fun x => congrArg ULift.down (H.map_one_left (ULift.up x)) }⟩
    have hud0 : ((u'.comp upX).comp (dnX.comp d')).Homotopic (ContinuousMap.id Y') := hud'
    exact not_admits_equivariant_hequiv_any (u'.comp upX) (dnX.comp d')
      (fun g x => heq' (ULift.up g) (ULift.up x)) hdu0 hud0

end ULiftCounterexample

end MO50257Proof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50257.main) := MO50257Proof.disproof
