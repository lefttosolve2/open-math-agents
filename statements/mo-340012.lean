import Mathlib

namespace OMA.S_mo_340012

def aE {L : Type*} [Field L] (a0 a1 r : L) : L :=
  a0 + a1 * r

def bE {L : Type*} [Field L] (b0 b1 r : L) : L :=
  b0 + b1 * r

def aE1 {L : Type*} [Field L] (a0 a1 r : L) : L :=
  a0 - a1 * r

def bE1 {L : Type*} [Field L] (b0 b1 r : L) : L :=
  b0 - b1 * r

def Eset {L : Type*} [Field L] (a b x y : L) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

def Wset {L : Type*} [Field L]
    (γ a0 a1 b0 b1 u0 u1 v0 v1 : L) : Prop :=
  v0 ^ 2 + γ * v1 ^ 2 =
      u0 ^ 3 + 3 * γ * u0 * u1 ^ 2 + a0 * u0 + a1 * γ * u1 + b0 ∧
    2 * v0 * v1 =
      γ * u1 ^ 3 + 3 * u0 ^ 2 * u1 + a0 * u1 + a1 * u0 + b1

theorem main :
    ∀ {L : Type*} [Field L]
      (γ r a0 a1 b0 b1 : L)
      (h2 : (2 : L) ≠ 0) (hr : r ^ 2 = γ) (hr0 : r ≠ 0),
    (∀ x0 y0 x1 y1 : L,
      Eset (aE a0 a1 r) (bE b0 b1 r) x0 y0 →
      Eset (aE1 a0 a1 r) (bE1 b0 b1 r) x1 y1 →
      Wset γ a0 a1 b0 b1
        ((x0 + x1) / 2) ((x0 - x1) / (2 * r))
        ((y0 + y1) / 2) ((y0 - y1) / (2 * r)) ∧
      (let u0 := (x0 + x1) / 2;
       let u1 := (x0 - x1) / (2 * r);
       let v0 := (y0 + y1) / 2;
       let v1 := (y0 - y1) / (2 * r);
       u0 + r * u1 = x0 ∧ u0 - r * u1 = x1 ∧
       v0 + r * v1 = y0 ∧ v0 - r * v1 = y1)) ∧
    (∀ u0 u1 v0 v1 : L,
      Wset γ a0 a1 b0 b1 u0 u1 v0 v1 →
      Eset (aE a0 a1 r) (bE b0 b1 r) (u0 + r * u1) (v0 + r * v1) ∧
      Eset (aE1 a0 a1 r) (bE1 b0 b1 r) (u0 - r * u1) (v0 - r * v1) ∧
      (let x0 := u0 + r * u1;
       let x1 := u0 - r * u1;
       let y0 := v0 + r * v1;
       let y1 := v0 - r * v1;
       (x0 + x1) / 2 = u0 ∧ (x0 - x1) / (2 * r) = u1 ∧
       (y0 + y1) / 2 = v0 ∧ (y0 - y1) / (2 * r) = v1)) := by
  sorry

end OMA.S_mo_340012
