import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

namespace OMA.S_mo_333761

/-!
Formalization of MathOverflow 333761:
The 10-dimensional quiver algebras A1 = kQ / <ab - c^2, ba> and
A2 = kQ / <ab - c^2, c^4, ba - bca> over a field k, their exact
characteristic-2 isomorphism dichotomy, their socle equivalence
A1 / Soc(A1) ≃ A2 / Soc(A2) in all characteristics, and their full
Morita non-equivalence in characteristic 2 (for every n ≥ 1 and every
full idempotent e in M_n(A1), e M_n(A1) e ≇ A2), which by Auslander's
correspondence (ARS Theorem VI.5.7) yields non-isomorphic Auslander
algebras B1 ≇ B2 in characteristic 2.
-/

/-- The 10-dimensional quiver algebra A1 = kQ / <ab - c^2, ba>. -/
structure AlgA1 (k : Type) where
  e1 : k
  bca : k
  e2 : k
  c : k
  c2 : k
  c3 : k
  a : k
  ca : k
  b : k
  bc : k

/-- The 10-dimensional quiver algebra A2 = kQ / <ab - c^2, c^4, ba - bca>. -/
structure AlgA2 (k : Type) where
  e1 : k
  bca : k
  e2 : k
  c : k
  c2 : k
  c3 : k
  a : k
  ca : k
  b : k
  bc : k

/-- The 8-dimensional common socle quotient algebra A1 / Soc(A1) ≃ A2 / Soc(A2). -/
structure SocQuot (k : Type) where
  e1 : k
  e2 : k
  c : k
  c2 : k
  a : k
  ca : k
  b : k
  bc : k

section Instances

variable {k : Type} [Field k]

instance : Zero (AlgA1 k) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One (AlgA1 k) := ⟨⟨1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩⟩

instance : Add (AlgA1 k) :=
  ⟨fun x y => ⟨x.e1 + y.e1, x.bca + y.bca, x.e2 + y.e2, x.c + y.c, x.c2 + y.c2,
    x.c3 + y.c3, x.a + y.a, x.ca + y.ca, x.b + y.b, x.bc + y.bc⟩⟩

instance : Neg (AlgA1 k) :=
  ⟨fun x => ⟨-x.e1, -x.bca, -x.e2, -x.c, -x.c2, -x.c3, -x.a, -x.ca, -x.b, -x.bc⟩⟩

instance : Sub (AlgA1 k) :=
  ⟨fun x y => ⟨x.e1 - y.e1, x.bca - y.bca, x.e2 - y.e2, x.c - y.c, x.c2 - y.c2,
    x.c3 - y.c3, x.a - y.a, x.ca - y.ca, x.b - y.b, x.bc - y.bc⟩⟩

instance : Mul (AlgA1 k) :=
  ⟨fun x y =>
    { e1 := x.e1 * y.e1
      bca := x.e1 * y.bca + x.bca * y.e1 + x.b * y.ca + x.bc * y.a
      e2 := x.e2 * y.e2
      c := x.e2 * y.c + x.c * y.e2
      c2 := x.e2 * y.c2 + x.c * y.c + x.c2 * y.e2 + x.a * y.b
      c3 := x.e2 * y.c3 + x.c * y.c2 + x.c2 * y.c + x.c3 * y.e2 + x.a * y.bc + x.ca * y.b
      a := x.e2 * y.a + x.a * y.e1
      ca := x.e2 * y.ca + x.c * y.a + x.ca * y.e1
      b := x.e1 * y.b + x.b * y.e2
      bc := x.e1 * y.bc + x.b * y.c + x.bc * y.e2 }⟩

instance : SMul k (AlgA1 k) :=
  ⟨fun r x => ⟨r * x.e1, r * x.bca, r * x.e2, r * x.c, r * x.c2,
    r * x.c3, r * x.a, r * x.ca, r * x.b, r * x.bc⟩⟩

instance : Ring (AlgA1 k) := by
  have h0 : (0 : AlgA1 k) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have h1 : (1 : AlgA1 k) = ⟨1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have ha : ∀ x y : AlgA1 k, x + y = ⟨x.e1 + y.e1, x.bca + y.bca, x.e2 + y.e2, x.c + y.c,
      x.c2 + y.c2, x.c3 + y.c3, x.a + y.a, x.ca + y.ca, x.b + y.b, x.bc + y.bc⟩ := fun _ _ => rfl
  have hn : ∀ x : AlgA1 k, -x = ⟨-x.e1, -x.bca, -x.e2, -x.c, -x.c2, -x.c3, -x.a, -x.ca, -x.b, -x.bc⟩ := fun _ => rfl
  have hs : ∀ x y : AlgA1 k, x - y = ⟨x.e1 - y.e1, x.bca - y.bca, x.e2 - y.e2, x.c - y.c,
      x.c2 - y.c2, x.c3 - y.c3, x.a - y.a, x.ca - y.ca, x.b - y.b, x.bc - y.bc⟩ := fun _ _ => rfl
  have hm : ∀ x y : AlgA1 k, x * y =
      ⟨x.e1 * y.e1,
       x.e1 * y.bca + x.bca * y.e1 + x.b * y.ca + x.bc * y.a,
       x.e2 * y.e2,
       x.e2 * y.c + x.c * y.e2,
       x.e2 * y.c2 + x.c * y.c + x.c2 * y.e2 + x.a * y.b,
       x.e2 * y.c3 + x.c * y.c2 + x.c2 * y.c + x.c3 * y.e2 + x.a * y.bc + x.ca * y.b,
       x.e2 * y.a + x.a * y.e1,
       x.e2 * y.ca + x.c * y.a + x.ca * y.e1,
       x.e1 * y.b + x.b * y.e2,
       x.e1 * y.bc + x.b * y.c + x.bc * y.e2⟩ := fun _ _ => rfl
  exact
    { add_assoc := fun x y z => by simp only [ha, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      zero_add := fun x => by cases x; simp only [h0, ha, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      add_zero := fun x => by cases x; simp only [h0, ha, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      add_comm := fun x y => by simp only [ha, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      neg_add_cancel := fun x => by simp only [h0, ha, hn, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      sub_eq_add_neg := fun x y => by simp only [ha, hn, hs, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      nsmul := nsmulRec
      zsmul := zsmulRec
      mul_assoc := fun x y z => by simp only [hm, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      one_mul := fun x => by cases x; simp only [h1, hm, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      mul_one := fun x => by cases x; simp only [h1, hm, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      zero_mul := fun x => by simp only [h0, hm, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      mul_zero := fun x => by simp only [h0, hm, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      left_distrib := fun x y z => by simp only [ha, hm, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      right_distrib := fun x y z => by simp only [ha, hm, AlgA1.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩ }

instance : Algebra k (AlgA1 k) := by
  have ha : ∀ x y : AlgA1 k, x + y = ⟨x.e1 + y.e1, x.bca + y.bca, x.e2 + y.e2, x.c + y.c,
      x.c2 + y.c2, x.c3 + y.c3, x.a + y.a, x.ca + y.ca, x.b + y.b, x.bc + y.bc⟩ := fun _ _ => rfl
  have hm : ∀ x y : AlgA1 k, x * y =
      ⟨x.e1 * y.e1,
       x.e1 * y.bca + x.bca * y.e1 + x.b * y.ca + x.bc * y.a,
       x.e2 * y.e2,
       x.e2 * y.c + x.c * y.e2,
       x.e2 * y.c2 + x.c * y.c + x.c2 * y.e2 + x.a * y.b,
       x.e2 * y.c3 + x.c * y.c2 + x.c2 * y.c + x.c3 * y.e2 + x.a * y.bc + x.ca * y.b,
       x.e2 * y.a + x.a * y.e1,
       x.e2 * y.ca + x.c * y.a + x.ca * y.e1,
       x.e1 * y.b + x.b * y.e2,
       x.e1 * y.bc + x.b * y.c + x.bc * y.e2⟩ := fun _ _ => rfl
  have hsm : ∀ (r : k) (x : AlgA1 k), r • x = ⟨r * x.e1, r * x.bca, r * x.e2, r * x.c,
      r * x.c2, r * x.c3, r * x.a, r * x.ca, r * x.b, r * x.bc⟩ := fun _ _ => rfl
  let f : k →+* AlgA1 k :=
    { toFun := fun r => ⟨r, 0, r, 0, 0, 0, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by simp only [hm, AlgA1.mk.injEq]; refine ⟨trivial, by ring, trivial, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      map_zero' := rfl
      map_add' := fun r s => by simp only [ha, AlgA1.mk.injEq]; refine ⟨trivial, by ring, trivial, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩ }
  exact
    { algebraMap := f
      commutes' := fun r x => by
        change (⟨r, 0, r, 0, 0, 0, 0, 0, 0, 0⟩ : AlgA1 k) * x = x * ⟨r, 0, r, 0, 0, 0, 0, 0, 0, 0⟩
        simp only [hm, AlgA1.mk.injEq]
        refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      smul_def' := fun r x => by
        change r • x = (⟨r, 0, r, 0, 0, 0, 0, 0, 0, 0⟩ : AlgA1 k) * x
        simp only [hsm, hm, AlgA1.mk.injEq]
        refine ⟨trivial, by ring, trivial, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩ }

instance : Zero (AlgA2 k) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One (AlgA2 k) := ⟨⟨1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩⟩

instance : Add (AlgA2 k) :=
  ⟨fun x y => ⟨x.e1 + y.e1, x.bca + y.bca, x.e2 + y.e2, x.c + y.c, x.c2 + y.c2,
    x.c3 + y.c3, x.a + y.a, x.ca + y.ca, x.b + y.b, x.bc + y.bc⟩⟩

instance : Neg (AlgA2 k) :=
  ⟨fun x => ⟨-x.e1, -x.bca, -x.e2, -x.c, -x.c2, -x.c3, -x.a, -x.ca, -x.b, -x.bc⟩⟩

instance : Sub (AlgA2 k) :=
  ⟨fun x y => ⟨x.e1 - y.e1, x.bca - y.bca, x.e2 - y.e2, x.c - y.c, x.c2 - y.c2,
    x.c3 - y.c3, x.a - y.a, x.ca - y.ca, x.b - y.b, x.bc - y.bc⟩⟩

instance : Mul (AlgA2 k) :=
  ⟨fun x y =>
    { e1 := x.e1 * y.e1
      bca := x.e1 * y.bca + x.bca * y.e1 + x.b * y.a + x.b * y.ca + x.bc * y.a
      e2 := x.e2 * y.e2
      c := x.e2 * y.c + x.c * y.e2
      c2 := x.e2 * y.c2 + x.c * y.c + x.c2 * y.e2 + x.a * y.b
      c3 := x.e2 * y.c3 + x.c * y.c2 + x.c2 * y.c + x.c3 * y.e2 + x.a * y.bc + x.ca * y.b
      a := x.e2 * y.a + x.a * y.e1
      ca := x.e2 * y.ca + x.c * y.a + x.ca * y.e1
      b := x.e1 * y.b + x.b * y.e2
      bc := x.e1 * y.bc + x.b * y.c + x.bc * y.e2 }⟩

instance : SMul k (AlgA2 k) :=
  ⟨fun r x => ⟨r * x.e1, r * x.bca, r * x.e2, r * x.c, r * x.c2,
    r * x.c3, r * x.a, r * x.ca, r * x.b, r * x.bc⟩⟩

instance : Ring (AlgA2 k) := by
  have h0 : (0 : AlgA2 k) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have h1 : (1 : AlgA2 k) = ⟨1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have ha : ∀ x y : AlgA2 k, x + y = ⟨x.e1 + y.e1, x.bca + y.bca, x.e2 + y.e2, x.c + y.c,
      x.c2 + y.c2, x.c3 + y.c3, x.a + y.a, x.ca + y.ca, x.b + y.b, x.bc + y.bc⟩ := fun _ _ => rfl
  have hn : ∀ x : AlgA2 k, -x = ⟨-x.e1, -x.bca, -x.e2, -x.c, -x.c2, -x.c3, -x.a, -x.ca, -x.b, -x.bc⟩ := fun _ => rfl
  have hs : ∀ x y : AlgA2 k, x - y = ⟨x.e1 - y.e1, x.bca - y.bca, x.e2 - y.e2, x.c - y.c,
      x.c2 - y.c2, x.c3 - y.c3, x.a - y.a, x.ca - y.ca, x.b - y.b, x.bc - y.bc⟩ := fun _ _ => rfl
  have hm : ∀ x y : AlgA2 k, x * y =
      ⟨x.e1 * y.e1,
       x.e1 * y.bca + x.bca * y.e1 + x.b * y.a + x.b * y.ca + x.bc * y.a,
       x.e2 * y.e2,
       x.e2 * y.c + x.c * y.e2,
       x.e2 * y.c2 + x.c * y.c + x.c2 * y.e2 + x.a * y.b,
       x.e2 * y.c3 + x.c * y.c2 + x.c2 * y.c + x.c3 * y.e2 + x.a * y.bc + x.ca * y.b,
       x.e2 * y.a + x.a * y.e1,
       x.e2 * y.ca + x.c * y.a + x.ca * y.e1,
       x.e1 * y.b + x.b * y.e2,
       x.e1 * y.bc + x.b * y.c + x.bc * y.e2⟩ := fun _ _ => rfl
  exact
    { add_assoc := fun x y z => by simp only [ha, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      zero_add := fun x => by cases x; simp only [h0, ha, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      add_zero := fun x => by cases x; simp only [h0, ha, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      add_comm := fun x y => by simp only [ha, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      neg_add_cancel := fun x => by simp only [h0, ha, hn, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      sub_eq_add_neg := fun x y => by simp only [ha, hn, hs, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      nsmul := nsmulRec
      zsmul := zsmulRec
      mul_assoc := fun x y z => by simp only [hm, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      one_mul := fun x => by cases x; simp only [h1, hm, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      mul_one := fun x => by cases x; simp only [h1, hm, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      zero_mul := fun x => by simp only [h0, hm, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      mul_zero := fun x => by simp only [h0, hm, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      left_distrib := fun x y z => by simp only [ha, hm, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      right_distrib := fun x y z => by simp only [ha, hm, AlgA2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩ }

instance : Algebra k (AlgA2 k) := by
  have ha : ∀ x y : AlgA2 k, x + y = ⟨x.e1 + y.e1, x.bca + y.bca, x.e2 + y.e2, x.c + y.c,
      x.c2 + y.c2, x.c3 + y.c3, x.a + y.a, x.ca + y.ca, x.b + y.b, x.bc + y.bc⟩ := fun _ _ => rfl
  have hm : ∀ x y : AlgA2 k, x * y =
      ⟨x.e1 * y.e1,
       x.e1 * y.bca + x.bca * y.e1 + x.b * y.a + x.b * y.ca + x.bc * y.a,
       x.e2 * y.e2,
       x.e2 * y.c + x.c * y.e2,
       x.e2 * y.c2 + x.c * y.c + x.c2 * y.e2 + x.a * y.b,
       x.e2 * y.c3 + x.c * y.c2 + x.c2 * y.c + x.c3 * y.e2 + x.a * y.bc + x.ca * y.b,
       x.e2 * y.a + x.a * y.e1,
       x.e2 * y.ca + x.c * y.a + x.ca * y.e1,
       x.e1 * y.b + x.b * y.e2,
       x.e1 * y.bc + x.b * y.c + x.bc * y.e2⟩ := fun _ _ => rfl
  have hsm : ∀ (r : k) (x : AlgA2 k), r • x = ⟨r * x.e1, r * x.bca, r * x.e2, r * x.c,
      r * x.c2, r * x.c3, r * x.a, r * x.ca, r * x.b, r * x.bc⟩ := fun _ _ => rfl
  let f : k →+* AlgA2 k :=
    { toFun := fun r => ⟨r, 0, r, 0, 0, 0, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by simp only [hm, AlgA2.mk.injEq]; refine ⟨trivial, by ring, trivial, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      map_zero' := rfl
      map_add' := fun r s => by simp only [ha, AlgA2.mk.injEq]; refine ⟨trivial, by ring, trivial, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩ }
  exact
    { algebraMap := f
      commutes' := fun r x => by
        change (⟨r, 0, r, 0, 0, 0, 0, 0, 0, 0⟩ : AlgA2 k) * x = x * ⟨r, 0, r, 0, 0, 0, 0, 0, 0, 0⟩
        simp only [hm, AlgA2.mk.injEq]
        refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      smul_def' := fun r x => by
        change r • x = (⟨r, 0, r, 0, 0, 0, 0, 0, 0, 0⟩ : AlgA2 k) * x
        simp only [hsm, hm, AlgA2.mk.injEq]
        refine ⟨trivial, by ring, trivial, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩ }

instance : Zero (SocQuot k) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One (SocQuot k) := ⟨⟨1, 1, 0, 0, 0, 0, 0, 0⟩⟩

instance : Add (SocQuot k) :=
  ⟨fun x y => ⟨x.e1 + y.e1, x.e2 + y.e2, x.c + y.c, x.c2 + y.c2,
    x.a + y.a, x.ca + y.ca, x.b + y.b, x.bc + y.bc⟩⟩

instance : Neg (SocQuot k) :=
  ⟨fun x => ⟨-x.e1, -x.e2, -x.c, -x.c2, -x.a, -x.ca, -x.b, -x.bc⟩⟩

instance : Sub (SocQuot k) :=
  ⟨fun x y => ⟨x.e1 - y.e1, x.e2 - y.e2, x.c - y.c, x.c2 - y.c2,
    x.a - y.a, x.ca - y.ca, x.b - y.b, x.bc - y.bc⟩⟩

instance : Mul (SocQuot k) :=
  ⟨fun x y =>
    { e1 := x.e1 * y.e1
      e2 := x.e2 * y.e2
      c := x.e2 * y.c + x.c * y.e2
      c2 := x.e2 * y.c2 + x.c * y.c + x.c2 * y.e2 + x.a * y.b
      a := x.e2 * y.a + x.a * y.e1
      ca := x.e2 * y.ca + x.c * y.a + x.ca * y.e1
      b := x.e1 * y.b + x.b * y.e2
      bc := x.e1 * y.bc + x.b * y.c + x.bc * y.e2 }⟩

instance : SMul k (SocQuot k) :=
  ⟨fun r x => ⟨r * x.e1, r * x.e2, r * x.c, r * x.c2,
    r * x.a, r * x.ca, r * x.b, r * x.bc⟩⟩

instance : Ring (SocQuot k) := by
  have h0 : (0 : SocQuot k) = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have h1 : (1 : SocQuot k) = ⟨1, 1, 0, 0, 0, 0, 0, 0⟩ := rfl
  have ha : ∀ x y : SocQuot k, x + y = ⟨x.e1 + y.e1, x.e2 + y.e2, x.c + y.c, x.c2 + y.c2,
      x.a + y.a, x.ca + y.ca, x.b + y.b, x.bc + y.bc⟩ := fun _ _ => rfl
  have hn : ∀ x : SocQuot k, -x = ⟨-x.e1, -x.e2, -x.c, -x.c2, -x.a, -x.ca, -x.b, -x.bc⟩ := fun _ => rfl
  have hs : ∀ x y : SocQuot k, x - y = ⟨x.e1 - y.e1, x.e2 - y.e2, x.c - y.c, x.c2 - y.c2,
      x.a - y.a, x.ca - y.ca, x.b - y.b, x.bc - y.bc⟩ := fun _ _ => rfl
  have hm : ∀ x y : SocQuot k, x * y =
      ⟨x.e1 * y.e1,
       x.e2 * y.e2,
       x.e2 * y.c + x.c * y.e2,
       x.e2 * y.c2 + x.c * y.c + x.c2 * y.e2 + x.a * y.b,
       x.e2 * y.a + x.a * y.e1,
       x.e2 * y.ca + x.c * y.a + x.ca * y.e1,
       x.e1 * y.b + x.b * y.e2,
       x.e1 * y.bc + x.b * y.c + x.bc * y.e2⟩ := fun _ _ => rfl
  exact
    { add_assoc := fun x y z => by simp only [ha, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      zero_add := fun x => by cases x; simp only [h0, ha, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      add_zero := fun x => by cases x; simp only [h0, ha, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      add_comm := fun x y => by simp only [ha, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      neg_add_cancel := fun x => by simp only [h0, ha, hn, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      sub_eq_add_neg := fun x y => by simp only [ha, hn, hs, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      nsmul := nsmulRec
      zsmul := zsmulRec
      mul_assoc := fun x y z => by simp only [hm, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      one_mul := fun x => by cases x; simp only [h1, hm, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      mul_one := fun x => by cases x; simp only [h1, hm, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      zero_mul := fun x => by simp only [h0, hm, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      mul_zero := fun x => by simp only [h0, hm, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      left_distrib := fun x y z => by simp only [ha, hm, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      right_distrib := fun x y z => by simp only [ha, hm, SocQuot.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩ }

instance : Algebra k (SocQuot k) := by
  have ha : ∀ x y : SocQuot k, x + y = ⟨x.e1 + y.e1, x.e2 + y.e2, x.c + y.c, x.c2 + y.c2,
      x.a + y.a, x.ca + y.ca, x.b + y.b, x.bc + y.bc⟩ := fun _ _ => rfl
  have hm : ∀ x y : SocQuot k, x * y =
      ⟨x.e1 * y.e1,
       x.e2 * y.e2,
       x.e2 * y.c + x.c * y.e2,
       x.e2 * y.c2 + x.c * y.c + x.c2 * y.e2 + x.a * y.b,
       x.e2 * y.a + x.a * y.e1,
       x.e2 * y.ca + x.c * y.a + x.ca * y.e1,
       x.e1 * y.b + x.b * y.e2,
       x.e1 * y.bc + x.b * y.c + x.bc * y.e2⟩ := fun _ _ => rfl
  have hsm : ∀ (r : k) (x : SocQuot k), r • x = ⟨r * x.e1, r * x.e2, r * x.c, r * x.c2,
      r * x.a, r * x.ca, r * x.b, r * x.bc⟩ := fun _ _ => rfl
  let f : k →+* SocQuot k :=
    { toFun := fun r => ⟨r, r, 0, 0, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by simp only [hm, SocQuot.mk.injEq]; refine ⟨trivial, trivial, by ring, by ring, by ring, by ring, by ring, by ring⟩
      map_zero' := rfl
      map_add' := fun r s => by simp only [ha, SocQuot.mk.injEq]; refine ⟨trivial, trivial, by ring, by ring, by ring, by ring, by ring, by ring⟩ }
  exact
    { algebraMap := f
      commutes' := fun r x => by
        change (⟨r, r, 0, 0, 0, 0, 0, 0⟩ : SocQuot k) * x = x * ⟨r, r, 0, 0, 0, 0, 0, 0⟩
        simp only [hm, SocQuot.mk.injEq]
        refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      smul_def' := fun r x => by
        change r • x = (⟨r, r, 0, 0, 0, 0, 0, 0⟩ : SocQuot k) * x
        simp only [hsm, hm, SocQuot.mk.injEq]
        refine ⟨trivial, trivial, by ring, by ring, by ring, by ring, by ring, by ring⟩ }

end Instances

/-- Canonical quiver generators of AlgA1 k. -/
def genE1₁ (k : Type) [Field k] : AlgA1 k := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def genE2₁ (k : Type) [Field k] : AlgA1 k := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
def genA₁ (k : Type) [Field k] : AlgA1 k := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
def genB₁ (k : Type) [Field k] : AlgA1 k := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
def genC₁ (k : Type) [Field k] : AlgA1 k := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩

/-- Canonical quiver generators of AlgA2 k. -/
def genE1₂ (k : Type) [Field k] : AlgA2 k := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def genE2₂ (k : Type) [Field k] : AlgA2 k := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
def genA₂ (k : Type) [Field k] : AlgA2 k := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
def genB₂ (k : Type) [Field k] : AlgA2 k := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
def genC₂ (k : Type) [Field k] : AlgA2 k := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩

/-- Intrinsic two-sided socle: elements annihilated on both sides by all elements z with z^4 = 0. -/
def InSoc (R : Type) [Ring R] (x : R) : Prop :=
  ∀ z : R, z ^ 4 = 0 → z * x = 0 ∧ x * z = 0

/-- Canonical k-algebra surjection AlgA1 k → SocQuot k. -/
def socQuotHom1 (k : Type) [Field k] : AlgA1 k →ₐ[k] SocQuot k where
  toFun x := ⟨x.e1, x.e2, x.c, x.c2, x.a, x.ca, x.b, x.bc⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Canonical k-algebra surjection AlgA2 k → SocQuot k. -/
def socQuotHom2 (k : Type) [Field k] : AlgA2 k →ₐ[k] SocQuot k where
  toFun x := ⟨x.e1, x.e2, x.c, x.c2, x.a, x.ca, x.b, x.bc⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Corner ring e M_n(R) e of an idempotent matrix e in M_n(R). -/
structure CornerRing {R : Type} [Ring R] (n : ℕ) (e : Matrix (Fin n) (Fin n) R)
    (he : e * e = e) where
  val : Matrix (Fin n) (Fin n) R
  left_eq : e * val = val
  right_eq : val * e = val

section CornerInstances

variable {R : Type} [Ring R] {n : ℕ} {e : Matrix (Fin n) (Fin n) R} {he : e * e = e}

instance : Zero (CornerRing n e he) :=
  ⟨⟨0, Matrix.mul_zero e, Matrix.zero_mul e⟩⟩

instance : One (CornerRing n e he) :=
  ⟨⟨e, he, he⟩⟩

instance : Add (CornerRing n e he) :=
  ⟨fun x y => ⟨x.val + y.val,
    by rw [Matrix.mul_add, x.left_eq, y.left_eq],
    by rw [Matrix.add_mul, x.right_eq, y.right_eq]⟩⟩

instance : Neg (CornerRing n e he) :=
  ⟨fun x => ⟨-x.val,
    by rw [Matrix.mul_neg, x.left_eq],
    by rw [Matrix.neg_mul, x.right_eq]⟩⟩

instance : Sub (CornerRing n e he) :=
  ⟨fun x y => ⟨x.val - y.val,
    by rw [Matrix.mul_sub, x.left_eq, y.left_eq],
    by rw [Matrix.sub_mul, x.right_eq, y.right_eq]⟩⟩

instance : Mul (CornerRing n e he) :=
  ⟨fun x y => ⟨x.val * y.val,
    by rw [← Matrix.mul_assoc, x.left_eq],
    by rw [Matrix.mul_assoc, y.right_eq]⟩⟩

instance : Ring (CornerRing n e he) where
  add_assoc x y z := by
    cases x; cases y; cases z
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr (add_assoc _ _ _)
  zero_add x := by
    cases x
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr (zero_add _)
  add_zero x := by
    cases x
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr (add_zero _)
  add_comm x y := by
    cases x; cases y
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr (add_comm _ _)
  neg_add_cancel x := by
    cases x
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr (neg_add_cancel _)
  sub_eq_add_neg x y := by
    cases x; cases y
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by
    cases x; cases y; cases z
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr (Matrix.mul_assoc _ _ _)
  one_mul x := by
    cases x with | mk v hl hr =>
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr hl
  mul_one x := by
    cases x with | mk v hl hr =>
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr hr
  zero_mul x := by
    cases x
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr (Matrix.zero_mul _)
  mul_zero x := by
    cases x
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr (Matrix.mul_zero _)
  left_distrib x y z := by
    cases x; cases y; cases z
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr (Matrix.mul_add _ _ _)
  right_distrib x y z := by
    cases x; cases y; cases z
    exact (CornerRing.mk.injEq _ _ _ _ _ _).mpr (Matrix.add_mul _ _ _)

end CornerInstances

/-- Full idempotent in M_n(R): M_n(R) * e * M_n(R) = M_n(R). -/
def IsFullIdempotent {R : Type} [Ring R] (n : ℕ) (e : Matrix (Fin n) (Fin n) R) : Prop :=
  e * e = e ∧
  ∃ (m : ℕ) (P Q : Fin m → Matrix (Fin n) (Fin n) R),
    Finset.univ.sum (fun i => P i * e * Q i) = 1

/--
Main theorem for MO-333761:
1. Exact quiver presentations of A1 = kQ/<ab - c^2, ba> and A2 = kQ/<ab - c^2, c^4, ba - bca>,
   with non-degeneracy of the socle basis elements bca and c^3.
2. Characteristic-2 isomorphism dichotomy:
   - if (2 : k) ≠ 0, then A2 ≃ₐ[k] A1 (explicit k-algebra isomorphism);
   - if (2 : k) = 0, then IsEmpty (AlgA1 k ≃+* AlgA2 k) (no ring isomorphism).
3. Exact socle equivalence over every field k (including characteristic 2):
   socQuotHom1 and socQuotHom2 are surjective k-algebra homomorphisms onto the common
   8-dimensional algebra SocQuot k whose kernels coincide with the intrinsic two-sided socles.
4. Full Morita non-equivalence in characteristic 2:
   for every field k with (2 : k) = 0, every n ≥ 1, and every full idempotent e in M_n(AlgA1 k),
   the Morita corner ring CornerRing n e he is not ring-isomorphic to AlgA2 k.
   By Auslander's bijection (ARS Theorem VI.5.7), this rules out any Morita equivalence
   (and hence any isomorphism) between the Auslander algebras B1 and B2 in characteristic 2.
-/
theorem main :
    (∀ (k : Type) [Field k],
      genE1₁ k + genE2₁ k = 1 ∧
      genE1₁ k * genE2₁ k = 0 ∧
      genE2₁ k * genE1₁ k = 0 ∧
      genA₁ k * genB₁ k = genC₁ k ^ 2 ∧
      genC₁ k ^ 4 = 0 ∧
      genB₁ k * genA₁ k = 0 ∧
      genB₁ k * genC₁ k * genA₁ k ≠ 0 ∧
      genC₁ k ^ 3 ≠ 0 ∧
      genE1₂ k + genE2₂ k = 1 ∧
      genE1₂ k * genE2₂ k = 0 ∧
      genE2₂ k * genE1₂ k = 0 ∧
      genA₂ k * genB₂ k = genC₂ k ^ 2 ∧
      genC₂ k ^ 4 = 0 ∧
      genB₂ k * genA₂ k = genB₂ k * genC₂ k * genA₂ k ∧
      genB₂ k * genC₂ k * genA₂ k ≠ 0 ∧
      genC₂ k ^ 3 ≠ 0) ∧
    (∀ (k : Type) [Field k],
      ((2 : k) ≠ 0 → Nonempty (AlgA2 k ≃ₐ[k] AlgA1 k)) ∧
      ((2 : k) = 0 → IsEmpty (AlgA1 k ≃+* AlgA2 k))) ∧
    (∀ (k : Type) [Field k],
      Function.Surjective (socQuotHom1 k) ∧
      (∀ x : AlgA1 k, socQuotHom1 k x = 0 ↔ InSoc (AlgA1 k) x) ∧
      Function.Surjective (socQuotHom2 k) ∧
      (∀ x : AlgA2 k, socQuotHom2 k x = 0 ↔ InSoc (AlgA2 k) x)) ∧
    (∀ (k : Type) [Field k], (2 : k) = 0 →
      ∀ (n : ℕ) (e : Matrix (Fin n) (Fin n) (AlgA1 k)) (hfull : IsFullIdempotent n e),
        IsEmpty (CornerRing n e hfull.1 ≃+* AlgA2 k)) := by
  sorry

end OMA.S_mo_333761
