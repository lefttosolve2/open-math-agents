import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Int.DivMod

namespace OMA.S_mo_450153

-- Mathemologist, https://mathoverflow.net/q/450153 (CC BY-SA 4.0). We use the integer-lift presentation of
-- Connes and Consani, Cyclic structures and the topos of simplicial sets,
-- https://arxiv.org/abs/1309.0394.
-- In the cyclic category, lifts are identified up to adding a target period.
def period (n : ℕ) : ℤ := (n : ℤ) + 1

structure Lift (m n : ℕ) where
  toFun : ℤ → ℤ
  mono : Monotone toFun
  shift : ∀ x k : ℤ, toFun (x + period m * k) = toFun x + period n * k

-- In the slice over the singleton, choose the quotient map for each object.
-- Every arrow of this slice has a unique lift that commutes exactly with
-- those quotient maps, since a target-period shift changes the quotient by 1.
structure CutHom (m n : ℕ) extends Lift m n where
  comm : ∀ x : ℤ, toFun x / period n = x / period m

def CutHom.comp {l m n : ℕ} (f : CutHom l m) (g : CutHom m n) : CutHom l n where
  toFun := g.toFun ∘ f.toFun
  mono := g.mono.comp f.mono
  shift x k := by simp only [Function.comp_apply, f.shift, g.shift]
  comm x := by simp only [Function.comp_apply, f.comm, g.comm]


def Lift.comp {l m n : ℕ} (f : Lift l m) (g : Lift m n) : Lift l n where
  toFun := g.toFun ∘ f.toFun
  mono := g.mono.comp f.mono
  shift x k := by simp only [Function.comp_apply, f.shift, g.shift]

-- Connes and Consani, Definition 2.3. The objects are indexed by ℕ.
def liftSetoid (m n : ℕ) : Setoid (Lift m n) where
  r f g := ∃ k : ℤ, ∀ x : ℤ, f.toFun x = g.toFun x + period n * k
  iseqv := ⟨fun f => ⟨0, by simp⟩, by
    rintro f g ⟨k, hk⟩
    exact ⟨-k, fun x => by rw [hk x, Int.mul_neg, Int.add_neg_cancel_right]⟩, by
    rintro f g h ⟨k, hk⟩ ⟨j, hj⟩
    exact ⟨j + k, fun x => by rw [hk x, hj x, Int.mul_add, Int.add_assoc]⟩⟩

abbrev CyclicHom (m n : ℕ) := Quotient (liftSetoid m n)

def cycle {m n : ℕ} (f : Lift m n) : CyclicHom m n := Quotient.mk _ f

def CyclicHom.comp {l m n : ℕ} : CyclicHom l m → CyclicHom m n → CyclicHom l n :=
  Quotient.map₂ Lift.comp (by
    rintro f f' ⟨a, ha⟩ g g' ⟨b, hb⟩
    refine ⟨a + b, fun x => ?_⟩
    change g.toFun (f.toFun x) = g'.toFun (f'.toFun x) + period n * (a + b)
    rw [ha x, g.shift, hb (f'.toFun x), Int.mul_add]
    omega)

def translation (m : ℕ) (r : ℤ) : Lift m m where
  toFun x := x + r
  mono := fun _ _ h => Int.add_le_add_right h r
  shift x k := Int.add_right_comm x (period m * k) r

def CyclicHom.id (m : ℕ) : CyclicHom m m := cycle (translation m 0)

abbrev Rotation (m : ℕ) := { r : ℤ // 0 ≤ r ∧ r < period m }

def rotated {m n : ℕ} (f : CutHom m n) (r : Rotation m) : Lift m n :=
  (translation m r.val).comp f.toLift

-- The quotient maps represent all slice objects up to a rotation.
-- The arrows between them are exactly simplex arrows, with their composition.
theorem main :
    (∀ (m : ℕ) (f : Lift m 0), ∃ r : ℤ, 0 ≤ r ∧ r < period m ∧
      ∀ x : ℤ, f.toFun x = (x + r) / period m + f.toFun 0) ∧
    (∃ E : ∀ m n : ℕ, CutHom m n ≃ (Fin (m + 1) →o Fin (n + 1)),
      (∀ (m n : ℕ) (f : CutHom m n) (i : Fin (m + 1)),
        ((E m n f i).val : ℤ) = f.toFun i.val) ∧
      ∀ (l m n : ℕ) (f : CutHom l m) (g : CutHom m n) (i : Fin (l + 1)),
        E l n (f.comp g) i = E m n g (E l m f i)) ∧
    -- Proposition 2.4 (ii). A cut lift is determined by its simplex map above.
    -- Compose the rotated lifts and reduce again. For a composite lift F, the
    -- source rotation is found from the first increase of F(x) / period n
    -- on the integers 1 through period l. If that increase is at j, the
    -- rotation is period l - j. Subtract F(0) / period n target periods.
    (∃ N : ∀ m n : ℕ, CyclicHom m n ≃ (CutHom m n × Rotation m),
      (∀ (m n : ℕ) (f : CutHom m n) (r : Rotation m),
        N m n (cycle (rotated f r)) = (f, r)) ∧
      ∀ (l m n : ℕ) (f : CutHom l m) (r : Rotation l)
          (g : CutHom m n) (s : Rotation m),
        let p := N l n ((cycle (rotated f r)).comp (cycle (rotated g s)))
        let k := g.toFun (f.toFun r.val + s.val) / period n
        ∀ x : ℤ,
          g.toFun (f.toFun (x + r.val) + s.val) =
            p.1.toFun (x + p.2.val) + period n * k) ∧
    (∀ (m n : ℕ) (f : CyclicHom m n),
      (CyclicHom.id m).comp f = f ∧ f.comp (CyclicHom.id n) = f) ∧
    (∀ (l m n p : ℕ) (f : CyclicHom l m) (g : CyclicHom m n) (h : CyclicHom n p),
      (f.comp g).comp h = f.comp (g.comp h)) ∧
    (∀ (m : ℕ) (r s : ℤ), (cycle (translation m r)).comp (cycle (translation m s)) =
      cycle (translation m (r + s))) ∧
    (∀ (m : ℕ) (r k : ℤ),
      cycle (translation m (r + period m * k)) = cycle (translation m r)) := by
  sorry

end OMA.S_mo_450153
