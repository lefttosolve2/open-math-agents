import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_471764

universe u

class MyRing (R : Type u) extends Zero R, One R, Add R, Mul R, Neg R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_zero : ∀ a : R, a + 0 = a
  add_left_neg : ∀ a : R, (-a) + a = 0
  add_comm : ∀ a b : R, a + b = b + a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c

structure RightIdeal (R : Type u) [MyRing R] where
  carrier : R → Prop
  zero_mem : carrier 0
  add_mem : ∀ {a b : R}, carrier a → carrier b → carrier (a + b)
  mul_mem_right : ∀ {a r : R}, carrier a → carrier (a * r)

instance {R : Type u} [MyRing R] : Membership R (RightIdeal R) where
  mem I a := I.carrier a

instance {R : Type u} [MyRing R] : LE (RightIdeal R) where
  le I J := ∀ x : R, x ∈ I → x ∈ J

def botRightIdeal {R : Type u} [MyRing R] : RightIdeal R where
  carrier x := x = 0
  zero_mem := rfl
  add_mem {a b} ha hb := by rw [ha, hb]; exact MyRing.zero_add 0
  mul_mem_right {a r} ha := by
    rw [ha]
    have h : (0 : R) * r + (0 : R) * r = (0 : R) * r := by
      rw [← MyRing.right_distrib, MyRing.zero_add]
    have h2 : (-(0 * r)) + (0 * r + 0 * r) = (-(0 * r)) + 0 * r := congrArg (fun t => (-(0 * r)) + t) h
    rw [← MyRing.add_assoc, MyRing.add_left_neg, MyRing.zero_add] at h2
    exact h2

def topRightIdeal {R : Type u} [MyRing R] : RightIdeal R where
  carrier _ := True
  zero_mem := trivial
  add_mem _ _ := trivial
  mul_mem_right _ := trivial

def interRightIdeal {R : Type u} [MyRing R] (I J : RightIdeal R) : RightIdeal R where
  carrier x := x ∈ I ∧ x ∈ J
  zero_mem := ⟨I.zero_mem, J.zero_mem⟩
  add_mem ha hb := ⟨I.add_mem ha.1 hb.1, J.add_mem ha.2 hb.2⟩
  mul_mem_right ha := ⟨I.mul_mem_right ha.1, J.mul_mem_right ha.2⟩

def ran {R : Type u} [MyRing R] (y : R) : RightIdeal R where
  carrier x := y * x = 0
  zero_mem := by
    have h : y * 0 + y * 0 = y * 0 := by rw [← MyRing.left_distrib, MyRing.zero_add]
    have h2 : (-(y * 0)) + (y * 0 + y * 0) = (-(y * 0)) + y * 0 := congrArg (fun t => (-(y * 0)) + t) h
    rw [← MyRing.add_assoc, MyRing.add_left_neg, MyRing.zero_add] at h2
    exact h2
  add_mem {a b} ha hb := by
    rw [MyRing.left_distrib, ha, hb, MyRing.zero_add]
  mul_mem_right {a r} ha := by
    rw [← MyRing.mul_assoc, ha]
    have h : (0 : R) * r + (0 : R) * r = (0 : R) * r := by rw [← MyRing.right_distrib, MyRing.zero_add]
    have h2 : (-(0 * r)) + (0 * r + 0 * r) = (-(0 * r)) + 0 * r := congrArg (fun t => (-(0 * r)) + t) h
    rw [← MyRing.add_assoc, MyRing.add_left_neg, MyRing.zero_add] at h2
    exact h2

def IsEssential {R : Type u} [MyRing R] (A B : RightIdeal R) : Prop :=
  A ≤ B ∧ ∀ J : RightIdeal R, J ≤ B → J ≠ botRightIdeal → interRightIdeal A J ≠ botRightIdeal

def IsSemiprime (R : Type u) [MyRing R] : Prop :=
  ∀ J : RightIdeal R, (∀ x y : R, x ∈ J → y ∈ J → x * y = 0) → J = botRightIdeal

def IsRightNonsingular (R : Type u) [MyRing R] : Prop :=
  ∀ x : R, IsEssential (ran x) topRightIdeal → x = 0

def sumFin {R : Type u} [MyRing R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

def Independent {R : Type u} [MyRing R] {n : Nat} (J : Fin n → RightIdeal R) : Prop :=
  ∀ f : Fin n → R, (∀ i, f i ∈ J i) → sumFin n f = 0 → ∀ i, f i = 0

def HasFiniteRightUniformDim (R : Type u) [MyRing R] : Prop :=
  ∃ N : Nat, ∀ (n : Nat) (J : Fin n → RightIdeal R),
    (∀ i, J i ≠ botRightIdeal) → Independent J → n ≤ N

theorem main : ∀ (R : Type u) [MyRing R],
    IsSemiprime R →
    IsRightNonsingular R →
    HasFiniteRightUniformDim R →
    ∀ (I : RightIdeal R), I ≠ botRightIdeal →
    ∃ y : R, y ∈ I ∧ interRightIdeal I (ran y) = botRightIdeal := by
  sorry

end OMA.S_mo_471764
