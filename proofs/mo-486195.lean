import OMAStatements.S_mo_486195
import Mathlib.Tactic.NoncommRing

-- Problem: x^3 = x implies commutativity (MathOverflow 486195)
-- Upstream: formal-conjectures statements/mo-486195.lean (declaration OMA.S_mo_486195.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- The ring is reduced (a^2 = 0 ⇒ a = a^3 = 0), so idempotents are central, so every square is
-- central (y^4 = y^2). Expanding (x + x^2)^2 and (x + x^2)^3 shows 2x and 3x central.

namespace OMA.P486195

variable {R : Type} [Ring R]

/-- `c` is central. -/
def Cen (c : R) : Prop := ∀ z : R, c * z = z * c

theorem cen_add {a b : R} (ha : Cen a) (hb : Cen b) : Cen (a + b) := fun z => by
  rw [add_mul, mul_add, ha z, hb z]

theorem cen_sub {a b : R} (ha : Cen a) (hb : Cen b) : Cen (a - b) := fun z => by
  rw [sub_mul, mul_sub, ha z, hb z]

theorem cen_neg {a : R} (ha : Cen a) : Cen (-a) := fun z => by
  rw [neg_mul, mul_neg, ha z]

variable (h : ∀ x : R, x ^ 3 = x)
include h

theorem reduced {a : R} (ha : a * a = 0) : a = 0 := by
  have := h a
  rw [pow_succ, pow_two, ha, zero_mul] at this
  exact this.symm

theorem idem_cen {e : R} (he : e * e = e) : Cen e := by
  intro x
  have h1 : e * x * (1 - e) = 0 := by
    apply reduced h
    have : (e * x * (1 - e)) * (e * x * (1 - e)) = e * x * ((1 - e) * e) * x * (1 - e) := by
      noncomm_ring
    rw [this, sub_mul, one_mul, he, sub_self]
    simp
  have h2 : (1 - e) * x * e = 0 := by
    apply reduced h
    have : ((1 - e) * x * e) * ((1 - e) * x * e) = (1 - e) * x * (e * (1 - e)) * x * e := by
      noncomm_ring
    rw [this, mul_sub, mul_one, he, sub_self]
    simp
  have h1' : e * x = e * x * e := by
    rw [mul_sub, mul_one] at h1
    exact sub_eq_zero.1 h1
  have h2' : x * e = e * x * e := by
    rw [sub_mul, one_mul, sub_mul] at h2
    exact sub_eq_zero.1 h2
  rw [h1', h2']

theorem p4 (x : R) : x ^ 4 = x ^ 2 := by
  rw [pow_succ, h x, ← pow_two]

theorem p5 (x : R) : x ^ 5 = x := by
  rw [pow_succ, p4 h x, ← pow_succ, h x]

theorem p6 (x : R) : x ^ 6 = x ^ 2 := by
  rw [pow_succ, p5 h x, ← pow_two]

theorem sq_cen (y : R) : Cen (y ^ 2) := by
  apply idem_cen h
  rw [← pow_add, p4 h]

theorem x_cen (x : R) : Cen x := by
  have c2 := sq_cen h x
  have e2 : (x + x ^ 2) ^ 2 = x ^ 2 + x ^ 3 + x ^ 3 + x ^ 4 := by noncomm_ring
  rw [h x, p4 h x] at e2
  have h2x : x + x = (x + x ^ 2) ^ 2 - x ^ 2 - x ^ 2 := by rw [e2]; abel
  have c2x : Cen (x + x) := by
    rw [h2x]; exact cen_sub (cen_sub (sq_cen h _) c2) c2
  have e3 : (x + x ^ 2) ^ 3 = x ^ 3 + x ^ 4 + x ^ 4 + x ^ 4 + x ^ 5 + x ^ 5 + x ^ 5 + x ^ 6 := by
    noncomm_ring
  rw [h (x + x ^ 2), h x, p4 h x, p5 h x, p6 h x] at e3
  have h3x : x + x + x = -(x ^ 2 + x ^ 2 + x ^ 2) := by
    calc x + x + x = (x + x ^ 2 + x ^ 2 + x ^ 2 + x + x + x + x ^ 2) - (x + x ^ 2) -
          (x ^ 2 + x ^ 2 + x ^ 2) := by abel
      _ = -(x ^ 2 + x ^ 2 + x ^ 2) := by rw [← e3]; abel
  have c3x : Cen (x + x + x) := by
    rw [h3x]; exact cen_neg (cen_add (cen_add c2 c2) c2)
  have : x = (x + x + x) - (x + x) := by abel
  rw [this]
  exact cen_sub c3x c2x

end OMA.P486195

theorem OMA.solution : type_of% @OMA.S_mo_486195.main :=
  fun _ _ h x y => OMA.P486195.x_cen h x y
