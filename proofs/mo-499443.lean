import OMAStatements.S_mo_499443
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.IntervalCases

-- Problem: d(x,y) = |x - y| - 1 is a metric on a commutative ring (MathOverflow 499443)
-- Credit: @yhay81
-- |0| ≤ 1 and |r| ≤ 1 forces r = 0 (or R = 0); (-r)^k = 0 iff r^k = 0; and if a^m = 0, b^n = 0
-- then (a + b)^(m + n - 1) = 0, so |a + b| - 1 ≤ (|a| - 1) + (|b| - 1).

namespace OMA.P499443

open OMA.S_mo_499443

theorem class_le {R : Type} [CommRing R] {r : R} {k : ℕ} (h : r ^ k = 0) :
    nilpotencyClass r ≤ k := Nat.sInf_le h

theorem deg_of_nil {R : Type} [CommRing R] {r : R} (h : IsNilpotent r) :
    deg r = (nilpotencyClass r : ℕ∞) := by
  unfold deg; rw [if_pos h]

theorem deg_of_not_nil {R : Type} [CommRing R] {r : R} (h : ¬ IsNilpotent r) :
    deg r = ⊤ := by
  unfold deg; rw [if_neg h]

theorem neg_pow_eq_zero {R : Type} [CommRing R] (r : R) (k : ℕ) :
    (-r) ^ k = 0 ↔ r ^ k = 0 := by
  rw [neg_pow, ((isUnit_neg_one (α := R)).pow k).mul_right_eq_zero]

theorem deg_neg {R : Type} [CommRing R] (r : R) : deg (-r) = deg r := by
  by_cases h : IsNilpotent r
  · have h' : IsNilpotent (-r) := h.neg
    rw [deg_of_nil h, deg_of_nil h']
    congr 1
    unfold nilpotencyClass
    congr 1
    ext k
    exact neg_pow_eq_zero r k
  · have h' : ¬ IsNilpotent (-r) := fun hn => h (by simpa using hn.neg)
    rw [deg_of_not_nil h, deg_of_not_nil h']

end OMA.P499443

open OMA.S_mo_499443 OMA.P499443 in
theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold de
    constructor
    · intro h
      by_cases hn : IsNilpotent (x - y)
      · rw [deg_of_nil hn] at h
        have hle : nilpotencyClass (x - y) ≤ 1 := by
          have := (tsub_eq_zero_iff_le).1 h
          exact_mod_cast this
        have hp := pow_nilpotencyClass hn
        interval_cases hc : nilpotencyClass (x - y)
        · rw [pow_zero] at hp
          have : Subsingleton R := subsingleton_of_zero_eq_one hp.symm
          exact Subsingleton.elim x y
        · rw [pow_one] at hp
          exact sub_eq_zero.1 hp
      · rw [deg_of_not_nil hn, ENat.top_sub_one] at h
        exact absurd h ENat.top_ne_zero
    · intro h
      rw [h, sub_self, deg_of_nil IsNilpotent.zero]
      apply tsub_eq_zero_of_le
      exact_mod_cast class_le (k := 1) (by simp)
  · unfold de
    rw [← neg_sub, deg_neg]
  · unfold de
    by_cases ha : IsNilpotent (x - y)
    · by_cases hb : IsNilpotent (y - z)
      · have hp := (Commute.all (x - y) (y - z)).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
          (pow_nilpotencyClass ha) (pow_nilpotencyClass hb)
          (k := nilpotencyClass (x - y) + nilpotencyClass (y - z) - 1) (by omega)
        have e : x - y + (y - z) = x - z := by ring
        rw [e] at hp
        have hc : IsNilpotent (x - z) := ⟨_, hp⟩
        have hle := class_le hp
        rw [deg_of_nil ha, deg_of_nil hb, deg_of_nil hc]
        have h1 : ((nilpotencyClass (x - z) : ℕ) : ℕ∞) - 1 = ((nilpotencyClass (x - z) - 1 : ℕ) : ℕ∞) := by
          rw [ENat.coe_sub, Nat.cast_one]
        have h2 : ((nilpotencyClass (x - y) : ℕ) : ℕ∞) - 1 = ((nilpotencyClass (x - y) - 1 : ℕ) : ℕ∞) := by
          rw [ENat.coe_sub, Nat.cast_one]
        have h3 : ((nilpotencyClass (y - z) : ℕ) : ℕ∞) - 1 = ((nilpotencyClass (y - z) - 1 : ℕ) : ℕ∞) := by
          rw [ENat.coe_sub, Nat.cast_one]
        rw [h1, h2, h3]
        exact_mod_cast (by omega)
      · rw [deg_of_not_nil hb, ENat.top_sub_one, add_top]; exact le_top
    · rw [deg_of_not_nil ha, ENat.top_sub_one, top_add]; exact le_top
