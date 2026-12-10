import OMAStatements.S_mo_218908
import Mathlib

open OMA.S_mo_218908

namespace OMA.P_mo_218908

def asRing {R : Type} (d : RingData R) (h : IsCommRing d) : CommRing R := by
  letI : Add R := ⟨d.add⟩
  letI : Mul R := ⟨d.mul⟩
  letI : Neg R := ⟨d.neg⟩
  letI : Zero R := ⟨d.zero⟩
  letI : One R := ⟨d.one⟩
  refine CommRing.ofMinimalAxioms ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rcases h with ⟨aa, za, az, ac, an, ma, om, mz, mc, rd⟩
  · exact aa
  · exact za
  · intro x
    exact (ac (d.neg x) x).trans (an x)
  · exact ma
  · exact mc
  · exact om
  · intro a b c
    change d.mul a (d.add b c) = d.add (d.mul a b) (d.mul a c)
    rw [mc a (d.add b c), rd, mc b a, mc c a]

def data (R : Type) [CommRing R] : RingData R :=
  ⟨0, 1, (· + ·), (- ·), (· * ·)⟩

theorem dx {R : Type} [CommRing R] (x y : R) :
    (fDual (data R) (x, 1) (y, 0)).2 = -(x*x + x*x + x*x) := by
  simp only [fDual, dualAdd, dualNeg, dualMul, data]
  ring

theorem dy {R : Type} [CommRing R] (x y : R) :
    (fDual (data R) (x, 0) (y, 1)).2 = y+y := by
  simp only [fDual, dualAdd, dualNeg, dualMul, data]
  ring

theorem char3 {R : Type} [CommRing R] (hc : ∀ z : R, z+z+z = 0) :
    (∀ x y : R, (fDual (data R) (x, 1) (y, 0)).2 = 0 ∧
      (fDual (data R) (x, 0) (y, 1)).2 = y+y) ∧
    ((1 : R) ≠ 0 → -(1 : R) ≠ 0) ∧
    (∀ a : R, fMap (data R) (-a) 0 = a*(a*a) ∧
       (fDual (data R) (-a, 1) (0, 0)).2 = 0 ∧
       (fDual (data R) (-a, 0) (0, 1)).2 = 0) := by
  have hx (x y : R) : (fDual (data R) (x, 1) (y, 0)).2 = 0 := by
    rw [dx, hc, neg_zero]
  refine ⟨fun x y => ⟨hx x y, dy x y⟩, ?_, ?_⟩
  · exact fun h => neg_ne_zero.mpr h
  · intro a
    refine ⟨?_, hx _ _, ?_⟩
    · simp only [fMap, data]
      ring
    · rw [dy, add_zero]

theorem char2 {R : Type} [CommRing R] (hc : ∀ z : R, z+z = 0) :
    (∀ x y : R, (fDual (data R) (x, 1) (y, 0)).2 = -(x*x) ∧
      (fDual (data R) (x, 0) (y, 1)).2 = 0) ∧
    (∀ b : R, fMap (data R) 0 b = b*b ∧
       (fDual (data R) (0, 1) (b, 0)).2 = 0 ∧
       (fDual (data R) (0, 0) (b, 1)).2 = 0) := by
  have hx (x y : R) : (fDual (data R) (x, 1) (y, 0)).2 = -(x*x) := by
    rw [dx, hc, zero_add]
  have hy (x y : R) : (fDual (data R) (x, 0) (y, 1)).2 = 0 := by
    rw [dy, hc]
  refine ⟨fun x y => ⟨hx x y, hy x y⟩, ?_⟩
  intro b
  refine ⟨?_, ?_, hy _ _⟩
  · simp only [fMap, data]
    ring
  · rw [hx, zero_mul, neg_zero]

end OMA.P_mo_218908

open OMA.P_mo_218908

theorem OMA.solution : type_of% @OMA.S_mo_218908.main := by
  have iz (x y : Int) : (-3 * (x*x) = 0 ∧ 2*y = 0) ↔ (x = 0 ∧ y = 0) := by
    simp [mul_eq_zero]
  refine ⟨⟨?_, iz, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y
    constructor <;> simp only [fDual, dualAdd, dualNeg, dualMul, intRing] <;> ring
  · intro t x y ht hxy hz
    rcases (iz x y).mp hz with ⟨rfl, rfl⟩
    apply ht
    simpa [fMap, intRing] using hxy.symm
  · intro R d hr hc
    letI : CommRing R := asRing d hr
    exact char3 hc
  · intro h
    have aux : ∀ a b c : Fin 3,
        a*a*c + (a*b+b*a)*b + (a*c+b*b+c*a)*a = 0 := by decide +kernel
    have hz : cubeCoeff2F3 h = 0 := aux (h 0) (h 1) (h 2)
    exact ⟨hz, by rw [hz]; decide⟩
  · intro R d hr hc
    letI : CommRing R := asRing d hr
    exact char2 hc
  · intro h
    have aux : ∀ a b c d : Fin 2,
        a*d+b*c+c*b+d*a = 0 := by decide +kernel
    have hz : sqCoeff3F2 h = 0 := aux (h 0) (h 1) (h 2) (h 3)
    exact ⟨hz, by rw [hz]; decide⟩
