import OMAStatements.S_mo_160530
import Mathlib

namespace OMA.P_mo_160530
open OMA.S_mo_160530

def d (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) : ℤ :=
  sgn a0 * sgn b0 + sgn a1 * sgn b1 + sgn a2 * sgn b2 + sgn a3 * sgn b3

theorem dot_eq (r s : Fin 4 → Bool) :
    dot r s = d (r 0) (r 1) (r 2) (r 3) (s 0) (s 1) (s 2) (s 3) := by
  simp [dot, d, Fin.sum_univ_four]

theorem big1 : ∀ x0 x1 x2 x3 : Bool, ∃ r0 r1 r2 r3 : Bool,
    d r0 r1 r2 r3 x0 x1 x2 x3 = 0 := by decide +kernel

theorem big2 : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : Bool, d x0 x1 x2 x3 y0 y1 y2 y3 = 0 →
    ∃ r0 r1 r2 r3 : Bool, d r0 r1 r2 r3 x0 x1 x2 x3 = 0 ∧ d r0 r1 r2 r3 y0 y1 y2 y3 = 0 := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem big3 : ∀ x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : Bool, d x0 x1 x2 x3 y0 y1 y2 y3 = 0 →
    d x0 x1 x2 x3 z0 z1 z2 z3 = 0 → d y0 y1 y2 y3 z0 z1 z2 z3 = 0 →
    ∃ r0 r1 r2 r3 : Bool, d r0 r1 r2 r3 x0 x1 x2 x3 = 0 ∧ d r0 r1 r2 r3 y0 y1 y2 y3 = 0 ∧
      d r0 r1 r2 r3 z0 z1 z2 z3 = 0 := by
  decide +kernel

def H : Fin 4 → Fin 4 → Bool := ![![true, true, true, true], ![true, false, true, false],
  ![true, true, false, false], ![true, false, false, true]]

theorem big4 : ∀ r0 r1 r2 r3 : Bool, ¬ (d r0 r1 r2 r3 true true true true = 0 ∧
    d r0 r1 r2 r3 true false true false = 0 ∧ d r0 r1 r2 r3 true true false false = 0 ∧
    d r0 r1 r2 r3 true false false true = 0) := by
  decide +kernel

theorem H_ortho : Ortho H := by
  intro i j hij
  rw [dot_eq]
  fin_cases i <;> fin_cases j <;> simp_all [H, d, sgn]

end OMA.P_mo_160530

open OMA.S_mo_160530 OMA.P_mo_160530 in
theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  refine ⟨⟨H, H_ortho, ?_⟩, ?_⟩
  · rintro ⟨r, hr⟩
    have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
    rw [dot_eq] at h0 h1 h2 h3
    exact big4 (r 0) (r 1) (r 2) (r 3) ⟨by simpa [H] using h0, by simpa [H] using h1,
      by simpa [H] using h2, by simpa [H] using h3⟩
  · rintro m ⟨M, hO, hN⟩
    by_contra hm
    push Not at hm
    interval_cases m
    · exact hN ⟨fun _ => true, fun i => i.elim0⟩
    · obtain ⟨r0, r1, r2, r3, h⟩ := big1 (M 0 0) (M 0 1) (M 0 2) (M 0 3)
      apply hN
      refine ⟨![r0, r1, r2, r3], fun i => ?_⟩
      fin_cases i
      rw [dot_eq]; simpa using h
    · have o01 := hO 0 1 (by decide)
      rw [dot_eq] at o01
      obtain ⟨r0, r1, r2, r3, h, h'⟩ := big2 _ _ _ _ _ _ _ _ o01
      apply hN
      refine ⟨![r0, r1, r2, r3], fun i => ?_⟩
      fin_cases i <;> (rw [dot_eq]; simpa)
    · have o01 := hO 0 1 (by decide)
      have o02 := hO 0 2 (by decide)
      have o12 := hO 1 2 (by decide)
      rw [dot_eq] at o01 o02 o12
      obtain ⟨r0, r1, r2, r3, h, h', h''⟩ := big3 _ _ _ _ _ _ _ _ _ _ _ _ o01 o02 o12
      apply hN
      refine ⟨![r0, r1, r2, r3], fun i => ?_⟩
      fin_cases i <;> (rw [dot_eq]; simpa)
