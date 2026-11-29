import OMAStatements.S_mo_55789
import Mathlib

namespace OMA.P55789

open OMA.S_mo_55789

theorem main : ∀ h g : ZMod 5 → ZMod 5 → ℚ,
    (∀ y x : ZMod 5, x ∈ ({3, 4} : Finset (ZMod 5)) → h x y = if x = y then 1 else 0) →
    (∀ y x : ZMod 5, x ∉ ({3, 4} : Finset (ZMod 5)) → h x y = (h (x + 1) y + h (x - 1) y) / 2) →
    (∀ y x : ZMod 5, x ∈ ({0, 1} : Finset (ZMod 5)) → g x y = if x = y then 1 else 0) →
    (∀ y x : ZMod 5, x ∉ ({0, 1} : Finset (ZMod 5)) → g x y = (g (x + 1) y + g (x - 1) y) / 2) →
    ∀ μ₁ μ₂ : ZMod 5 → ℚ,
      μ₁ 0 = 2 / 3 → μ₁ 1 = 1 / 3 → μ₂ 4 = 2 / 3 → μ₂ 3 = 1 / 3 →
      (∀ y ∈ ({3, 4} : Finset (ZMod 5)), ∑ x ∈ ({0, 1} : Finset (ZMod 5)), μ₁ x * h x y = μ₂ y) ∧
      (∀ y ∈ ({0, 1} : Finset (ZMod 5)), ∑ x ∈ ({3, 4} : Finset (ZMod 5)), μ₂ x * g x y = μ₁ y) := by
  intro h g hb hh gb gh μ₁ μ₂ a0 a1 b4 b3
  have d01 : (0 : ZMod 5) + 1 = 1 := by decide
  have d0m : (0 : ZMod 5) - 1 = 4 := by decide
  have d11 : (1 : ZMod 5) + 1 = 2 := by decide
  have d1m : (1 : ZMod 5) - 1 = 0 := by decide
  have d21 : (2 : ZMod 5) + 1 = 3 := by decide
  have d2m : (2 : ZMod 5) - 1 = 1 := by decide
  have d31 : (3 : ZMod 5) + 1 = 4 := by decide
  have d3m : (3 : ZMod 5) - 1 = 2 := by decide
  have d41 : (4 : ZMod 5) + 1 = 0 := by decide
  have d4m : (4 : ZMod 5) - 1 = 3 := by decide
  have n0 : (0 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) := by decide
  have n1 : (1 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) := by decide
  have n2 : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) := by decide
  have m3 : (3 : ZMod 5) ∈ ({3, 4} : Finset (ZMod 5)) := by decide
  have m4 : (4 : ZMod 5) ∈ ({3, 4} : Finset (ZMod 5)) := by decide
  have p2 : (2 : ZMod 5) ∉ ({0, 1} : Finset (ZMod 5)) := by decide
  have p3 : (3 : ZMod 5) ∉ ({0, 1} : Finset (ZMod 5)) := by decide
  have p4 : (4 : ZMod 5) ∉ ({0, 1} : Finset (ZMod 5)) := by decide
  have q0 : (0 : ZMod 5) ∈ ({0, 1} : Finset (ZMod 5)) := by decide
  have q1 : (1 : ZMod 5) ∈ ({0, 1} : Finset (ZMod 5)) := by decide
  have ne01 : (0 : ZMod 5) ≠ 1 := by decide
  have ne34 : (3 : ZMod 5) ≠ 4 := by decide
  constructor
  · intro y hy
    have hy' : y = 3 ∨ y = 4 := by simpa using hy
    rw [Finset.sum_pair ne01]
    rcases hy' with rfl | rfl
    · have e0 := hh 3 0 n0
      have e1 := hh 3 1 n1
      have e2 := hh 3 2 n2
      have b3' := hb 3 3 m3
      have b4' := hb 3 4 m4
      rw [d01, d0m] at e0
      rw [d11, d1m] at e1
      rw [d21, d2m] at e2
      rw [if_pos rfl] at b3'
      rw [if_neg (by decide)] at b4'
      rw [a0, a1, b3]
      linarith
    · have e0 := hh 4 0 n0
      have e1 := hh 4 1 n1
      have e2 := hh 4 2 n2
      have b3' := hb 4 3 m3
      have b4' := hb 4 4 m4
      rw [d01, d0m] at e0
      rw [d11, d1m] at e1
      rw [d21, d2m] at e2
      rw [if_neg (by decide)] at b3'
      rw [if_pos rfl] at b4'
      rw [a0, a1, b4]
      linarith
  · intro y hy
    have hy' : y = 0 ∨ y = 1 := by simpa using hy
    rw [Finset.sum_pair ne34]
    rcases hy' with rfl | rfl
    · have e2 := gh 0 2 p2
      have e3 := gh 0 3 p3
      have e4 := gh 0 4 p4
      have c0 := gb 0 0 q0
      have c1 := gb 0 1 q1
      rw [d21, d2m] at e2
      rw [d31, d3m] at e3
      rw [d41, d4m] at e4
      rw [if_pos rfl] at c0
      rw [if_neg (by decide)] at c1
      rw [b3, b4, a0]
      linarith
    · have e2 := gh 1 2 p2
      have e3 := gh 1 3 p3
      have e4 := gh 1 4 p4
      have c0 := gb 1 0 q0
      have c1 := gb 1 1 q1
      rw [d21, d2m] at e2
      rw [d31, d3m] at e3
      rw [d41, d4m] at e4
      rw [if_neg (by decide)] at c0
      rw [if_pos rfl] at c1
      rw [b3, b4, a1]
      linarith

end OMA.P55789

theorem OMA.solution : type_of% @OMA.S_mo_55789.main := OMA.P55789.main
