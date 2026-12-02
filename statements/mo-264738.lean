import Mathlib
noncomputable section
namespace OMA.S_mo_264738
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def original (A : I → I → ℝ) (b c x : I → ℝ) :=
  (∀ i, x i ≠ 0) ∧ ∀ i, (∑ j, A i j*x j) + b i + c i/x i=0

/-- Rectangular multiparameter pencil, linear in the lifted vector v. -/
def kernelSystem (A : I → I → ℝ) (b c x : I → ℝ) (v : Finset I → ℝ) : Prop :=
  (∀ S j, j ∉ S → x j*v S = v (insert j S)) ∧
  ∀ S i, i ∈ S →
    (∑ j, A i j*(x j*v S)) + b i*v S + c i*v (S.erase i)=0

/-- Keep rows in S and replace the other rows by identity rows. -/
def block (A : I → I → ℝ) (S : Finset I) : Matrix I I ℝ :=
  fun i j => if i ∈ S then A i j else (1 : Matrix I I ℝ) i j

def selectRow (s t : Finset I) : ℝ := if s=t then 1 else 0

def rhs (b c : I → ℝ) (S : Finset I) : Matrix I (Finset I) ℝ :=
  fun i t => if i ∈ S then -(b i)*selectRow S t - c i*selectRow (S.erase i) t
    else selectRow (insert i S) t

def operator (A : I → I → ℝ) (b c : I → ℝ) (i : I) : Matrix (Finset I) (Finset I) ℝ :=
  fun S t => ((block A S)⁻¹ * rhs b c S) i t

def octic (t : ℝ) : ℝ :=
  2*t^8-14*t^7+37*t^6-49*t^5+48*t^4-50*t^3+31*t^2-9*t+1

def rowCycle (t y z : ℝ) : Prop := t ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
  t+y-3+1/t=0 ∧ y+z-4+1/y=0 ∧ z+t-5+1/z=0

/-- Complete kernel criterion for arbitrary matrices, fixed-matrix joint
eigenvalue solution when the principal blocks are invertible, and a real
three-coordinate instance whose first coordinate satisfies an explicit octic. -/
theorem main :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (A : I → I → ℝ) (b c x : I → ℝ),
      original A b c x ↔ (∀ i, x i ≠ 0) ∧
        ∃ v : Finset I → ℝ, v ≠ 0 ∧ kernelSystem A b c x v) ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I] (A : I → I → ℝ) (b c x : I → ℝ),
      (∀ S, IsUnit (block A S).det) → (original A b c x ↔ (∀ i, x i ≠ 0) ∧
        ∃ v : Finset I → ℝ, v ≠ 0 ∧ ∀ i, (operator A b c i).mulVec v = x i • v)) ∧
    (∀ t : ℝ, (∃ y z, rowCycle t y z) ↔ octic t=0) ∧
    (∃ t ∈ Set.Icc (3/7:ℝ) (1/2), ∃ y z, rowCycle t y z) := by
  sorry
end OMA.S_mo_264738
