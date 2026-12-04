import OMAStatements.S_mo_106899
import Mathlib.Tactic

/-!
Source: Marius Buliga, Computational complexity of multiplication in a nilpotent
group?, https://mathoverflow.net/questions/106899, and Henry Cohn's block
construction in comment 277265,
https://mathoverflow.net/questions/106899#comment277265_106899
(unrefereed forum discussion). The block construction is explicitly credited.
All upper-triangular, finite-sum and Lean assembly here is independently
authored. No external target Lean, merged code or other agent mathematical
note is used. Canonical statement by @yhay81.
This proves the complete registered three-block matrix identity, not a general
Carnot-group complexity result or a currently best multiplication exponent.
-/

namespace OwnUnitriangular
open OMA.S_mo_106899
lemma upperA {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    UnitUpper (liftA A) := by
  constructor
  · intro p q hpq
    rcases hpq with h | ⟨h,h2⟩
    · have hn : p.1 ≠ q.1 := ne_of_gt h
      have h01 : ¬(p.1=0 ∧ q.1=1) := by omega
      simp [liftA,hn,h01]
    · have hn : p.2 ≠ q.2 := ne_of_gt h2
      simp [liftA,h,hn]
  · intro p
    simp [liftA]
lemma upperB {R : Type} [CommRing R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    UnitUpper (liftB B) := by
  constructor
  · intro p q hpq
    rcases hpq with h | ⟨h,h2⟩
    · have hn : p.1 ≠ q.1 := ne_of_gt h
      have h12 : ¬(p.1=1 ∧ q.1=2) := by omega
      simp [liftB,hn,h12]
    · have hn : p.2 ≠ q.2 := ne_of_gt h2
      simp [liftB,h,hn]
  · intro p
    simp [liftB]
lemma whole : ∀ (R : Type) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R),
    UnitUpper (liftA A) ∧ UnitUpper (liftB B) ∧
      liftA A*liftB B=fun p q =>
        if p.1=q.1 then (if p.2=q.2 then 1 else 0)
        else if p.1=0 ∧ q.1=1 then A p.2 q.2
        else if p.1=1 ∧ q.1=2 then B p.2 q.2
        else if p.1=0 ∧ q.1=2 then (A*B) p.2 q.2 else 0 := by
  intro R _ n A B
  refine ⟨upperA A,upperB B,?_⟩
  funext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,liftA,liftB]
end OwnUnitriangular

theorem OMA.solution : type_of% @OMA.S_mo_106899.main := OwnUnitriangular.whole
