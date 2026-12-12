import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1

def H1 : Prop :=
    let K := QuadraticAlgebra ℚ 1 1
    let f:K := ⟨0,1⟩
    ∀ x y:K, y^2=x*(x-1)*(x+f) → x=0 ∨ x=1 ∨ x= -f ∨ x=1+f ∨ x=1-f

def H2 : Prop :=
    let K := QuadraticAlgebra ℚ 1 1
    let f:K := ⟨0,1⟩
    let L := QuadraticAlgebra K (-1) (f-1)
    let e:L := ⟨0,1⟩
    let C (u v:ℤ) := ∃s:L,s^2=(u:L)+e*(v:L)
    ∀x y z:ℤ, x≠0 → y≠0 → z≠0 → IsCoprime x y → x^5+y^5=z^2 → C x y ∨ C y x

def H3 : Prop :=
    let K := QuadraticAlgebra ℚ 1 1
    let f:K := ⟨0,1⟩
    let L := QuadraticAlgebra K (-1) (f-1)
    let e:L := ⟨0,1⟩
    let C (u v:ℤ) := ∃s:L,s^2=(u:L)+e*(v:L)
    (∀ x y:K, y^2=x*(x-1)*(x+f) → x=0 ∨ x=1 ∨ x= -f ∨ x=1+f ∨ x=1-f) → ∀x y z:ℤ, x≠0 → y≠0 → z≠0 → IsCoprime x y → x^5+y^5=z^2 → ¬C x y

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro listed cover eliminate x y z xn yn zn cp eq
  rcases cover x y z xn yn zn cp eq with h|h
  · exact eliminate listed x y z xn yn zn cp eq h
  · exact eliminate listed y x z yn xn zn cp.symm ((add_comm ..).trans eq) h

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
