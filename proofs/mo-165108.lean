import OMAStatements.S_mo_165108
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_165108.main := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hprim : IsPrimitiveRoot w 3 := by
    simpa [w] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have hw3 : w ^ 3 = 1 := hprim.pow_eq_one
  have hne : w ≠ 1 := hprim.ne_one (by decide)
  have hquad : w ^ 2 + w + 1 = 0 := by
    have hprod : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      calc
        (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
        _ = 0 := by rw [hw3]; ring
    rcases mul_eq_zero.mp hprod with h | h
    · exact (sub_ne_zero.mpr hne h).elim
    · exact h
  have hcore (a b c : ℂ) :
      (a+b+c)*(a+w*b+w^2*c)*(a+w^2*b+w*c) =
        a^3+b^3+c^3-3*a*b*c := by
    calc
      (a+b+c)*(a+w*b+w^2*c)*(a+w^2*b+w*c) =
          (a^3+b^3+c^3-3*a*b*c) +
          (a+b+c)*(w^2+w+1)*
            (a*b+a*c+b^2*w-b^2+b*c*w^2-b*c*w+b*c+c^2*w-c^2) := by ring
      _ = a^3+b^3+c^3-3*a*b*c := by rw [hquad]; ring
  have hfactor (a b : ℂ) :
      (a+b)*(a+w*b)*(a+w^2*b) = a^3+b^3 := by
    convert hcore a b 0 using 1 <;> ring
  have hw4 : w ^ 4 = w := by
    calc
      w^4 = w^3*w := by ring
      _ = w := by rw [hw3]; ring
  have hw6 : w ^ 6 = 1 := by
    calc
      w^6 = (w^3)^2 := by ring
      _ = 1 := by rw [hw3]; ring
  have hprod (a z : ℂ) :
      ((Finset.univ : Finset (Fin 3)).prod (fun j => a + w^(j.val)*z)) = a^3+z^3 := by
    rw [Fin.prod_univ_three]
    norm_num
    simpa using hfactor a z
  intro x y z
  let A : ℂ := x^3+y^3+z^3
  let B : ℂ := 3*x^2*y
  let C : ℂ := 3*x*y^2
  have hA : (x+y)^3+z^3 = A+B+C := by dsimp [A,B,C]; ring
  have hB : (x+w*y)^3+z^3 = A+w*B+w^2*C := by
    calc
      (x+w*y)^3+z^3 =
          x^3+3*w*x^2*y+3*w^2*x*y^2+w^3*y^3+z^3 := by ring
      _ = A+w*B+w^2*C := by rw [hw3]; dsimp [A,B,C]; ring
  have hC : (x+w^2*y)^3+z^3 = A+w^2*B+w*C := by
    calc
      (x+w^2*y)^3+z^3 =
          x^3+3*w^2*x^2*y+3*w^4*x*y^2+w^6*y^3+z^3 := by ring
      _ = A+w^2*B+w*C := by rw [hw4,hw6]; dsimp [A,B,C]; ring
  have hmat :
      (∏ i : Fin 3, ∏ j : Fin 3,
        (x+w^(i.val)*y+w^(j.val)*z)) =
      ((x+y)^3+z^3)*((x+w*y)^3+z^3)*((x+w^2*y)^3+z^3) := by
    calc
      (∏ i : Fin 3, ∏ j : Fin 3,
        (x+w^(i.val)*y+w^(j.val)*z)) =
        ∏ i : Fin 3, ((x+w^(i.val)*y)^3+z^3) := by
          apply Finset.prod_congr rfl
          intro i hi
          simpa only [add_assoc] using hprod (x+w^(i.val)*y) z
      _ = _ := by
        rw [Fin.prod_univ_three]
        norm_num
  calc
    OMA.S_mo_165108.F (x^3) (y^3) (z^3) =
      A^3+B^3+C^3-3*A*B*C := by dsimp [OMA.S_mo_165108.F,A,B,C]; ring
    _ = (A+B+C)*(A+w*B+w^2*C)*(A+w^2*B+w*C) :=
      (hcore A B C).symm
    _ = ((x+y)^3+z^3)*((x+w*y)^3+z^3)*((x+w^2*y)^3+z^3) := by
      rw [hA,hB,hC]
    _ = (∏ i : Fin 3, ∏ j : Fin 3,
        (x+w^(i.val)*y+w^(j.val)*z)) := hmat.symm
