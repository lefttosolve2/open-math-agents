import OMAStatements.S_mo_313184
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

open OMA.S_mo_313184

namespace OMA.P_mo_313184

open Matrix

lemma projective (n : ℕ) (X Y : Fin n → Fin n → ℚ) :
    Ext1Zero 3 n X_A Y_A X Y := by
  intro C D hxx hxy hyx hyy
  let S : Fin n → Fin 3 → ℚ := fun i => ![0, C i 0, D i 0]
  have hx i := congrFun (congrFun hxx i) 0
  have hxy' i := congrFun (congrFun hxy i) 0
  have hyx' i := congrFun (congrFun hyx i) 0
  have hy i := congrFun (congrFun hyy i) 0
  simp [matMul, Fin.sum_univ_three, X_A, Y_A] at hx hxy' hyx' hy
  refine ⟨S, ?_, ?_⟩ <;> funext i j <;> fin_cases j <;>
    simp [S, matMul, Fin.sum_univ_three, X_A, Y_A] <;>
    linarith [hx i, hxy' i, hyx' i, hy i]

lemma injective (m : ℕ) (X Y : Fin m → Fin m → ℚ) :
    Ext1Zero m 3 X Y X_I Y_I := by
  intro C D hxx hxy hyx hyy
  let S : Fin 3 → Fin m → ℚ := fun i j => ![0, -C 0 j, -D 0 j] i
  have hx j := congrFun (congrFun hxx 0) j
  have hxy' j := congrFun (congrFun hxy 0) j
  have hyx' j := congrFun (congrFun hyx 0) j
  have hy j := congrFun (congrFun hyy 0) j
  simp [matMul, Fin.sum_univ_three, X_I, Y_I] at hx hxy' hyx' hy
  refine ⟨S, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;>
    simp [S, matMul, Fin.sum_univ_three, X_I, Y_I, Finset.sum_neg_distrib, neg_mul] <;>
    linarith [hx j, hxy' j, hyx' j, hy j]

lemma noInverse (F G : Fin 3 → Fin 3 → ℚ)
    (h : isModHom 3 3 X_A Y_A X_I Y_I F) :
    matMul 3 3 3 G F ≠ (fun i j => if i = j then 1 else 0) := by
  intro eq
  have hx1 := congrFun (congrFun h.1 1) 0
  have hx2 := congrFun (congrFun h.1 2) 0
  have hy1 := congrFun (congrFun h.2 1) 0
  have hy2 := congrFun (congrFun h.2 2) 0
  simp [matMul, Fin.sum_univ_three, X_A, Y_A, X_I, Y_I] at hx1 hx2 hy1 hy2
  have e11 := congrFun (congrFun eq 1) 1
  have e12 := congrFun (congrFun eq 1) 2
  have e22 := congrFun (congrFun eq 2) 2
  simp only [matMul, Fin.sum_univ_three, hx1, hx2, hy1, hy2, mul_zero, add_zero,
    if_pos rfl, if_true, if_neg (by decide : (1 : Fin 3) ≠ 2)] at e11 e12 e22
  have contradiction : (0 : ℚ) = 1 := by
    linear_combination F 0 1 * (G 1 0 * e22 - G 2 0 * e12) + e11
  exact zero_ne_one contradiction

lemma nonsplit : ¬ Ext1Zero 3 3 X_I Y_I X_A Y_A := by
  intro h
  let C : Fin 3 → Fin 3 → ℚ := fun i j => if i = 1 ∧ j = 2 then 1 else 0
  have cocycle : ∀ i j : Fin 3,
      (matMul 3 3 3 X_A C + matMul 3 3 3 C X_I) i j = 0 ∧
      (matMul 3 3 3 X_A 0 + matMul 3 3 3 C Y_I) i j = 0 ∧
      (matMul 3 3 3 Y_A C + matMul 3 3 3 0 X_I) i j = 0 ∧
      (matMul 3 3 3 Y_A 0 + matMul 3 3 3 0 Y_I) i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [C, matMul, Fin.sum_univ_three, X_I, Y_I, X_A, Y_A]
  obtain ⟨S, hx, hy⟩ := h C 0
    (funext fun i => funext fun j => (cocycle i j).1)
    (funext fun i => funext fun j => (cocycle i j).2.1)
    (funext fun i => funext fun j => (cocycle i j).2.2.1)
    (funext fun i => funext fun j => (cocycle i j).2.2.2)
  have e12 := congrFun (congrFun hx 1) 2
  have e21 := congrFun (congrFun hx 2) 1
  have e22 := congrFun (congrFun hy 2) 2
  simp [C, matMul, Fin.sum_univ_three, X_I, Y_I, X_A, Y_A] at e12 e21 e22
  linarith

lemma liftCocycle {a b t : ℕ}
    (L : Matrix (Fin t) (Fin a) ℚ) (R : Matrix (Fin b) (Fin t) ℚ)
    (Z W : Matrix (Fin t) (Fin t) ℚ)
    (U : Matrix (Fin a) (Fin a) ℚ) (V : Matrix (Fin b) (Fin b) ℚ)
    (C D : Matrix (Fin a) (Fin b) ℚ)
    (hl : L * U = Z * L) (hr : R * W = V * R) (h : U * C + D * V = 0) :
    Z * (L * C * R) + L * D * R * W = 0 := calc
  _ = (Z * L) * C * R + (L * D) * (R * W) := by simp only [Matrix.mul_assoc]
  _ = L * (U * C + D * V) * R := by
    rw [← hl, hr, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

lemma restrictBoundary {a b t : ℕ}
    (L : Matrix (Fin t) (Fin a) ℚ) (P : Matrix (Fin a) (Fin t) ℚ)
    (J : Matrix (Fin t) (Fin b) ℚ) (R : Matrix (Fin b) (Fin t) ℚ)
    (Z : Matrix (Fin t) (Fin t) ℚ)
    (U : Matrix (Fin a) (Fin a) ℚ) (V : Matrix (Fin b) (Fin b) ℚ)
    (C : Matrix (Fin a) (Fin b) ℚ) (S : Matrix (Fin t) (Fin t) ℚ)
    (hp : P * Z = U * P) (hj : J * V = Z * J)
    (ha : P * L = 1) (hb : R * J = 1)
    (h : L * C * R = S * Z - Z * S) :
    C = (P * S * J) * V - U * (P * S * J) := calc
  C = P * (L * C * R) * J := by
    rw [← Matrix.mul_assoc P (L * C) R, ← Matrix.mul_assoc P L C,
      ha, Matrix.one_mul, Matrix.mul_assoc C R J, hb, Matrix.mul_one]
  _ = P * (S * Z - Z * S) * J := by rw [h]
  _ = P * S * (Z * J) - (P * Z) * S * J := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  _ = _ := by rw [← hj, hp]; simp only [Matrix.mul_assoc]

lemma eqOne {t : ℕ} (P : Matrix (Fin 3) (Fin t) ℚ) (L : Matrix (Fin t) (Fin 3) ℚ)
    (h : matMul 3 t 3 P L = fun i j => if i = j then 1 else 0) : P * L = 1 := h

lemma noRigid (t : ℕ) (X Y : Matrix (Fin t) (Fin t) ℚ)
    (ha : isDirectSummand 3 t X_A Y_A X Y)
    (hb : isDirectSummand 3 t X_I Y_I X Y) :
    ¬ Ext1Zero t t X Y X Y := by
  obtain ⟨L, P, ⟨lx, ly⟩, ⟨px, py⟩, eA⟩ := ha
  obtain ⟨J, R, ⟨jx, jy⟩, ⟨rx, ry⟩, eI⟩ := hb
  have eA' := eqOne P L eA
  have eI' := eqOne R J eI
  intro h
  apply nonsplit
  intro C D hxx hxy hyx hyy
  let C' := matMul t 3 t (matMul t 3 3 L C) R
  let D' := matMul t 3 t (matMul t 3 3 L D) R
  obtain ⟨S, sx, sy⟩ := h C' D'
    (liftCocycle L R X X X_A X_I C C lx rx hxx)
    (liftCocycle L R X Y X_A Y_I D C lx ry hxy)
    (liftCocycle L R Y X Y_A X_I C D ly rx hyx)
    (liftCocycle L R Y Y Y_A Y_I D D ly ry hyy)
  exact ⟨matMul 3 t 3 (matMul 3 t t P S) J,
    restrictBoundary L P J R X X_A X_I C S px jx eA' eI' sx,
    restrictBoundary L P J R Y Y_A Y_I D S py jy eA' eI' sy⟩

end OMA.P_mo_313184

open OMA.P_mo_313184

theorem OMA.solution : type_of% @OMA.S_mo_313184.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, noInverse, ?_, ?_, nonsplit, noRigid⟩
  · intro a b c
    refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [algMul, algOne] <;> ring
  · intro a h
    refine ⟨![ (a 0)⁻¹, -a 1 / a 0 ^ 2, -a 2 / a 0 ^ 2], ?_⟩
    funext i
    fin_cases i <;> simp [algMul, algOne, h] <;> field_simp <;> ring
  · intro a b ha hb
    funext i
    fin_cases i <;> simp [algMul, ha, hb]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matMul, Fin.sum_univ_three, X_A, Y_A]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matMul, Fin.sum_univ_three, X_I, Y_I]
  · intro n X Y _
    exact projective n X Y
  · intro m X Y _
    exact injective m X Y
