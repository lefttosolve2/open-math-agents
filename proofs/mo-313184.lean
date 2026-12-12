import OMAStatements.S_mo_313184
import Mathlib

open OMA.S_mo_313184

theorem OMA.XA_eq : X_A = fun i j => if i = 1 ∧ j = 0 then 1 else 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl
theorem OMA.YA_eq : Y_A = fun i j => if i = 2 ∧ j = 0 then 1 else 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl
theorem OMA.XI_eq : X_I = fun i j => if i = 0 ∧ j = 1 then 1 else 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl
theorem OMA.YI_eq : Y_I = fun i j => if i = 0 ∧ j = 2 then 1 else 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem OMA.mA {m n p q : ℕ} (A : Fin m → Fin n → ℚ) (B : Fin n → Fin p → ℚ)
    (C : Fin p → Fin q → ℚ) :
    matMul m p q (matMul m n p A B) C = matMul m n q A (matMul n p q B C) :=
  Matrix.mul_assoc (A : Matrix (Fin m) (Fin n) ℚ) B C

theorem OMA.mSub {m n p : ℕ} (A : Fin m → Fin n → ℚ) (B C : Fin n → Fin p → ℚ) :
    matMul m n p A (B - C) = matMul m n p A B - matMul m n p A C := by
  funext i k; simp [matMul, mul_sub, Finset.sum_sub_distrib]
theorem OMA.subM {m n p : ℕ} (A B : Fin m → Fin n → ℚ) (C : Fin n → Fin p → ℚ) :
    matMul m n p (A - B) C = matMul m n p A C - matMul m n p B C := by
  funext i k; simp [matMul, sub_mul, Finset.sum_sub_distrib]
theorem OMA.mZ {m n p : ℕ} (A : Fin m → Fin n → ℚ) :
    matMul m n p A 0 = 0 := by
  funext i k; simp [matMul]
theorem OMA.zM {m n p : ℕ} (A : Fin n → Fin p → ℚ) :
    matMul m n p 0 A = 0 := by
  funext i k; simp [matMul]
theorem OMA.mOne {m n : ℕ} (A : Fin m → Fin n → ℚ) :
    matMul m n n A (fun i j => if i = j then 1 else 0) = A := by
  funext i k; simp [matMul]
theorem OMA.oneM {m n : ℕ} (A : Fin m → Fin n → ℚ) :
    matMul m m n (fun i j => if i = j then 1 else 0) A = A := by
  funext i k; simp [matMul]

def OMA.E11 : Fin 3 → Fin 3 → ℚ := fun i j => if i = 1 ∧ j = 1 then 1 else 0

theorem OMA.c1 : matMul 3 3 3 X_A OMA.E11 = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, OMA.XA_eq, OMA.E11]
theorem OMA.c2 : matMul 3 3 3 OMA.E11 X_I = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, OMA.XI_eq, OMA.E11]
theorem OMA.c3 : matMul 3 3 3 OMA.E11 Y_I = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, OMA.YI_eq, OMA.E11]
theorem OMA.c4 : matMul 3 3 3 Y_A OMA.E11 = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, OMA.YA_eq, OMA.E11]

theorem OMA.ns : ¬ ∃ S : Fin 3 → Fin 3 → ℚ,
    OMA.E11 = matMul 3 3 3 S X_I - matMul 3 3 3 X_A S ∧
    (0 : Fin 3 → Fin 3 → ℚ) = matMul 3 3 3 S Y_I - matMul 3 3 3 Y_A S := by
  rintro ⟨S, h1, h2⟩
  have a := congrFun (congrFun h1 1) 1
  have b := congrFun (congrFun h2 1) 2
  have c := congrFun (congrFun h2 2) 1
  simp [matMul, Fin.sum_univ_three, OMA.XA_eq, OMA.YA_eq, OMA.XI_eq, OMA.YI_eq, OMA.E11] at a b c
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_313184.main := by
  refine ⟨⟨fun a b c => ⟨?_, ?_, ?_⟩, fun a ha => ?_, fun a b ha hb => ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [algMul] <;> ring
  · funext i; fin_cases i <;> simp [algMul] <;> ring
  · funext i; fin_cases i <;> simp [algMul, algOne]
  · refine ⟨![1 / a 0, -a 1 / a 0 ^ 2, -a 2 / a 0 ^ 2], ?_⟩
    funext i; fin_cases i <;> simp [algMul, algOne] <;> field_simp <;> ring
  · funext i; fin_cases i <;> simp [algMul, ha, hb]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matMul, Fin.sum_univ_three, OMA.XA_eq, OMA.YA_eq]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matMul, Fin.sum_univ_three, OMA.XI_eq, OMA.YI_eq]
  · intro F G hF hG
    obtain ⟨h1, h2⟩ := hF
    have f1 := congrFun (congrFun h1 0) 1
    have f2 := congrFun (congrFun h1 0) 2
    have f3 := congrFun (congrFun h2 0) 1
    have f4 := congrFun (congrFun h2 0) 2
    have g1 := congrFun (congrFun hG 1) 1
    have g2 := congrFun (congrFun hG 1) 2
    have g3 := congrFun (congrFun hG 2) 2
    simp [matMul, Fin.sum_univ_three, OMA.XA_eq, OMA.YA_eq, OMA.XI_eq, OMA.YI_eq] at f1 f2 f3 f4
    simp [matMul, Fin.sum_univ_three, ← f1, ← f2, ← f3, ← f4] at g1 g2 g3
    rcases g2 with h | h <;> simp [h] at g1 g3
  · intro n XN YN _ CX CY hX hXY hYX hYY
    refine ⟨fun j k => if k = 1 then CX j 0 else if k = 2 then CY j 0 else 0, ?_, ?_⟩ <;>
      funext i k <;> fin_cases k <;>
    · have a := congrFun (congrFun hX i) 0
      have b := congrFun (congrFun hXY i) 0
      have c := congrFun (congrFun hYX i) 0
      have d := congrFun (congrFun hYY i) 0
      simp [matMul, Fin.sum_univ_three, OMA.XA_eq, OMA.YA_eq] at a b c d ⊢ <;> linarith
  · intro m XM YM _ CX CY hX hXY hYX hYY
    refine ⟨fun i k => if i = 1 then -CX 0 k else if i = 2 then -CY 0 k else 0, ?_, ?_⟩ <;>
      funext i k <;> fin_cases i <;>
    · have a := congrFun (congrFun hX 0) k
      have b := congrFun (congrFun hXY 0) k
      have c := congrFun (congrFun hYX 0) k
      have d := congrFun (congrFun hYY 0) k
      simp [matMul, Fin.sum_univ_three, OMA.XI_eq, OMA.YI_eq, Finset.sum_neg_distrib] at a b c d ⊢ <;> linarith
  · intro h
    exact OMA.ns (h OMA.E11 0 (by rw [OMA.c1, OMA.c2, add_zero])
      (by rw [OMA.c3, OMA.mZ, add_zero]) (by rw [OMA.c4, OMA.zM, add_zero])
      (by rw [OMA.mZ, OMA.zM, add_zero]))
  · rintro t XT YT ⟨iA, pA, ⟨hA1, hA2⟩, ⟨hA3, hA4⟩, hA5⟩ ⟨iI, pI, ⟨hI1, hI2⟩, ⟨hI3, hI4⟩, hI5⟩ hext
    have rA1 : ∀ {q : ℕ} (Z : Fin 3 → Fin q → ℚ), matMul t t q XT (matMul t 3 q iA Z) =
        matMul t 3 q iA (matMul 3 3 q X_A Z) := fun Z => by rw [← OMA.mA, ← hA1, OMA.mA]
    have rA2 : ∀ {q : ℕ} (Z : Fin 3 → Fin q → ℚ), matMul t t q YT (matMul t 3 q iA Z) =
        matMul t 3 q iA (matMul 3 3 q Y_A Z) := fun Z => by rw [← OMA.mA, ← hA2, OMA.mA]
    have rA3 : ∀ {q : ℕ} (Z : Fin t → Fin q → ℚ), matMul 3 t q pA (matMul t t q XT Z) =
        matMul 3 3 q X_A (matMul 3 t q pA Z) := fun Z => by rw [← OMA.mA, hA3, OMA.mA]
    have rA5 : ∀ {q : ℕ} (Z : Fin 3 → Fin q → ℚ), matMul 3 t q pA (matMul t 3 q iA Z) = Z :=
      fun Z => by rw [← OMA.mA, hA5, OMA.oneM]
    have rE1 : ∀ {q : ℕ} (Z : Fin 3 → Fin q → ℚ), matMul 3 3 q X_A (matMul 3 3 q OMA.E11 Z) = 0 :=
      fun Z => by rw [← OMA.mA, OMA.c1, OMA.zM]
    have rE2 : ∀ {q : ℕ} (Z : Fin 3 → Fin q → ℚ), matMul 3 3 q OMA.E11 (matMul 3 3 q X_I Z) = 0 :=
      fun Z => by rw [← OMA.mA, OMA.c2, OMA.zM]
    have rE3 : ∀ {q : ℕ} (Z : Fin 3 → Fin q → ℚ), matMul 3 3 q OMA.E11 (matMul 3 3 q Y_I Z) = 0 :=
      fun Z => by rw [← OMA.mA, OMA.c3, OMA.zM]
    have rE4 : ∀ {q : ℕ} (Z : Fin 3 → Fin q → ℚ), matMul 3 3 q Y_A (matMul 3 3 q OMA.E11 Z) = 0 :=
      fun Z => by rw [← OMA.mA, OMA.c4, OMA.zM]
    obtain ⟨S, hS1, hS2⟩ := hext (matMul t 3 t iA (matMul 3 3 t OMA.E11 pI)) 0
      (by simp only [OMA.mA, rA1, hI3, rE1, rE2, OMA.mZ, add_zero])
      (by simp only [OMA.mA, OMA.mZ, hI4, rE3, zero_add])
      (by simp only [OMA.mA, rA2, rE4, OMA.mZ, OMA.zM, add_zero])
      (by simp only [OMA.mZ, OMA.zM, add_zero])
    refine OMA.ns ⟨matMul 3 t 3 pA (matMul t t 3 S iI), ?_, ?_⟩
    · have k := congrArg (fun Z => matMul 3 t 3 pA (matMul t t 3 Z iI)) hS1
      simp only [OMA.mA, OMA.subM, OMA.mSub, rA5, hI5, OMA.mOne, ← hI1, rA3] at k
      simp only [OMA.mA]
      exact k
    · have k := congrArg (fun Z => matMul 3 t 3 pA (matMul t t 3 Z iI)) hS2
      have rA4 : ∀ {q : ℕ} (Z : Fin t → Fin q → ℚ), matMul 3 t q pA (matMul t t q YT Z) =
          matMul 3 3 q Y_A (matMul 3 t q pA Z) := fun Z => by rw [← OMA.mA, hA4, OMA.mA]
      simp only [OMA.mA, OMA.subM, OMA.mSub, OMA.zM, OMA.mZ, ← hI2, rA4] at k
      simp only [OMA.mA]
      exact k
