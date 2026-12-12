import OMAStatements.S_mo_313184
import Mathlib

/-!
Part 1 is componentwise algebra. A homomorphism `A → D(A)` has zero entries in the
`x, y` rows of its `x, y` columns, so its two last columns are multiples of the first basis
vector and it has no left inverse. `A` is free on `1`, so every cocycle `(C_X, C_Y)` with
source `A` is split by `S = (0, C_X e₀, C_Y e₀)`; dually `D(A)` has simple socle `1*` and
the cocycles into it are split by the rows `(0, -C_X₀, -C_Y₀)`. The cocycle `C_X = E₂₂`,
`C_Y = 0` from `D(A)` to `A` is not split. Finally, if `A` and `D(A)` are direct summands
of `T`, conjugating that cocycle by the inclusion and the projection gives a cocycle on `T`,
and projecting a splitting of it back splits the original one (matrix algebra).
-/

open OMA.S_mo_313184 in
theorem OMA.solution : type_of% @OMA.S_mo_313184.main := by
  have P5 : ¬ Ext1Zero 3 3 X_I Y_I X_A Y_A := by
    intro h
    obtain ⟨S, hS1, _⟩ := h (fun i k => if i = 2 ∧ k = 2 then (1 : ℚ) else 0) 0
      (by funext i k; fin_cases i <;> fin_cases k <;> decide +kernel)
      (by funext i k; fin_cases i <;> fin_cases k <;> decide +kernel)
      (by funext i k; fin_cases i <;> fin_cases k <;> decide +kernel)
      (by funext i k; fin_cases i <;> fin_cases k <;> decide +kernel)
    have := congrFun (congrFun hS1 2) 2
    simp [matMul, X_I, X_A] at this
  have L : ∀ (t : ℕ) (XT YT : Matrix (Fin t) (Fin t) ℚ) (XA YA XI YI : Matrix (Fin 3) (Fin 3) ℚ)
      (iA iI : Matrix (Fin t) (Fin 3) ℚ) (pA pI : Matrix (Fin 3) (Fin t) ℚ),
      iA * XA = XT * iA → iA * YA = YT * iA →
      pA * XT = XA * pA → pA * YT = YA * pA → pA * iA = 1 →
      iI * XI = XT * iI → iI * YI = YT * iI →
      pI * XT = XI * pI → pI * YT = YI * pI → pI * iI = 1 →
      (∀ C1 C2 : Matrix (Fin t) (Fin t) ℚ, XT * C1 + C1 * XT = 0 → XT * C2 + C1 * YT = 0 →
        YT * C1 + C2 * XT = 0 → YT * C2 + C2 * YT = 0 →
        ∃ S : Matrix (Fin t) (Fin t) ℚ, C1 = S * XT - XT * S ∧ C2 = S * YT - YT * S) →
      ∀ C1 C2 : Matrix (Fin 3) (Fin 3) ℚ, XA * C1 + C1 * XI = 0 → XA * C2 + C1 * YI = 0 →
        YA * C1 + C2 * XI = 0 → YA * C2 + C2 * YI = 0 →
        ∃ S : Matrix (Fin 3) (Fin 3) ℚ, C1 = S * XI - XA * S ∧ C2 = S * YI - YA * S := by
    intro t XT YT XA YA XI YI iA iI pA pI h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hT C1 C2 c1 c2 c3 c4
    have lift : ∀ (P Q : Matrix (Fin 3) (Fin 3) ℚ) (U V : Matrix (Fin t) (Fin t) ℚ)
        (U' V' : Matrix (Fin 3) (Fin 3) ℚ), iA * U' = U * iA → pI * V = V' * pI →
        U * (iA * P * pI) + iA * Q * pI * V = iA * (U' * P + Q * V') * pI := by
      intro P Q U V U' V' hU hV
      rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, ← hU,
        Matrix.mul_assoc (iA * Q), hV, ← Matrix.mul_assoc (iA * Q), Matrix.mul_assoc iA U' P,
        Matrix.mul_assoc iA Q V']
    have c1' : XT * (iA * C1 * pI) + iA * C1 * pI * XT = 0 := by
      rw [lift C1 C1 XT XT XA XI h1 h8, c1, Matrix.mul_zero, Matrix.zero_mul]
    have c2' : XT * (iA * C2 * pI) + iA * C1 * pI * YT = 0 := by
      rw [lift C2 C1 XT YT XA YI h1 h9, c2, Matrix.mul_zero, Matrix.zero_mul]
    have c3' : YT * (iA * C1 * pI) + iA * C2 * pI * XT = 0 := by
      rw [lift C1 C2 YT XT YA XI h2 h8, c3, Matrix.mul_zero, Matrix.zero_mul]
    have c4' : YT * (iA * C2 * pI) + iA * C2 * pI * YT = 0 := by
      rw [lift C2 C2 YT YT YA YI h2 h9, c4, Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨S, hS1, hS2⟩ := hT _ _ c1' c2' c3' c4'
    have back : ∀ P : Matrix (Fin 3) (Fin 3) ℚ, pA * (iA * P * pI) * iI = P := by
      intro P
      rw [← Matrix.mul_assoc pA, ← Matrix.mul_assoc pA, h5, Matrix.one_mul, Matrix.mul_assoc,
        h10, Matrix.mul_one]
    have down : ∀ (U : Matrix (Fin t) (Fin t) ℚ) (U' V' : Matrix (Fin 3) (Fin 3) ℚ),
        iI * V' = U * iI → pA * U = U' * pA →
        pA * (S * U - U * S) * iI = pA * S * iI * V' - U' * (pA * S * iI) := by
      intro U U' V' hi hp
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [hi, ← Matrix.mul_assoc pA U, hp, Matrix.mul_assoc U' pA]
    refine ⟨pA * S * iI, ?_, ?_⟩
    · calc C1 = pA * (iA * C1 * pI) * iI := (back C1).symm
        _ = pA * (S * XT - XT * S) * iI := by rw [hS1]
        _ = pA * S * iI * XI - XA * (pA * S * iI) := down XT XA XI h6 h3
    · calc C2 = pA * (iA * C2 * pI) * iI := (back C2).symm
        _ = pA * (S * YT - YT * S) * iI := by rw [hS2]
        _ = pA * S * iI * YI - YA * (pA * S * iI) := down YT YA YI h7 h4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, P5, ?_⟩
  · intro a b c
    refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i
    · show a 0 * b 0 * c 0 = a 0 * (b 0 * c 0)
      ring
    · show a 0 * b 0 * c 1 + (a 0 * b 1 + a 1 * b 0) * c 0 =
        a 0 * (b 0 * c 1 + b 1 * c 0) + a 1 * (b 0 * c 0)
      ring
    · show a 0 * b 0 * c 2 + (a 0 * b 2 + a 2 * b 0) * c 0 =
        a 0 * (b 0 * c 2 + b 2 * c 0) + a 2 * (b 0 * c 0)
      ring
    · show a 0 * b 0 = b 0 * a 0
      ring
    · show a 0 * b 1 + a 1 * b 0 = b 0 * a 1 + b 1 * a 0
      ring
    · show a 0 * b 2 + a 2 * b 0 = b 0 * a 2 + b 2 * a 0
      ring
    · show 1 * a 0 = a 0
      ring
    · show 1 * a 1 + 0 * a 0 = a 1
      ring
    · show 1 * a 2 + 0 * a 0 = a 2
      ring
  · intro a ha
    refine ⟨![(a 0)⁻¹, -(a 1) / (a 0) ^ 2, -(a 2) / (a 0) ^ 2], ?_⟩
    have hinv := mul_inv_cancel₀ ha
    funext i
    fin_cases i
    · show a 0 * (a 0)⁻¹ = 1
      exact hinv
    · show a 0 * (-(a 1) / (a 0) ^ 2) + a 1 * (a 0)⁻¹ = 0
      linear_combination (-(a 1) * (a 0)⁻¹) * hinv
    · show a 0 * (-(a 2) / (a 0) ^ 2) + a 2 * (a 0)⁻¹ = 0
      linear_combination (-(a 2) * (a 0)⁻¹) * hinv
  · intro a b ha hb
    funext i
    fin_cases i
    · show a 0 * b 0 = 0
      rw [ha, zero_mul]
    · show a 0 * b 1 + a 1 * b 0 = 0
      rw [ha, hb]
      ring
    · show a 0 * b 2 + a 2 * b 0 = 0
      rw [ha, hb]
      ring
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i k <;> fin_cases i <;> fin_cases k <;> decide +kernel
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i k <;> fin_cases i <;> fin_cases k <;> decide +kernel
  · rintro F G ⟨hX, hY⟩ hGF
    have f11 : F 1 1 = 0 := by
      have := congrFun (congrFun hX 1) 0
      simp [matMul, Fin.sum_univ_three, X_A, X_I] at this
      linarith
    have f21 : F 2 1 = 0 := by
      have := congrFun (congrFun hX 2) 0
      simp [matMul, Fin.sum_univ_three, X_A, X_I] at this
      linarith
    have f12 : F 1 2 = 0 := by
      have := congrFun (congrFun hY 1) 0
      simp [matMul, Fin.sum_univ_three, Y_A, Y_I] at this
      linarith
    have f22 : F 2 2 = 0 := by
      have := congrFun (congrFun hY 2) 0
      simp [matMul, Fin.sum_univ_three, Y_A, Y_I] at this
      linarith
    have c11 := congrFun (congrFun hGF 1) 1
    have c12 := congrFun (congrFun hGF 1) 2
    have c22 := congrFun (congrFun hGF 2) 2
    simp [matMul, Fin.sum_univ_three, f11, f21] at c11
    simp [matMul, Fin.sum_univ_three, f12, f22] at c12 c22
    rcases c12 with h | h
    · rw [h, zero_mul] at c11
      norm_num at c11
    · rw [h, mul_zero] at c22
      norm_num at c22
  · intro n X_N Y_N _ C_X C_Y h1 h2 h3 h4
    refine ⟨fun i k => ![0, C_X i 0, C_Y i 0] k, ?_, ?_⟩ <;> funext i k <;> fin_cases k
    · simp [matMul, Fin.sum_univ_three, X_A]
    · have g := congrFun (congrFun h1 i) 0
      simp [matMul, Fin.sum_univ_three, X_A] at g ⊢
      linarith
    · have g := congrFun (congrFun h2 i) 0
      simp [matMul, Fin.sum_univ_three, Y_A] at g
      simp [matMul, X_A]
      linarith
    · simp [matMul, Fin.sum_univ_three, Y_A]
    · have g := congrFun (congrFun h3 i) 0
      simp [matMul, Fin.sum_univ_three, X_A] at g
      simp [matMul, Y_A]
      linarith
    · have g := congrFun (congrFun h4 i) 0
      simp [matMul, Fin.sum_univ_three, Y_A] at g ⊢
      linarith
  · intro m X_M Y_M _ C_X C_Y h1 h2 h3 h4
    refine ⟨fun i k => ![0, -C_X 0 k, -C_Y 0 k] i, ?_, ?_⟩ <;> funext i k <;> fin_cases i
    · simp [matMul, Fin.sum_univ_three, X_I]
    · have g := congrFun (congrFun h1 0) k
      simp [matMul, Fin.sum_univ_three, X_I] at g ⊢
      linarith
    · have g := congrFun (congrFun h3 0) k
      simp [matMul, Fin.sum_univ_three, Y_I] at g
      simp [matMul, X_I]
      linarith
    · simp [matMul, Fin.sum_univ_three, Y_I]
    · have g := congrFun (congrFun h2 0) k
      simp [matMul, Fin.sum_univ_three, X_I] at g
      simp [matMul, Y_I]
      linarith
    · have g := congrFun (congrFun h4 0) k
      simp [matMul, Fin.sum_univ_three, Y_I] at g ⊢
      linarith
  · intro t X_T Y_T hA hI hT
    obtain ⟨ιA, πA, ⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hA
    obtain ⟨ιI, πI, ⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩ := hI
    apply P5
    intro C1 C2 c1 c2 c3 c4
    obtain ⟨S, hS1, hS2⟩ := L t X_T Y_T X_A Y_A X_I Y_I ιA ιI πA πI a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
      (fun D1 D2 d1 d2 d3 d4 => hT D1 D2 d1 d2 d3 d4) C1 C2 c1 c2 c3 c4
    exact ⟨S, hS1, hS2⟩
