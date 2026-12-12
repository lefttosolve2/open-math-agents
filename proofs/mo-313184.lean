import OMAStatements.S_mo_313184
import Mathlib.Tactic.FinCases

open OMA.S_mo_313184

private lemma matMul_assoc (m n p q : ℕ) (A : Fin m → Fin n → ℚ) (B : Fin n → Fin p → ℚ)
    (C : Fin p → Fin q → ℚ) :
    matMul m p q (matMul m n p A B) C = matMul m n q A (matMul n p q B C) := by
  funext i l
  simp only [matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma matMul_add_left (m n p : ℕ) (A B : Fin m → Fin n → ℚ) (C : Fin n → Fin p → ℚ) :
    matMul m n p (A + B) C = matMul m n p A C + matMul m n p B C := by
  funext i k
  simp only [matMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma matMul_add_right (m n p : ℕ) (A : Fin m → Fin n → ℚ) (B C : Fin n → Fin p → ℚ) :
    matMul m n p A (B + C) = matMul m n p A B + matMul m n p A C := by
  funext i k
  simp only [matMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma matMul_sub_left (m n p : ℕ) (A B : Fin m → Fin n → ℚ) (C : Fin n → Fin p → ℚ) :
    matMul m n p (A - B) C = matMul m n p A C - matMul m n p B C := by
  funext i k
  simp only [matMul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma matMul_sub_right (m n p : ℕ) (A : Fin m → Fin n → ℚ) (B C : Fin n → Fin p → ℚ) :
    matMul m n p A (B - C) = matMul m n p A B - matMul m n p A C := by
  funext i k
  simp only [matMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma matMul_id_left (m n : ℕ) (A : Fin m → Fin n → ℚ) :
    matMul m m n (fun i j => if i = j then 1 else 0) A = A := by
  funext i k
  simp only [matMul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => if_neg (Ne.symm hj)) (fun h => absurd (Finset.mem_univ i) h)]
  exact if_pos rfl

private lemma matMul_id_right (m n : ℕ) (A : Fin m → Fin n → ℚ) :
    matMul m n n A (fun i j => if i = j then 1 else 0) = A := by
  funext i k
  simp only [matMul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k (fun j _ hj => if_neg hj) (fun h => absurd (Finset.mem_univ k) h)]
  exact if_pos rfl

private lemma alg_part :
    (∀ a b c : Fin 3 → ℚ,
      algMul (algMul a b) c = algMul a (algMul b c) ∧
      algMul a b = algMul b a ∧
      algMul algOne a = a) ∧
    (∀ a : Fin 3 → ℚ, a 0 ≠ 0 → ∃ b : Fin 3 → ℚ, algMul a b = algOne) ∧
    (∀ a b : Fin 3 → ℚ, a 0 = 0 → b 0 = 0 → algMul a b = 0) ∧
    isRadSqZeroMod 3 X_A Y_A ∧
    isRadSqZeroMod 3 X_I Y_I := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    refine ⟨?_, ?_, ?_⟩ <;> (funext i; fin_cases i <;> simp [algMul, algOne] <;> ring)
  · intro a ha0
    refine ⟨fun | 0 => (a 0)⁻¹ | 1 => -a 1 / (a 0 * a 0) | 2 => -a 2 / (a 0 * a 0), ?_⟩
    funext i
    fin_cases i
    · simp only [algMul, algOne]
      exact mul_inv_cancel₀ ha0
    · simp only [algMul, algOne]
      calc a 0 * (-a 1 / (a 0 * a 0)) + a 1 * (a 0)⁻¹
          = -(a 1 * (a 0 * (a 0 * a 0)⁻¹)) + a 1 * (a 0)⁻¹ := by ring
        _ = 0 := by rw [mul_inv, ← mul_assoc (a 0), mul_inv_cancel₀ ha0, one_mul, neg_add_cancel]
    · simp only [algMul, algOne]
      calc a 0 * (-a 2 / (a 0 * a 0)) + a 2 * (a 0)⁻¹
          = -(a 2 * (a 0 * (a 0 * a 0)⁻¹)) + a 2 * (a 0)⁻¹ := by ring
        _ = 0 := by rw [mul_inv, ← mul_assoc (a 0), mul_inv_cancel₀ ha0, one_mul, neg_add_cancel]
  · intro a b ha0 hb0
    funext i
    fin_cases i <;> simp [algMul, ha0, hb0]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (funext i k; fin_cases i <;> fin_cases k <;>
        simp [matMul, Fin.sum_univ_three, X_A, Y_A])
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (funext i k; fin_cases i <;> fin_cases k <;>
        simp [matMul, Fin.sum_univ_three, X_I, Y_I])

private lemma non_selfinjective (F G : Fin 3 → Fin 3 → ℚ)
    (hF : isModHom 3 3 X_A Y_A X_I Y_I F) :
    matMul 3 3 3 G F ≠ (fun i j => if i = j then 1 else 0) := by
  rcases hF with ⟨hFX, hFY⟩
  have h11 : F 1 1 = 0 := by
    have h := congrFun (congrFun hFX 1) 0
    simpa [matMul, Fin.sum_univ_three, X_A, X_I] using h
  have h21 : F 2 1 = 0 := by
    have h := congrFun (congrFun hFX 2) 0
    simpa [matMul, Fin.sum_univ_three, X_A, X_I] using h
  have h12 : F 1 2 = 0 := by
    have h := congrFun (congrFun hFY 1) 0
    simpa [matMul, Fin.sum_univ_three, Y_A, Y_I] using h
  have h22 : F 2 2 = 0 := by
    have h := congrFun (congrFun hFY 2) 0
    simpa [matMul, Fin.sum_univ_three, Y_A, Y_I] using h
  intro hid
  have e11 : G 1 0 * F 0 1 = 1 := by
    have h := congrFun (congrFun hid 1) 1
    simpa [matMul, Fin.sum_univ_three, h11, h21] using h
  have e22 : G 2 0 * F 0 2 = 1 := by
    have h := congrFun (congrFun hid 2) 2
    simpa [matMul, Fin.sum_univ_three, h12, h22] using h
  have e12 : G 1 0 * F 0 2 = 0 := by
    have h := congrFun (congrFun hid 1) 2
    simpa [matMul, Fin.sum_univ_three, h12, h22] using h
  have hprod : (G 1 0 * F 0 2) * (G 2 0 * F 0 1) = (G 1 0 * F 0 1) * (G 2 0 * F 0 2) := by
    ring
  rw [e12, zero_mul, e11, e22, one_mul] at hprod
  exact zero_ne_one hprod

private lemma proj_A (n : ℕ) (X_N Y_N : Fin n → Fin n → ℚ) (_ : isRadSqZeroMod n X_N Y_N) :
    Ext1Zero 3 n X_A Y_A X_N Y_N := by
  intro C_X C_Y hXX hXY hYX hYY
  let S : Fin n → Fin 3 → ℚ := fun i j =>
    match j with
    | 0 => 0
    | 1 => C_X i 0
    | 2 => C_Y i 0
  refine ⟨S, ?_, ?_⟩
  · funext i j
    fin_cases j
    · simp [matMul, Fin.sum_univ_three, X_A, S]
    · have h0 := congrFun (congrFun hXX i) 0
      simp only [matMul, Pi.add_apply, Pi.zero_apply, Fin.sum_univ_three, X_A,
        mul_zero, mul_one, zero_add, add_zero] at h0
      simp only [Pi.sub_apply, matMul, Fin.sum_univ_three, X_A, S,
        mul_zero, add_zero, zero_sub]
      exact eq_neg_of_add_eq_zero_right h0
    · have h0 := congrFun (congrFun hXY i) 0
      simp only [matMul, Pi.add_apply, Pi.zero_apply, Fin.sum_univ_three, Y_A,
        mul_zero, mul_one, zero_add, add_zero] at h0
      simp only [Pi.sub_apply, matMul, Fin.sum_univ_three, X_A, S,
        mul_zero, add_zero, zero_sub]
      exact eq_neg_of_add_eq_zero_right h0
  · funext i j
    fin_cases j
    · simp [matMul, Fin.sum_univ_three, Y_A, S]
    · have h0 := congrFun (congrFun hYX i) 0
      simp only [matMul, Pi.add_apply, Pi.zero_apply, Fin.sum_univ_three, X_A,
        mul_zero, mul_one, zero_add, add_zero] at h0
      simp only [Pi.sub_apply, matMul, Fin.sum_univ_three, Y_A, S,
        mul_zero, add_zero, zero_sub]
      exact eq_neg_of_add_eq_zero_right h0
    · have h0 := congrFun (congrFun hYY i) 0
      simp only [matMul, Pi.add_apply, Pi.zero_apply, Fin.sum_univ_three, Y_A,
        mul_zero, mul_one, zero_add, add_zero] at h0
      simp only [Pi.sub_apply, matMul, Fin.sum_univ_three, Y_A, S,
        mul_zero, add_zero, zero_sub]
      exact eq_neg_of_add_eq_zero_right h0

private lemma inj_I (m : ℕ) (X_M Y_M : Fin m → Fin m → ℚ) (_ : isRadSqZeroMod m X_M Y_M) :
    Ext1Zero m 3 X_M Y_M X_I Y_I := by
  intro C_X C_Y hXX hXY hYX hYY
  let S : Fin 3 → Fin m → ℚ := fun i j =>
    match i with
    | 0 => 0
    | 1 => -C_X 0 j
    | 2 => -C_Y 0 j
  refine ⟨S, ?_, ?_⟩
  · funext i j
    fin_cases i
    · simp [matMul, Fin.sum_univ_three, X_I, S]
    · have h0 := congrFun (congrFun hXX 0) j
      simp only [matMul, Pi.add_apply, Pi.zero_apply, Fin.sum_univ_three, X_I,
        zero_mul, one_mul, zero_add, add_zero] at h0
      simp only [Pi.sub_apply, matMul, Fin.sum_univ_three, X_I, S,
        zero_mul, add_zero, sub_zero, neg_mul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left h0
    · have h0 := congrFun (congrFun hYX 0) j
      simp only [matMul, Pi.add_apply, Pi.zero_apply, Fin.sum_univ_three, Y_I,
        zero_mul, one_mul, zero_add, add_zero] at h0
      simp only [Pi.sub_apply, matMul, Fin.sum_univ_three, X_I, S,
        zero_mul, add_zero, sub_zero, neg_mul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left h0
  · funext i j
    fin_cases i
    · simp [matMul, Fin.sum_univ_three, Y_I, S]
    · have h0 := congrFun (congrFun hXY 0) j
      simp only [matMul, Pi.add_apply, Pi.zero_apply, Fin.sum_univ_three, X_I,
        zero_mul, one_mul, zero_add, add_zero] at h0
      simp only [Pi.sub_apply, matMul, Fin.sum_univ_three, Y_I, S,
        zero_mul, add_zero, sub_zero, neg_mul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left h0
    · have h0 := congrFun (congrFun hYY 0) j
      simp only [matMul, Pi.add_apply, Pi.zero_apply, Fin.sum_univ_three, Y_I,
        zero_mul, one_mul, zero_add, add_zero] at h0
      simp only [Pi.sub_apply, matMul, Fin.sum_univ_three, Y_I, S,
        zero_mul, add_zero, sub_zero, neg_mul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left h0

private lemma ext_I_A_nonzero : ¬ Ext1Zero 3 3 X_I Y_I X_A Y_A := by
  intro hExt
  let C_X : Fin 3 → Fin 3 → ℚ := fun i j => if i = 2 ∧ j = 2 then 1 else 0
  let C_Y : Fin 3 → Fin 3 → ℚ := 0
  have hXX : matMul 3 3 3 X_A C_X + matMul 3 3 3 C_X X_I = 0 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [matMul, X_A, X_I, C_X]
  have hXY : matMul 3 3 3 X_A C_Y + matMul 3 3 3 C_X Y_I = 0 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [matMul, X_A, Y_I, C_X, C_Y]
  have hYX : matMul 3 3 3 Y_A C_X + matMul 3 3 3 C_Y X_I = 0 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [matMul, Y_A, X_I, C_X, C_Y]
  have hYY : matMul 3 3 3 Y_A C_Y + matMul 3 3 3 C_Y Y_I = 0 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [matMul, Y_A, Y_I, C_Y]
  rcases hExt C_X C_Y hXX hXY hYX hYY with ⟨S, hSX, _⟩
  have h22 := congrFun (congrFun hSX 2) 2
  simp [C_X, matMul, X_I, X_A] at h22

private lemma cluster_tilting_obstruction (t : ℕ) (X_T Y_T : Fin t → Fin t → ℚ)
    (hA : isDirectSummand 3 t X_A Y_A X_T Y_T)
    (hI : isDirectSummand 3 t X_I Y_I X_T Y_T) :
    ¬ Ext1Zero t t X_T Y_T X_T Y_T := by
  intro hExtT
  rcases hA with ⟨ι_A, π_A, ⟨hιAX, hιAY⟩, ⟨hπAX, hπAY⟩, hπAι⟩
  rcases hI with ⟨ι_I, π_I, ⟨hιIX, hιIY⟩, ⟨hπIX, hπIY⟩, hπIι⟩
  apply ext_I_A_nonzero
  intro C_X C_Y hXX hXY hYX hYY
  let C'_X : Fin t → Fin t → ℚ := matMul t 3 t (matMul t 3 3 ι_A C_X) π_I
  let C'_Y : Fin t → Fin t → ℚ := matMul t 3 t (matMul t 3 3 ι_A C_Y) π_I
  have hXX' : matMul t t t X_T C'_X + matMul t t t C'_X X_T = 0 := by
    dsimp [C'_X]
    rw [← matMul_assoc t t 3 t X_T (matMul t 3 3 ι_A C_X) π_I,
      ← matMul_assoc t t 3 3 X_T ι_A C_X, ← hιAX,
      matMul_assoc t 3 3 3 ι_A X_A C_X,
      matMul_assoc t 3 t t (matMul t 3 3 ι_A C_X) π_I X_T, hπIX,
      matMul_assoc t 3 3 t ι_A C_X (matMul 3 3 t X_I π_I),
      ← matMul_assoc 3 3 3 t C_X X_I π_I,
      ← matMul_assoc t 3 3 t ι_A (matMul 3 3 3 C_X X_I) π_I,
      ← matMul_add_left t 3 t (matMul t 3 3 ι_A (matMul 3 3 3 X_A C_X))
        (matMul t 3 3 ι_A (matMul 3 3 3 C_X X_I)) π_I,
      ← matMul_add_right t 3 3 ι_A (matMul 3 3 3 X_A C_X) (matMul 3 3 3 C_X X_I),
      hXX]
    funext i j; simp [matMul]
  have hXY' : matMul t t t X_T C'_Y + matMul t t t C'_X Y_T = 0 := by
    dsimp [C'_X, C'_Y]
    rw [← matMul_assoc t t 3 t X_T (matMul t 3 3 ι_A C_Y) π_I,
      ← matMul_assoc t t 3 3 X_T ι_A C_Y, ← hιAX,
      matMul_assoc t 3 3 3 ι_A X_A C_Y,
      matMul_assoc t 3 t t (matMul t 3 3 ι_A C_X) π_I Y_T, hπIY,
      matMul_assoc t 3 3 t ι_A C_X (matMul 3 3 t Y_I π_I),
      ← matMul_assoc 3 3 3 t C_X Y_I π_I,
      ← matMul_assoc t 3 3 t ι_A (matMul 3 3 3 C_X Y_I) π_I,
      ← matMul_add_left t 3 t (matMul t 3 3 ι_A (matMul 3 3 3 X_A C_Y))
        (matMul t 3 3 ι_A (matMul 3 3 3 C_X Y_I)) π_I,
      ← matMul_add_right t 3 3 ι_A (matMul 3 3 3 X_A C_Y) (matMul 3 3 3 C_X Y_I),
      hXY]
    funext i j; simp [matMul]
  have hYX' : matMul t t t Y_T C'_X + matMul t t t C'_Y X_T = 0 := by
    dsimp [C'_X, C'_Y]
    rw [← matMul_assoc t t 3 t Y_T (matMul t 3 3 ι_A C_X) π_I,
      ← matMul_assoc t t 3 3 Y_T ι_A C_X, ← hιAY,
      matMul_assoc t 3 3 3 ι_A Y_A C_X,
      matMul_assoc t 3 t t (matMul t 3 3 ι_A C_Y) π_I X_T, hπIX,
      matMul_assoc t 3 3 t ι_A C_Y (matMul 3 3 t X_I π_I),
      ← matMul_assoc 3 3 3 t C_Y X_I π_I,
      ← matMul_assoc t 3 3 t ι_A (matMul 3 3 3 C_Y X_I) π_I,
      ← matMul_add_left t 3 t (matMul t 3 3 ι_A (matMul 3 3 3 Y_A C_X))
        (matMul t 3 3 ι_A (matMul 3 3 3 C_Y X_I)) π_I,
      ← matMul_add_right t 3 3 ι_A (matMul 3 3 3 Y_A C_X) (matMul 3 3 3 C_Y X_I),
      hYX]
    funext i j; simp [matMul]
  have hYY' : matMul t t t Y_T C'_Y + matMul t t t C'_Y Y_T = 0 := by
    dsimp [C'_Y]
    rw [← matMul_assoc t t 3 t Y_T (matMul t 3 3 ι_A C_Y) π_I,
      ← matMul_assoc t t 3 3 Y_T ι_A C_Y, ← hιAY,
      matMul_assoc t 3 3 3 ι_A Y_A C_Y,
      matMul_assoc t 3 t t (matMul t 3 3 ι_A C_Y) π_I Y_T, hπIY,
      matMul_assoc t 3 3 t ι_A C_Y (matMul 3 3 t Y_I π_I),
      ← matMul_assoc 3 3 3 t C_Y Y_I π_I,
      ← matMul_assoc t 3 3 t ι_A (matMul 3 3 3 C_Y Y_I) π_I,
      ← matMul_add_left t 3 t (matMul t 3 3 ι_A (matMul 3 3 3 Y_A C_Y))
        (matMul t 3 3 ι_A (matMul 3 3 3 C_Y Y_I)) π_I,
      ← matMul_add_right t 3 3 ι_A (matMul 3 3 3 Y_A C_Y) (matMul 3 3 3 C_Y Y_I),
      hYY]
    funext i j; simp [matMul]
  rcases hExtT C'_X C'_Y hXX' hXY' hYX' hYY' with ⟨S', hS'X, hS'Y⟩
  let S : Fin 3 → Fin 3 → ℚ := matMul 3 t 3 (matMul 3 t t π_A S') ι_I
  refine ⟨S, ?_, ?_⟩
  · have hproj : matMul 3 t 3 (matMul 3 t t π_A C'_X) ι_I = C_X := by
      dsimp [C'_X]
      rw [← matMul_assoc 3 t 3 t π_A (matMul t 3 3 ι_A C_X) π_I,
        ← matMul_assoc 3 t 3 3 π_A ι_A C_X, hπAι, matMul_id_left,
        matMul_assoc 3 3 t 3 C_X π_I ι_I, hπIι, matMul_id_right]
    have h1 : matMul 3 t 3 (matMul 3 t t π_A (matMul t t t S' X_T)) ι_I = matMul 3 3 3 S X_I := by
      dsimp [S]
      rw [← matMul_assoc 3 t t t π_A S' X_T, matMul_assoc 3 t t 3 (matMul 3 t t π_A S') X_T ι_I,
        ← hιIX, ← matMul_assoc 3 t 3 3 (matMul 3 t t π_A S') ι_I X_I]
    have h2 : matMul 3 t 3 (matMul 3 t t π_A (matMul t t t X_T S')) ι_I = matMul 3 3 3 X_A S := by
      dsimp [S]
      rw [← matMul_assoc 3 t t t π_A X_T S', hπAX, matMul_assoc 3 3 t t X_A π_A S',
        matMul_assoc 3 3 t 3 X_A (matMul 3 t t π_A S') ι_I]
    rw [← hproj, hS'X, matMul_sub_right, matMul_sub_left, h1, h2]
  · have hproj : matMul 3 t 3 (matMul 3 t t π_A C'_Y) ι_I = C_Y := by
      dsimp [C'_Y]
      rw [← matMul_assoc 3 t 3 t π_A (matMul t 3 3 ι_A C_Y) π_I,
        ← matMul_assoc 3 t 3 3 π_A ι_A C_Y, hπAι, matMul_id_left,
        matMul_assoc 3 3 t 3 C_Y π_I ι_I, hπIι, matMul_id_right]
    have h1 : matMul 3 t 3 (matMul 3 t t π_A (matMul t t t S' Y_T)) ι_I = matMul 3 3 3 S Y_I := by
      dsimp [S]
      rw [← matMul_assoc 3 t t t π_A S' Y_T, matMul_assoc 3 t t 3 (matMul 3 t t π_A S') Y_T ι_I,
        ← hιIY, ← matMul_assoc 3 t 3 3 (matMul 3 t t π_A S') ι_I Y_I]
    have h2 : matMul 3 t 3 (matMul 3 t t π_A (matMul t t t Y_T S')) ι_I = matMul 3 3 3 Y_A S := by
      dsimp [S]
      rw [← matMul_assoc 3 t t t π_A Y_T S', hπAY, matMul_assoc 3 3 t t Y_A π_A S',
        matMul_assoc 3 3 t 3 Y_A (matMul 3 t t π_A S') ι_I]
    rw [← hproj, hS'Y, matMul_sub_right, matMul_sub_left, h1, h2]

theorem OMA.solution : type_of% @OMA.S_mo_313184.main :=
  ⟨alg_part, non_selfinjective, proj_A, inj_I, ext_I_A_nonzero, cluster_tilting_obstruction⟩
