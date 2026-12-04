import OMAStatements.S_mo_223775

-- Problem: What is the maximal convex hull in R^3 of a tree with fixed total length?
-- Upstream: formal-conjectures statements/mo-223775.lean:0 (declaration OMA.S_mo_223775.main)
-- Credit: @Value-DD (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_223775

lemma det3_eq (a b c : Fin 3 → ℝ) : Matrix.det (Matrix.of ![a, b, c]) =
    (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma len_nonneg (x : Fin 3 → ℝ) : 0 ≤ len x := Real.sqrt_nonneg _

lemma hadamard (a b c : Fin 3 → ℝ) :
    |Matrix.det (Matrix.of ![a, b, c])| ≤ len a * len b * len c := by
  rw [det3_eq]
  unfold len
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  apply Real.abs_le_sqrt
  have key : (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
      - ((a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2) ^ 2
      = (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
        + ((a 1 * b 2 - a 2 * b 1) * c 1 - (a 2 * b 0 - a 0 * b 2) * c 0) ^ 2
        + ((a 1 * b 2 - a 2 * b 1) * c 2 - (a 0 * b 1 - a 1 * b 0) * c 0) ^ 2
        + ((a 2 * b 0 - a 0 * b 2) * c 2 - (a 0 * b 1 - a 1 * b 0) * c 1) ^ 2 := by ring
  nlinarith [key, sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2),
    sq_nonneg ((a 1 * b 2 - a 2 * b 1) * c 1 - (a 2 * b 0 - a 0 * b 2) * c 0),
    sq_nonneg ((a 1 * b 2 - a 2 * b 1) * c 2 - (a 0 * b 1 - a 1 * b 0) * c 0),
    sq_nonneg ((a 2 * b 0 - a 0 * b 2) * c 2 - (a 0 * b 1 - a 1 * b 0) * c 1),
    mul_nonneg (sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2))
      (add_nonneg (add_nonneg (sq_nonneg (c 0)) (sq_nonneg (c 1))) (sq_nonneg (c 2)))]

lemma amgm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x + y + z = 1) :
    x * y * z ≤ 1 / 27 := by
  have key : (x + y + z) ^ 3 - 27 * (x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2
        + 3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by ring
  rw [h] at key
  have t1 : 0 ≤ x * (y - z) ^ 2 := mul_nonneg hx (sq_nonneg _)
  have t2 : 0 ≤ y * (z - x) ^ 2 := mul_nonneg hy (sq_nonneg _)
  have t3 : 0 ≤ z * (x - y) ^ 2 := mul_nonneg hz (sq_nonneg _)
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

lemma bound (a b c : Fin 3 → ℝ) (h : len a + len b + len c = 1) :
    |Matrix.det (Matrix.of ![a, b, c])| / 6 ≤ 1 / 162 := by
  have h1 := hadamard a b c
  have h2 := amgm _ _ _ (len_nonneg a) (len_nonneg b) (len_nonneg c) h
  linarith

lemma len_third (x : Fin 3 → ℝ) (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = (1 / 3) ^ 2) : len x = 1 / 3 := by
  unfold len
  rw [h]
  exact Real.sqrt_sq (by norm_num)

theorem main_proof :
    (∀ A B C D : Fin 3 → ℝ, len (B - A) + len (C - B) + len (D - C) = 1 →
      |Matrix.det (Matrix.of ![B - A, C - A, D - A])| / 6 ≤ 1 / 162) ∧
    (∃ A B C D : Fin 3 → ℝ, len (B - A) + len (C - B) + len (D - C) = 1 ∧
      |Matrix.det (Matrix.of ![B - A, C - A, D - A])| / 6 = 1 / 162) ∧
    (∀ O A B C : Fin 3 → ℝ, len (A - O) + len (B - O) + len (C - O) = 1 →
      |Matrix.det (Matrix.of ![A - O, B - O, C - O])| / 6 ≤ 1 / 162) ∧
    (∃ O A B C : Fin 3 → ℝ, len (A - O) + len (B - O) + len (C - O) = 1 ∧
      |Matrix.det (Matrix.of ![A - O, B - O, C - O])| / 6 = 1 / 162) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D h
    have e : Matrix.det (Matrix.of ![B - A, C - A, D - A]) =
        Matrix.det (Matrix.of ![B - A, C - B, D - C]) := by
      rw [det3_eq, det3_eq]
      simp only [Pi.sub_apply]
      ring
    rw [e]
    exact bound _ _ _ h
  · refine ⟨![0, 0, 0], ![1 / 3, 0, 0], ![1 / 3, 1 / 3, 0], ![1 / 3, 1 / 3, 1 / 3], ?_, ?_⟩
    · rw [len_third, len_third, len_third] <;>
        simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
    · rw [det3_eq]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  · intro O A B C h
    exact bound _ _ _ h
  · refine ⟨![0, 0, 0], ![1 / 3, 0, 0], ![0, 1 / 3, 0], ![0, 0, 1 / 3], ?_, ?_⟩
    · rw [len_third, len_third, len_third] <;>
        simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
    · rw [det3_eq]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num


end OMA.S_mo_223775

theorem OMA.solution : type_of% @OMA.S_mo_223775.main :=
  OMA.S_mo_223775.main_proof
