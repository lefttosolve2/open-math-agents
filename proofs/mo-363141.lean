import OMAStatements.S_mo_363141
import Mathlib

private lemma span_aux {n : ℕ} (v : Fin n → Fin 1 → ℝ) (c : ℝ) (hc : c ≠ 0) (i : Fin n)
    (hi : v i = fun _ => c) : Submodule.span ℝ (Set.range v) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = (x 0 / c) • v i := by
    rw [hi]
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Subsingleton.elim j 0]
    field_simp
  rw [hx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma v2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl

private lemma v3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363141.main) := by
  intro h
  have e : (Matrix.of fun (_ _ : Fin 1) => (2:ℝ)) = 1 + 1 := by
    ext a b
    obtain rfl : b = a := Subsingleton.elim b a
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply_eq]
    norm_num
  have hP : (Matrix.of fun (_ _ : Fin 1) => (2:ℝ)).PosDef := by
    rw [e]
    exact Matrix.PosDef.one.add Matrix.PosDef.one
  have key := h 1 4
    (fun i _ => (![1/4, -1/4, 1/4, -1/4] : Fin 4 → ℝ) i)
    (fun i _ => (![1/2, -1/2, 1/2, -1/2] : Fin 4 → ℝ) i)
    (Matrix.of fun _ _ => 2) 1
    (by funext j; norm_num [Fin.sum_univ_four, v2, v3])
    (by funext j; norm_num [Fin.sum_univ_four, v2, v3])
    (span_aux _ (1/4) (by norm_num) 0 (by funext j; simp))
    (span_aux _ (1/2) (by norm_num) 0 (by funext j; simp))
    hP Matrix.PosDef.one
    (by
      ext a b
      obtain rfl : a = 0 := Subsingleton.elim a 0
      obtain rfl : b = 0 := Subsingleton.elim b 0
      norm_num [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Fin.sum_univ_four,
        v2, v3])
    (by
      ext a b
      obtain rfl : a = 0 := Subsingleton.elim a 0
      obtain rfl : b = 0 := Subsingleton.elim b 0
      norm_num [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Fin.sum_univ_four,
        v2, v3])
    (Or.inl (by
      norm_num [Matrix.det_unique, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four, v2, v3]))
  obtain ⟨X, -, hX2, hX3⟩ := key
  have h30 := congrFun (hX3 0) 0
  norm_num [Matrix.det_unique, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, v2, v3] at hX2 h30
  linarith
