import OMAStatements.S_mo_466125
import Mathlib

/-!
The statement is false as formalised.  Take n = 2, k = 1 and V the line spanned by the
determinant function on O(2).  It is a nonzero, left-stable, irreducible (one-dimensional)
space of continuous functions, right-invariant under the block matrices of determinant 1.
But no nonzero multiple of det is right-invariant under the block matrix diag(-1, 1),
whose determinant is -1.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466125.main) := by
  intro h
  let d : OMA.S_mo_466125.G 2 → ℝ := fun g => g.val.det
  have hd1 : d 1 = 1 := Matrix.det_one
  have hV1 : Submodule.span ℝ {d} ≠ ⊥ := by
    intro hb
    have hmem : d ∈ Submodule.span ℝ {d} := Submodule.mem_span_singleton_self d
    rw [hb, Submodule.mem_bot] at hmem
    have h1 := congrFun hmem 1
    rw [hd1] at h1
    exact one_ne_zero h1
  have hV2 : OMA.S_mo_466125.stable (Submodule.span ℝ {d}) := by
    intro f hf a
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [Submodule.mem_span_singleton]
    refine ⟨c * a.val.det, ?_⟩
    funext x
    change (c * a.val.det) * x.val.det = c * (a.val * x.val).det
    rw [Matrix.det_mul]
    ring
  have hV3 : ∀ W ≤ Submodule.span ℝ {d}, OMA.S_mo_466125.stable W →
      W = ⊥ ∨ W = Submodule.span ℝ {d} := by
    intro W hW _
    by_cases hb : W = ⊥
    · exact Or.inl hb
    · right
      obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp hb
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hW hw)
      have hc : c ≠ 0 := by
        rintro rfl
        exact hw0 (zero_smul _ _)
      refine le_antisymm hW ?_
      rw [Submodule.span_singleton_le_iff_mem]
      have hm := W.smul_mem c⁻¹ hw
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hm
  have hV4 : ∀ f ∈ Submodule.span ℝ {d}, Continuous f ∧
      ∀ a, OMA.S_mo_466125.special 1 a → ∀ x, f (x * a) = f x := by
    intro f hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    refine ⟨?_, ?_⟩
    · have hdc : Continuous d := Continuous.matrix_det continuous_subtype_val
      exact hdc.const_smul c
    · intro a ha x
      have hdet : a.val.det = 1 := ha.2
      change c * (x.val * a.val).det = c * x.val.det
      rw [Matrix.det_mul, hdet, mul_one]
  obtain ⟨f, hf, hf0, -, hfr⟩ := h 2 1 (by norm_num) (by norm_num) _ hV1 hV2 hV3 hV4
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
  have hc : c ≠ 0 := by
    rintro rfl
    exact hf0 (zero_smul _ _)
  obtain ⟨v, hv1, hv2⟩ : ∃ v : Fin 2 → ℝ, (∀ i, v i * v i = 1) ∧ ∏ i, v i = -1 := by
    refine ⟨![-1, 1], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp
    · rw [Fin.prod_univ_two]
      simp
  have hA : Matrix.diagonal v ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    have hvv : (fun i => v i * v i) = fun _ => (1 : ℝ) := funext hv1
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      hvv, Matrix.diagonal_one]
  have hblock : OMA.S_mo_466125.block 1 (⟨Matrix.diagonal v, hA⟩ : OMA.S_mo_466125.G 2) := by
    intro i j hij
    have hne : i ≠ j := by
      rintro rfl
      exact hij Iff.rfl
    exact Matrix.diagonal_apply_ne _ hne
  have h2 := hfr ⟨Matrix.diagonal v, hA⟩ hblock 1
  rw [one_mul] at h2
  change c * (Matrix.diagonal v).det = c * d 1 at h2
  rw [Matrix.det_diagonal, hv2, hd1] at h2
  apply hc
  linarith
