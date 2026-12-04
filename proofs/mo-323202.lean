import OMAStatements.S_mo_323202
open OMA.S_mo_323202
open Matrix
open scoped BigOperators

lemma oma_det_row {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i : n) (v : n → ℝ) :
    (A.updateRow i v).det = ∑ j : n, A.adjugate j i * v j := by
  calc
    (A.updateRow i v).det = ∑ j : n, (A.updateRow i (Pi.single j (v j))).det := by
      conv_lhs => rw [← Finset.univ_sum_single (M := fun _ : n => ℝ) v]
      exact Matrix.detRowAlternating.map_update_sum Finset.univ i
        (fun j => Pi.single j (v j)) A
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have hv : (Pi.single j (v j) : n → ℝ) = v j • (Pi.single j 1 : n → ℝ) := by
        funext k
        by_cases hk : k = j <;> simp [hk]
      rw [hv, Matrix.det_updateRow_smul, Matrix.adjugate_apply, mul_comm]

def oma_corrected {n : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (u v : n → ℝ) (s : Finset n) : Matrix n n ℝ :=
  fun i => if i ∈ s then A i + u i • v else A i

lemma oma_corrected_insert {n : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (u v : n → ℝ) (s : Finset n) (i : n) (hi : i ∉ s) :
    oma_corrected A u v (insert i s) =
      (oma_corrected A u v s).updateRow i (oma_corrected A u v s i + u i • v) := by
  ext a b
  by_cases ha : a = i
  · subst a
    simp [oma_corrected, Matrix.updateRow_apply, hi]
  · simp [oma_corrected, Matrix.updateRow_apply, ha]

lemma oma_det_corrected_overwrite {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (u v : n → ℝ) (s : Finset n) (k : n) :
    ((oma_corrected A u v s).updateRow k v).det = (A.updateRow k v).det := by
  induction s using Finset.induction_on with
  | empty =>
    have h : oma_corrected A u v ∅ = A := by
      ext a b
      simp [oma_corrected]
    rw [h]
  | @insert i s hi ih =>
    rw [oma_corrected_insert A u v s i hi]
    by_cases hik : i = k
    · subst k
      have h : ((oma_corrected A u v s).updateRow i
          (oma_corrected A u v s i + u i • v)).updateRow i v =
          (oma_corrected A u v s).updateRow i v := by
        ext a b
        by_cases ha : a = i <;> simp [Matrix.updateRow_apply, ha]
      rw [h, ih]
    · rw [Matrix.updateRow_comm _ hik]
      have hrow : ((oma_corrected A u v s).updateRow k v) i =
          oma_corrected A u v s i := Matrix.updateRow_ne hik
      have hk : ((oma_corrected A u v s).updateRow k v) k =
          v := Matrix.updateRow_self
      calc
        _ = ((oma_corrected A u v s).updateRow k v).det := by
          simpa only [hrow, hk] using
            Matrix.det_updateRow_add_smul_self ((oma_corrected A u v s).updateRow k v) hik (u i)
        _ = _ := ih

lemma oma_det_corrected {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (u v : n → ℝ) (s : Finset n) :
    (oma_corrected A u v s).det = A.det + ∑ i ∈ s, u i * (A.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    have h : oma_corrected A u v ∅ = A := by
      ext a b
      simp [oma_corrected]
    simp [h]
  | @insert i s hi ih =>
    rw [oma_corrected_insert A u v s i hi, Matrix.det_updateRow_add,
      Matrix.updateRow_eq_self, Matrix.det_updateRow_smul, oma_det_corrected_overwrite,
      ih, Finset.sum_insert hi]
    ring

lemma oma_det_sub_vec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (u v : n → ℝ) :
    (A - vecMulVec u v).det =
      A.det - ∑ i : n, ∑ j : n, A.adjugate j i * (u i * v j) := by
  classical
  have h : oma_corrected A (-u) v Finset.univ = A - vecMulVec u v := by
    ext i j
    simp [oma_corrected, Matrix.sub_apply, Matrix.vecMulVec_apply, sub_eq_add_neg]
  rw [← h, oma_det_corrected]
  simp only [oma_det_row, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma oma_principal_det_sub_vec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (u v : n → ℝ) (s : Finset n) :
    (principal (A - vecMulVec u v) s).det =
      (principal A s).det -
        ∑ i : s, ∑ j : s, (principal A s).adjugate j i * vecMulVec u v i j := by
  have h : principal (A - vecMulVec u v) s =
      principal A s - vecMulVec (fun i : s => u i) (fun j : s => v j) := by
    rfl
  rw [h, oma_det_sub_vec]
  rfl

lemma oma_vec_factor {n : Type*} (X : Matrix n n ℝ)
    (h : ∀ i j k l, X i j * X k l = X i l * X k j) :
    ∃ u v : n → ℝ, X = vecMulVec u v := by
  classical
  by_cases hz : ∀ i j, X i j = 0
  · refine ⟨0, 0, ?_⟩
    ext i j
    simp [hz, Matrix.vecMulVec_apply]
  · simp only [not_forall] at hz
    obtain ⟨k, l, hkl⟩ := hz
    refine ⟨fun i => X i l, fun j => X k j / X k l, ?_⟩
    ext i j
    rw [Matrix.vecMulVec_apply, ← mul_div_assoc]
    exact (eq_div_iff hkl).2 (h i j k l)

theorem OMA.solution : type_of% @OMA.S_mo_323202.main := by
  intro ι _ _ A _
  constructor
  · rintro ⟨b, c, h⟩
    refine ⟨vecMulVec b c, ?_, ?_⟩
    · intro i j k l
      simp only [Matrix.vecMulVec_apply]
      ring
    · intro s
      have hs := h s
      rw [oma_principal_det_sub_vec] at hs
      linarith
  · rintro ⟨X, hX, h⟩
    obtain ⟨b, c, rfl⟩ := oma_vec_factor X hX
    refine ⟨b, c, fun s => ?_⟩
    rw [oma_principal_det_sub_vec, h s]
    ring
