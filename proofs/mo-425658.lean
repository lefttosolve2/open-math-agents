import OMAStatements.S_mo_425658
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace MO425658

open OMA.S_mo_425658 Matrix

private abbrev Index (m : ℕ) := Fin m ⊕ Fin m

private def graphRows {m : ℕ} (σ : Equiv.Perm (Fin m)) : Matrix (Index m) (Fin m) ℝ :=
  Matrix.fromRows 1 (σ.permMatrix ℝ)

private noncomputable def graphCols {m : ℕ} (σ : Equiv.Perm (Fin m)) : Matrix (Fin m) (Index m) ℝ :=
  (1 / 2 : ℝ) • Matrix.fromCols 1 (σ.permMatrix ℝ).transpose

private noncomputable def blockProjection {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Matrix (Index m) (Index m) ℝ :=
  graphRows σ * graphCols σ

noncomputable def projection {m : ℕ} (σ : Equiv.Perm (Fin m)) : Mat (m + m) :=
  (blockProjection σ).reindex finSumFinEquiv finSumFinEquiv

private theorem perm_mul_transpose {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    σ.permMatrix ℝ * (σ.permMatrix ℝ).transpose = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

private theorem perm_transpose_mul {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (σ.permMatrix ℝ).transpose * σ.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

private theorem block_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    blockProjection σ =
      (1 / 2 : ℝ) • Matrix.fromBlocks 1 (σ.permMatrix ℝ).transpose (σ.permMatrix ℝ) 1 := by
  rw [blockProjection, graphRows, graphCols, Matrix.mul_smul, Matrix.fromRows_mul_fromCols]
  simp only [Matrix.one_mul, Matrix.mul_one, perm_mul_transpose]

private theorem cols_rows {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    graphCols σ * graphRows σ = 1 := by
  rw [graphCols, graphRows, Matrix.smul_mul, Matrix.fromCols_mul_fromRows]
  simp only [one_mul, perm_transpose_mul]
  ext i j
  change (1 / 2 : ℝ) * ((1 : Matrix (Fin m) (Fin m) ℝ) i j +
    (1 : Matrix (Fin m) (Fin m) ℝ) i j) = (1 : Matrix (Fin m) (Fin m) ℝ) i j
  ring

theorem projection_transpose {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (projection σ).transpose = projection σ := by
  unfold projection
  rw [Matrix.transpose_reindex]
  congr 1
  rw [block_eq, Matrix.transpose_smul, Matrix.fromBlocks_transpose]
  simp

theorem projection_mul_self {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    projection σ * projection σ = projection σ := by
  let e := Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv : Index m ≃ Fin (m + m))
  change e (blockProjection σ) * e (blockProjection σ) = e (blockProjection σ)
  rw [← map_mul]
  congr 1
  unfold blockProjection
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (graphCols σ), cols_rows, Matrix.one_mul]

theorem projection_rank {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (projection σ).rank = m := by
  rw [projection, Matrix.rank_reindex]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left (graphRows σ) (graphCols σ)).trans (by
      simpa using (graphRows σ).rank_le_card_width)
  · have hsub : (blockProjection σ).submatrix Sum.inl Sum.inl =
        (1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j
      simp [block_eq, Matrix.submatrix_apply]
    have h := (blockProjection σ).rank_submatrix_le Sum.inl Sum.inl
    rw [hsub, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (show (1 / 2 : ℝ) ≠ 0 by norm_num)), Matrix.rank_one, Fintype.card_fin] at h
    exact h

private theorem projection_entry {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    projection σ (Fin.natAdd m i) (Fin.castAdd m j) =
      if σ i = j then (1 / 2 : ℝ) else 0 := by
  rw [projection, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_symm_apply_castAdd, block_eq]
  by_cases h : σ i = j <;>
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h]

private theorem entry_abs_le_opNorm {n : ℕ} (A : Mat n) (i j : Fin n) :
    |A i j| ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ := by
  let L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A
  let e : Vec n := PiLp.single 2 j 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hcoord : (L e) i = A i j := by
    change WithLp.ofLp
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (WithLp.toLp 2 (Pi.single j 1))) i = _
    rw [Matrix.toEuclideanCLM_toLp, WithLp.ofLp_toLp, Matrix.mulVec_single_one]
    rfl
  calc
    |A i j| = ‖(L e) i‖ := by rw [hcoord, Real.norm_eq_abs]
    _ ≤ ‖L e‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖L‖ * ‖e‖ := L.le_opNorm e
    _ = ‖L‖ := by simp [he]

theorem projection_separation {m : ℕ} {σ τ : Equiv.Perm (Fin m)} (h : σ ≠ τ) :
    (1 / 2 : ℝ) ≤
      ‖Matrix.toEuclideanCLM (n := Fin (m + m)) (𝕜 := ℝ) (projection σ - projection τ)‖ := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin m, σ i ≠ τ i := by
    by_contra! hn
    exact h (Equiv.ext hn)
  have hb := entry_abs_le_opNorm (projection σ - projection τ)
    (Fin.natAdd m i) (Fin.castAdd m (σ i))
  rw [Matrix.sub_apply, projection_entry, projection_entry, if_pos rfl, if_neg (Ne.symm hi),
    sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hb
  exact hb

private theorem projection_injective (m : ℕ) :
    Function.Injective (projection (m := m)) := by
  intro σ τ hEq
  by_contra h
  have hsep := projection_separation h
  rw [hEq, sub_self, map_zero, norm_zero] at hsep
  norm_num at hsep

/-- The projection family has one member for each permutation of the coordinate axes. -/
noncomputable def family (m : ℕ) : Finset (Mat (m + m)) :=
  Finset.univ.map ⟨projection, projection_injective m⟩

theorem family_nonempty (m : ℕ) : (family m).Nonempty := by
  refine ⟨projection (Equiv.refl (Fin m)), ?_⟩
  simp [family]

theorem family_card (m : ℕ) : (family m).card = m.factorial := by
  simp [family, Fintype.card_perm]

theorem family_projection {m : ℕ} {A : Mat (m + m)} (h : A ∈ family m) :
    A.transpose = A ∧ A * A = A ∧ A.rank = m := by
  obtain ⟨σ, _, rfl⟩ := Finset.mem_map.mp h
  exact ⟨projection_transpose σ, projection_mul_self σ, projection_rank σ⟩

theorem family_separated {m : ℕ} {A B : Mat (m + m)} (hA : A ∈ family m)
    (hB : B ∈ family m) (hne : A ≠ B) :
    (1 / 2 : ℝ) ≤ ‖Matrix.toEuclideanCLM (n := Fin (m + m)) (𝕜 := ℝ) (A - B)‖ := by
  obtain ⟨σ, _, rfl⟩ := Finset.mem_map.mp hA
  obtain ⟨τ, _, rfl⟩ := Finset.mem_map.mp hB
  exact projection_separation (fun e => hne (congrArg projection e))

end MO425658

namespace MO425658

open OMA.S_mo_425658 Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace

private theorem projection_norm_le_one {n : ℕ} {A : Mat n}
    (hs : A.transpose = A) (hi : A * A = A) : ‖A‖ ≤ 1 := by
  have hs' : A.conjTranspose = A :=
    (Matrix.conjTranspose_eq_transpose_of_trivial A).trans hs
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hs', hi] at h
  by_contra! hgt
  have hpos : 0 < ‖A‖ * (‖A‖ - 1) := mul_pos (by linarith) (by linarith)
  nlinarith

private theorem quadratic_le_norm_sq {n : ℕ} {A : Mat n}
    (hs : A.transpose = A) (hi : A * A = A) (x : Vec n) :
    quadratic A x ≤ ‖x‖ ^ 2 := by
  let L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A
  have hL : ‖L‖ ≤ 1 := by
    simpa [L, Matrix.l2_opNorm_toEuclideanCLM] using projection_norm_le_one hs hi
  have hx : ‖L x‖ ≤ ‖x‖ := calc
    ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    _ ≤ ‖x‖ := by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg x)
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

private theorem integrable_norm_sq (n : ℕ) :
    Integrable (fun x : Vec n => ‖x‖ ^ 2) (stdGaussian (Vec n)) := by
  have hm : MemLp (id : Vec n → Vec n) 2 (stdGaussian (Vec n)) := IsGaussian.memLp_two_id
  simpa using hm.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

private theorem coord_second_moment (n : ℕ) (i : Fin n) :
    (∫ x : Vec n, (x i) ^ 2 ∂(stdGaussian (Vec n))) = 1 := by
  let e : Vec n := PiLp.single 2 i 1
  have hm : MemLp (id : Vec n → Vec n) 2 (stdGaussian (Vec n)) := IsGaussian.memLp_two_id
  have h := covarianceBilin_apply hm e e
  simp only [id_eq] at h
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply, integral_id_stdGaussian] at h
  simpa [e, EuclideanSpace.inner_single_left, pow_two] using h.symm

theorem integral_norm_sq (n : ℕ) :
    (∫ x : Vec n, ‖x‖ ^ 2 ∂(stdGaussian (Vec n))) = (n : ℝ) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum]
  · simp [coord_second_moment]
  · intro i _
    refine (integrable_norm_sq n).mono' (by fun_prop) ?_
    filter_upwards with x
    have hi := PiLp.norm_apply_le x i
    have h := pow_le_pow_left₀ (norm_nonneg (x i)) hi 2
    simpa [Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg (x i))] using h

theorem integral_projection_max_le {n : ℕ} (P : Finset (Mat n)) (hP : P.Nonempty)
    (hp : ∀ A ∈ P, A.transpose = A ∧ A * A = A) :
    (∫ x, maxQuadratic P hP x ∂(stdGaussian (Vec n))) ≤ (n : ℝ) := by
  rw [← integral_norm_sq n]
  refine integral_mono_of_nonneg ?_ (integrable_norm_sq n) ?_
  · filter_upwards with x
    obtain ⟨A, hA⟩ := hP
    refine le_trans (show 0 ≤ quadratic A x by unfold quadratic; positivity) ?_
    exact Finset.le_sup' (fun B => quadratic B x) hA
  · filter_upwards with x
    exact Finset.sup'_le hP (fun A => quadratic A x)
      (fun A hA => quadratic_le_norm_sq (hp A hA).1 (hp A hA).2 x)

end MO425658

namespace MO425658

open OMA.S_mo_425658 Matrix MeasureTheory ProbabilityTheory

private theorem entropy_exceeds_dimension (C : ℝ) (hC : 0 < C) :
    ∃ m : ℕ, (m + m : ℕ) < (m : ℝ) + C * (1 / 2 : ℝ) ^ 2 * Real.log (m.factorial : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (8 / C))
  have hk' : 0 < (k : ℝ) := (Real.exp_pos _).trans hk
  have hk0 : 0 < k := by exact_mod_cast hk'
  have hlog : 8 / C < Real.log (k : ℝ) := (Real.lt_log_iff_exp_lt hk').mpr hk
  have hfac : k ^ k ≤ (k + k).factorial := by
    calc
      k ^ k = 1 * k ^ k := by simp
      _ ≤ k.factorial * k ^ k :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.factorial_pos _))
      _ ≤ (k + k).factorial := by
        simpa using Nat.factorial_mul_pow_sub_le_factorial (n := k) (m := k + k) (Nat.le_add_right k k)
  have hfacR : (k : ℝ) ^ k ≤ ((k + k).factorial : ℝ) := by exact_mod_cast hfac
  have hlower : (k : ℝ) * Real.log (k : ℝ) ≤ Real.log ((k + k).factorial : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hk' _) hfacR
  have hc : 8 < C * Real.log (k : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hC).mp hlog
  have hc' : 8 * (k : ℝ) < C * ((k : ℝ) * Real.log (k : ℝ)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using mul_lt_mul_of_pos_right hc hk'
  have hc'' := hc'.trans_le (mul_le_mul_of_nonneg_left hlower hC.le)
  refine ⟨k + k, ?_⟩
  push_cast
  linarith

theorem counterexample :
    ¬ (∃ C : ℝ, 0 < C ∧
      ∀ (n s : ℕ) (P : Finset (Mat n)) (hP : P.Nonempty),
        (∀ A ∈ P, A.transpose = A ∧ A * A = A ∧ A.rank = s) →
        ∀ (δ : ℝ), 0 < δ →
          ∀ T : Finset (Mat n), T ⊆ P → T.Nonempty →
            (∀ A ∈ T, ∀ B ∈ T, A ≠ B → δ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A - B)‖) →
            (s : ℝ) + C * δ ^ 2 * Real.log (T.card : ℝ) ≤
              ∫ x, maxQuadratic P hP x ∂(stdGaussian (Vec n))) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨m, hm⟩ := entropy_exceeds_dimension C hC
  have upper := integral_projection_max_le (family m) (family_nonempty m)
    (fun A hA => ⟨(family_projection hA).1, (family_projection hA).2.1⟩)
  have lower := h (m + m) m (family m) (family_nonempty m)
    (fun _ hA => family_projection hA) (1 / 2) (by norm_num) (family m)
    Finset.Subset.rfl (family_nonempty m)
    (fun _ hA _ hB hne => family_separated hA hB hne)
  rw [family_card] at lower
  exact (not_lt_of_ge (lower.trans upper)) hm

end MO425658

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425658.main) := by
  exact MO425658.counterexample
