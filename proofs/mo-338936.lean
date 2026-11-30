import OMAStatements.S_mo_338936

-- Problem: Quantum inspired matrix inequality
-- Credit: @kenja-b

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexInnerProductSpace

namespace OMA

open S_mo_338936 (opNorm restrict)

private lemma opNorm_eq_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    opNorm A = ‖A‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) A
  have result (x : Fin n → ℂ) :
      ‖T (WithLp.toLp 2 x)‖ = Real.sqrt (∑ i, ‖(A *ᵥ x) i‖ ^ 2) := by
    dsimp only [T]
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_eq]
  have bound : ∀ x : Fin n → ℂ, (∑ j, ‖x j‖ ^ 2) ≤ 1 →
      Real.sqrt (∑ i, ‖(A *ᵥ x) i‖ ^ 2) ≤ ‖T‖ := by
    intro x hx
    have hx' : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq]
      exact (Real.sqrt_le_sqrt hx).trans_eq Real.sqrt_one
    rw [← result]
    exact (T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx')
  have bounded : BddAbove {r : ℝ | ∃ x : Fin n → ℂ, (∑ j, ‖x j‖ ^ 2) ≤ 1 ∧
      r = Real.sqrt (∑ i, ‖(A *ᵥ x) i‖ ^ 2)} := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact bound x hx
  have zero_mem : (0 : ℝ) ∈ {r : ℝ | ∃ x : Fin n → ℂ, (∑ j, ‖x j‖ ^ 2) ≤ 1 ∧
      r = Real.sqrt (∑ i, ‖(A *ᵥ x) i‖ ^ 2)} := by
    exact ⟨0, by simp, by simp⟩
  change opNorm A = ‖T‖
  refine le_antisymm (csSup_le ⟨0, zero_mem⟩ ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact bound x hx
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm (le_csSup bounded zero_mem) ?_
    intro x hx
    have hx' : (∑ j, ‖x.ofLp j‖ ^ 2) ≤ 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
    rw [← WithLp.toLp_ofLp 2 x, result]
    exact le_csSup bounded ⟨x.ofLp, hx', rfl⟩

private lemma restrict_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (I J : Finset (Fin n)) : ‖restrict A I J‖ ≤ ‖A‖ := by
  let indicator (S : Finset (Fin n)) (i : Fin n) : ℂ := if i ∈ S then 1 else 0
  have diag_bound (S : Finset (Fin n)) : ‖Matrix.diagonal (indicator S)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases hi : i ∈ S <;> simp [indicator, hi]
  have factor : restrict A I J = Matrix.diagonal (indicator I) * A *
      Matrix.diagonal (indicator J) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;> simp [restrict, indicator, hi, hj]
  rw [factor]
  exact (Matrix.l2_opNorm_mul _ _).trans <|
    mul_le_of_le_one_right (norm_nonneg _) (diag_bound J) |>.trans <|
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (diag_bound I))

private abbrev BitIndex (d : ℕ) := Fin (2 ^ d)

private noncomputable def bits (d : ℕ) : BitIndex d ≃ (Fin d → Bool) :=
  (finCongr (by simp [Fintype.card_fun])).trans (Fintype.equivFin (Fin d → Bool)).symm

private def signEntry (a b : Bool) : ℂ := if a = true ∧ b = true then -1 else 1

private def disjointEntry (a b : Bool) : ℂ := if a = true ∧ b = true then 0 else 1

private noncomputable def tensorMatrix (d : ℕ) (f : Bool → Bool → ℂ) :
    Matrix (BitIndex d) (BitIndex d) ℂ :=
  fun i j => ∏ t, f (bits d i t) (bits d j t)

private lemma tensor_sum (d : ℕ) (f : Bool → Bool → ℂ) :
    (∑ i, ∑ j, tensorMatrix d f i j) = (∑ a, ∑ b, f a b) ^ d := by
  simp only [tensorMatrix]
  rw [(bits d).sum_comp (fun a => ∑ j, ∏ t, f (a t) (bits d j t))]
  have row_sum (a : Fin d → Bool) :
      (∑ j, ∏ t, f (a t) (bits d j t)) = ∏ t, ∑ b, f (a t) b := by
    rw [(bits d).sum_comp (fun b => ∏ t, f (a t) (b t))]
    exact (Fintype.prod_sum (fun t b => f (a t) b)).symm
  simp_rw [row_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin d) a => ∑ b, f a b)]
  simp

private lemma sign_orthogonal (a b : Bool) :
    (∑ c, star (signEntry c a) * signEntry c b) = if a = b then 2 else 0 := by
  cases a <;> cases b <;> simp [Fintype.sum_bool, signEntry] <;> norm_num

private lemma sign_gram (d : ℕ) :
    (tensorMatrix d signEntry)ᴴ * tensorMatrix d signEntry =
      Matrix.diagonal (fun _ : BitIndex d => (2 : ℂ) ^ d) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorMatrix, Complex.star_def,
    map_prod, ← Finset.prod_mul_distrib]
  rw [(bits d).sum_comp (fun a => ∏ t,
    (starRingEnd ℂ) (signEntry (a t) (bits d i t)) * signEntry (a t) (bits d j t))]
  rw [← Fintype.prod_sum (fun t a =>
    (starRingEnd ℂ) (signEntry a (bits d i t)) * signEntry a (bits d j t))]
  simp_rw [← Complex.star_def, sign_orthogonal]
  by_cases hij : i = j
  · subst j
    simp
  · have hne : bits d i ≠ bits d j := fun h => hij ((bits d).injective h)
    have hex : ∃ t, bits d i t ≠ bits d j t := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨t, ht⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht), Matrix.diagonal_apply_ne _ hij]

private lemma sign_norm_sq (d : ℕ) : ‖tensorMatrix d signEntry‖ ^ 2 = (2 : ℝ) ^ d := by
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, sign_gram, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_const, norm_pow]
  norm_num

-- Subtract the disjointness matrix to zero every entry outside the bit rectangles.
private noncomputable def maskedMatrix (d : ℕ) : Matrix (BitIndex d) (BitIndex d) ℂ :=
  tensorMatrix d signEntry - tensorMatrix d disjointEntry

private def sharesBit {d : ℕ} (x y : Fin d → Bool) : Prop :=
  ∃ t, x t = true ∧ y t = true

private lemma disjoint_matrix_eq_zero {d : ℕ} {i j : BitIndex d}
    (h : ¬ sharesBit (bits d i) (bits d j)) : maskedMatrix d i j = 0 := by
  change tensorMatrix d signEntry i j - tensorMatrix d disjointEntry i j = 0
  apply sub_eq_zero.mpr
  refine Finset.prod_congr rfl (fun t _ => ?_)
  have ht : ¬ (bits d i t = true ∧ bits d j t = true) := fun ht => h ⟨t, ht⟩
  simp [signEntry, disjointEntry, ht]

private lemma mask_of_shared_bit (d : ℕ) (t : Fin d) :
    restrict (maskedMatrix d) (Finset.univ.filter fun i => bits d i t = true)
      (Finset.univ.filter fun j => bits d j t = true) =
    restrict (tensorMatrix d signEntry) (Finset.univ.filter fun i => bits d i t = true)
      (Finset.univ.filter fun j => bits d j t = true) := by
  ext i j
  simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · have hz : tensorMatrix d disjointEntry i j = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [disjointEntry, h])
    change tensorMatrix d signEntry i j - tensorMatrix d disjointEntry i j =
      tensorMatrix d signEntry i j
    rw [hz, sub_zero]
  · rfl

private lemma entry_sum_le_norm (d : ℕ) (A : Matrix (BitIndex d) (BitIndex d) ℂ) :
    ‖∑ i, ∑ j, A i j‖ ≤ ‖A‖ * (2 : ℝ) ^ d := by
  let x : EuclideanSpace ℂ (BitIndex d) := WithLp.toLp 2 (fun _ => 1)
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := BitIndex d) A
  have hx : ‖x‖ ^ 2 = (2 : ℝ) ^ d := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x]
  have hinner : ⟪x, T x⟫ = ∑ i, ∑ j, A i j := by
    simp [T, x, PiLp.inner_apply, Matrix.mulVec, dotProduct, inner]
  calc
    ‖∑ i, ∑ j, A i j‖ = ‖⟪x, T x⟫‖ := by rw [hinner]
    _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm x (T x)
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ * (2 : ℝ) ^ d := by rw [← hx]; ring

private lemma masked_sum (d : ℕ) :
    (∑ i, ∑ j, maskedMatrix d i j) = (2 : ℂ) ^ d - 3 ^ d := by
  change (∑ i, ∑ j, (tensorMatrix d signEntry i j - tensorMatrix d disjointEntry i j)) = _
  simp only [Finset.sum_sub_distrib, tensor_sum, Fintype.sum_bool, signEntry, disjointEntry]
  norm_num


-- The bit rectangles cover every nonzero entry. Add zero singletons for the remaining pairs.
private lemma bound_from_cover (h : type_of% @S_mo_338936.main) (d : ℕ) :
    ‖(2 : ℂ) ^ d - 3 ^ d‖ ≤ (d : ℝ) * Real.sqrt ((2 : ℝ) ^ d) * (2 : ℝ) ^ d := by
  classical
  let A := maskedMatrix d
  let Rect := Fin d ⊕ (BitIndex d × BitIndex d)
  let e := Fintype.equivFin Rect
  let I : Rect → Finset (BitIndex d)
    | .inl t => Finset.univ.filter fun i => bits d i t = true
    | .inr (i, j) => if sharesBit (bits d i) (bits d j) then ∅ else {i}
  let J : Rect → Finset (BitIndex d)
    | .inl t => Finset.univ.filter fun j => bits d j t = true
    | .inr (_, j) => {j}
  have covered (i j : BitIndex d) :
      ∃ t, i ∈ I (e.symm t) ∧ j ∈ J (e.symm t) := by
    by_cases hs : sharesBit (bits d i) (bits d j)
    · obtain ⟨t, hi, hj⟩ := hs
      exact ⟨e (.inl t), by simp [I, J, hi, hj]⟩
    · exact ⟨e (.inr (i, j)), by simp [I, J, hs]⟩
  have bit_bound (t : Fin d) :
      ‖restrict A (I (.inl t)) (J (.inl t))‖ ≤ Real.sqrt ((2 : ℝ) ^ d) := by
    rw [show restrict A (I (.inl t)) (J (.inl t)) = _ from mask_of_shared_bit d t]
    refine (restrict_norm_le _ _ _).trans ?_
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sign_norm_sq, Real.sq_sqrt (by positivity)]
  have zero_rectangle (ij : BitIndex d × BitIndex d) :
      restrict A (I (.inr ij)) (J (.inr ij)) = 0 := by
    rcases ij with ⟨i, j⟩
    ext a b
    by_cases hs : sharesBit (bits d i) (bits d j)
    · simp [I, restrict, hs]
    · by_cases ha : a = i <;> by_cases hb : b = j <;>
        simp [I, J, restrict, hs, ha, hb, A, disjoint_matrix_eq_zero hs]
  have claim := h (2 ^ d) (2 ^ d) _ A (fun t => I (e.symm t)) (fun t => J (e.symm t)) covered
  simp only [opNorm_eq_norm] at claim
  rw [e.symm.sum_comp (fun t => ‖restrict A (I t) (J t)‖),
    Fintype.sum_sum_type] at claim
  simp only [zero_rectangle, norm_zero, Finset.sum_const_zero, add_zero] at claim
  have norm_bound : ‖A‖ ≤ (d : ℝ) * Real.sqrt ((2 : ℝ) ^ d) :=
    claim.trans <| (Finset.sum_le_sum fun t _ => bit_bound t).trans_eq (by simp)
  rw [← masked_sum]
  exact (entry_sum_le_norm d A).trans (mul_le_mul_of_nonneg_right norm_bound (by positivity))

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338936.main) := by
  intro h
  have bound := OMA.bound_from_cover h 100
  have sqrt_pow : Real.sqrt ((2 : ℝ) ^ 100) = (2 : ℝ) ^ 50 := by
    rw [show (2 : ℝ) ^ 100 = ((2 : ℝ) ^ 50) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have cast_sub : (2 : ℂ) ^ 100 - 3 ^ 100 = ((2 ^ 100 - 3 ^ 100 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [cast_sub, Complex.norm_real, Real.norm_eq_abs, sqrt_pow,
    abs_of_neg (by norm_num)] at bound
  norm_num at bound
