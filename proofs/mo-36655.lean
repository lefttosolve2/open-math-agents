import OMAStatements.S_mo_36655

/-!
# Proof of Subspace separation and M-matrices

We show that a right eigenvector of `A` and a left eigenvector of `B` form a rank-one matrix
witnessing `separation A B ≤ |a - b|`, and give a 1x1 counterexample showing that an entrywise
increase of a nonsingular M-matrix can strictly decrease the separation.
-/

open Matrix OMA.S_mo_36655
open scoped Matrix.Norms.Frobenius

private lemma separation_le_abs_sub {n m : ℕ} (A : Mat n) (B : Mat m) (a b : ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hAu : A *ᵥ u = a • u) (hvB : v ᵥ* B = b • v) :
    separation A B ≤ |a - b| := by
  let X : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => u i * v j
  have hX_ne : X ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
    obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
    intro hX
    have h0 : X i₀ j₀ = 0 := by simp [hX]
    exact mul_ne_zero hi₀ hj₀ h0
  have hAXB : A * X - X * B = (a - b) • X := by
    ext i j
    have hAX : (A * X) i j = a * u i * v j := by
      calc (A * X) i j
          = ∑ k, A i k * (u k * v j) := by simp [Matrix.mul_apply, X]
        _ = (∑ k, A i k * u k) * v j := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
        _ = (A *ᵥ u) i * v j := by simp [Matrix.mulVec, dotProduct]
        _ = a * u i * v j := by simp [hAu]
    have hXB : (X * B) i j = b * u i * v j := by
      calc (X * B) i j
          = ∑ k, u i * v k * B k j := by simp [Matrix.mul_apply, X]
        _ = u i * ∑ k, v k * B k j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
        _ = u i * (v ᵥ* B) j := by simp [Matrix.vecMul, dotProduct]
        _ = b * u i * v j := by simp [hvB]; ring
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hAX, hXB, X, Matrix.of_apply]
    ring
  have hnorm : ‖A * X - X * B‖ / ‖X‖ = |a - b| := by
    rw [hAXB, norm_smul, Real.norm_eq_abs, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hX_ne)]
  refine csInf_le ⟨0, ?_⟩ ⟨X, hX_ne, hnorm.symm⟩
  rintro r ⟨Y, _, rfl⟩
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma nonsingularM_fin1_const {c : ℝ} (hc : 0 < c) :
    nonsingularM (Matrix.of fun (_ _ : Fin 1) => c) := by
  refine ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => 1, fun _ => zero_lt_one, ?_⟩
  intro i
  simpa [Matrix.mulVec, dotProduct] using hc

private lemma exists_nonsingularM_separation_lt :
    ∃ (n : ℕ) (A A' B : Mat n), nonsingularM A ∧ nonsingularM A' ∧ nonsingularM B ∧
      (∀ i j, A i j ≤ A' i j) ∧ separation A' B < separation A B := by
  let A : Mat 1 := Matrix.of fun _ _ => (1 : ℝ)
  let A' : Mat 1 := Matrix.of fun _ _ => (2 : ℝ)
  let B : Mat 1 := Matrix.of fun _ _ => (2 : ℝ)
  refine ⟨1, A, A', B, nonsingularM_fin1_const (by norm_num),
    nonsingularM_fin1_const (by norm_num), nonsingularM_fin1_const (by norm_num),
    fun _ _ => by norm_num [A, A'], ?_⟩
  have hsepA' : separation A' B ≤ 0 := by
    have h := separation_le_abs_sub A' B 2 2 (fun _ => 1) (fun _ => 1)
      (fun h => one_ne_zero (congrFun h 0))
      (fun h => one_ne_zero (congrFun h 0))
      (by ext i; simp [A', Matrix.mulVec, dotProduct])
      (by ext j; simp [B, Matrix.vecMul, dotProduct])
    simpa using h
  have hsepA : 1 ≤ separation A B := by
    refine le_csInf ?_ ?_
    · refine ⟨‖A * A - A * B‖ / ‖A‖, A, ?_, rfl⟩
      intro h
      have h0 : A 0 0 = 0 := by simp [h]
      norm_num [A] at h0
    · rintro r ⟨X, hX, rfl⟩
      have hAXB : A * X - X * B = -X := by
        ext i j
        fin_cases i; fin_cases j
        simp [A, B, Matrix.mul_apply]
        ring
      rw [hAXB, norm_neg, div_self (norm_ne_zero_iff.mpr hX)]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_36655.main :=
  ⟨fun _ _ A B a b u v hu hv hAu hvB => separation_le_abs_sub A B a b u v hu hv hAu hvB,
    exists_nonsingularM_separation_lt⟩
