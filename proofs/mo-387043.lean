import OMAStatements.S_mo_387043

namespace OMA.P_mo_387043

open OMA.S_mo_387043 Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_unitary_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖(U : Matrix (Fin n) (Fin n) ℝ) * X‖ = ‖X‖ := by
  have h1 : ‖((U : Matrix (Fin n) (Fin n) ℝ) * X)ᴴ * ((U : Matrix (Fin n) (Fin n) ℝ) * X)‖ =
      ‖Xᴴ * X‖ := by
    have heq : ((U : Matrix (Fin n) (Fin n) ℝ) * X)ᴴ * ((U : Matrix (Fin n) (Fin n) ℝ) * X) =
        Xᴴ * X := by
      calc
        ((U : Matrix (Fin n) (Fin n) ℝ) * X)ᴴ * ((U : Matrix (Fin n) (Fin n) ℝ) * X)
            = Xᴴ * ((star (U : Matrix (Fin n) (Fin n) ℝ)) * (U : Matrix (Fin n) (Fin n) ℝ)) * X := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
        _ = Xᴴ * 1 * X := by rw [Unitary.coe_star_mul_self U]
        _ = Xᴴ * X := by rw [Matrix.mul_one]
    rw [heq]
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose_mul_self] at h1
  have ha : 0 ≤ ‖(U : Matrix (Fin n) (Fin n) ℝ) * X‖ := norm_nonneg _
  have hb : 0 ≤ ‖X‖ := norm_nonneg _
  nlinarith

private lemma l2_opNorm_mul_unitary {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix.unitaryGroup (Fin n) ℝ) :
    ‖X * (U : Matrix (Fin n) (Fin n) ℝ)‖ = ‖X‖ := by
  calc
    ‖X * (U : Matrix (Fin n) (Fin n) ℝ)‖ = ‖(X * (U : Matrix (Fin n) (Fin n) ℝ))ᴴ‖ :=
      (Matrix.l2_opNorm_conjTranspose _).symm
    _ = ‖((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Xᴴ‖ := by
      rw [Matrix.conjTranspose_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose]
    _ = ‖Xᴴ‖ := l2_opNorm_unitary_mul (star U) Xᴴ
    _ = ‖X‖ := Matrix.l2_opNorm_conjTranspose X

private lemma abs_entry_le_l2_opNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |X i j| ≤ ‖X‖ := by
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin n, ‖e.ofLp k‖ ^ 2 = 1 := by
      have hterm : ∀ k : Fin n, ‖e.ofLp k‖ ^ 2 = if k = j then (1 : ℝ) else 0 := by
        intro k
        change ‖(Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) k‖ ^ 2 = _
        rw [Pi.single_apply]
        split_ifs <;> simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, Real.sqrt_one]
  have h1 : |X i j| ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (X *ᵥ e)‖ := by
    have hval : ((EuclideanSpace.equiv (Fin n) ℝ).symm (X *ᵥ e)).ofLp i = X i j := by
      change (X *ᵥ Pi.single j (1 : ℝ)) i = X i j
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    simpa only [hval, Real.norm_eq_abs] using
      PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℝ).symm (X *ᵥ e)) i
  calc
    |X i j| ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (X *ᵥ e)‖ := h1
    _ ≤ ‖X‖ * ‖e‖ := Matrix.l2_opNorm_mulVec X e
    _ = ‖X‖ := by rw [he, mul_one]

private lemma l2_opNorm_le_sum_abs {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖X‖ ≤ ∑ i : Fin n, ∑ j : Fin n, |X i j| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hcoord : ∀ i : Fin n, |(X *ᵥ x.ofLp) i| ≤ (∑ j : Fin n, |X i j|) * ‖x‖ := by
    intro i
    calc
      |(X *ᵥ x.ofLp) i| = |∑ j : Fin n, X i j * x.ofLp j| := by rfl
      _ ≤ ∑ j : Fin n, |X i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |X i j| * |x.ofLp j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin n, |X i j| * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _)
      _ = (∑ j : Fin n, |X i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) X x‖ ^ 2 ≤
      (∑ i : Fin n, |(X *ᵥ x.ofLp) i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∑ i : Fin n, ‖(X *ᵥ x.ofLp) i‖ ^ 2 ≤
        ∑ i : Fin n, |(X *ᵥ x.ofLp) i| * (∑ k : Fin n, |(X *ᵥ x.ofLp) k|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs, sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun k => |(X *ᵥ x.ofLp) k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ i)) (abs_nonneg _)
    calc
      ∑ i : Fin n, ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) X x).ofLp i‖ ^ 2
          = ∑ i : Fin n, ‖(X *ᵥ x.ofLp) i‖ ^ 2 := rfl
      _ ≤ ∑ i : Fin n, |(X *ᵥ x.ofLp) i| * (∑ k : Fin n, |(X *ᵥ x.ofLp) k|) := hle
      _ = (∑ i : Fin n, |(X *ᵥ x.ofLp) i|) ^ 2 := by rw [← Finset.sum_mul, sq]
  have hnorm_le : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) X x‖ ≤
      ∑ i : Fin n, |(X *ᵥ x.ofLp) i| :=
    (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp hsq
  calc
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) X x‖
        ≤ ∑ i : Fin n, |(X *ᵥ x.ofLp) i| := hnorm_le
    _ ≤ ∑ i : Fin n, (∑ j : Fin n, |X i j|) * ‖x‖ := Finset.sum_le_sum fun i _ => hcoord i
    _ = (∑ i : Fin n, ∑ j : Fin n, |X i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm

private lemma exp_smul_hermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (s : ℝ) :
    exp (s • A) =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun i => Real.exp (s * hA.eigenvalues i)) *
        star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    { val := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      inv := star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      val_inv := Unitary.coe_mul_star_self hA.eigenvectorUnitary
      inv_val := Unitary.coe_star_mul_self hA.eigenvectorUnitary }
  have hspec : A = (u : Matrix (Fin n) (Fin n) ℝ) * diagonal hA.eigenvalues *
      ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [u, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hsmul : s • A =
      (u : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i => s * hA.eigenvalues i) *
        ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := by
    have hsd : s • diagonal hA.eigenvalues = diagonal (fun i => s * hA.eigenvalues i) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hsd]
  rw [hsmul, Matrix.exp_units_conj u (diagonal (fun i => s * hA.eigenvalues i)), Matrix.exp_diagonal]
  have hdiag : exp (fun i : Fin n => s * hA.eigenvalues i) =
      fun i => Real.exp (s * hA.eigenvalues i) := by
    ext i
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [hdiag]
  rfl

theorem solution :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ ≤ C) ↔
      ∀ i j, ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i j ≠ 0 →
        hA.eigenvalues i + hB.eigenvalues j ≤ 0 := by
  intro n A B hA hB
  let UA := hA.eigenvectorUnitary
  let UB := hB.eigenvectorUnitary
  let W : Matrix (Fin n) (Fin n) ℝ := (star (UA : Matrix (Fin n) (Fin n) ℝ)) * (UB : Matrix (Fin n) (Fin n) ℝ)
  let X : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t i j =>
    W i j * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j))
  have hnorm_eq : ∀ t : ℝ,
      ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ = ‖X t‖ ^ 2 := by
    intro t
    let S : Matrix (Fin n) (Fin n) ℝ := exp ((t / 2) • A) * exp ((t / 2) • B)
    have hAh : ((t / 2) • A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]
    have hBh : ((t / 2) • B).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hB.eq]
    have hprod : exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B) = Sᴴ * S := by
      have hexpA : exp ((t / 2) • A) * exp ((t / 2) • A) = exp (t • A) := by
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
      calc
        exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)
            = exp ((t / 2) • B) * (exp ((t / 2) • A) * exp ((t / 2) • A)) * exp ((t / 2) • B) := by
                rw [hexpA]
        _ = (exp ((t / 2) • B))ᴴ * (exp ((t / 2) • A))ᴴ * (exp ((t / 2) • A) * exp ((t / 2) • B)) := by
                rw [hAh.exp.eq, hBh.exp.eq]
                simp only [Matrix.mul_assoc]
        _ = Sᴴ * S := by
                simp only [S, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hX_eq : X t = (star (UA : Matrix (Fin n) (Fin n) ℝ)) * S * (UB : Matrix (Fin n) (Fin n) ℝ) := by
      have hSA : (star (UA : Matrix (Fin n) (Fin n) ℝ)) * exp ((t / 2) • A) =
          diagonal (fun i => Real.exp ((t / 2) * hA.eigenvalues i)) *
            star (UA : Matrix (Fin n) (Fin n) ℝ) := by
        rw [exp_smul_hermitian A hA (t / 2), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Unitary.coe_star_mul_self UA, Matrix.one_mul]
      have hSB : exp ((t / 2) • B) * (UB : Matrix (Fin n) (Fin n) ℝ) =
          (UB : Matrix (Fin n) (Fin n) ℝ) *
            diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j)) := by
        rw [exp_smul_hermitian B hB (t / 2), Matrix.mul_assoc, Matrix.mul_assoc,
          Unitary.coe_star_mul_self UB, Matrix.mul_one]
      have hconj : (star (UA : Matrix (Fin n) (Fin n) ℝ)) * S * (UB : Matrix (Fin n) (Fin n) ℝ) =
          diagonal (fun i => Real.exp ((t / 2) * hA.eigenvalues i)) * W *
            diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j)) := by
        calc
          (star (UA : Matrix (Fin n) (Fin n) ℝ)) * S * (UB : Matrix (Fin n) (Fin n) ℝ)
              = ((star (UA : Matrix (Fin n) (Fin n) ℝ)) * exp ((t / 2) • A)) *
                  (exp ((t / 2) • B) * (UB : Matrix (Fin n) (Fin n) ℝ)) := by
                    simp only [S, Matrix.mul_assoc]
          _ = diagonal (fun i => Real.exp ((t / 2) * hA.eigenvalues i)) *
                (star (UA : Matrix (Fin n) (Fin n) ℝ) * (UB : Matrix (Fin n) (Fin n) ℝ)) *
                diagonal (fun j => Real.exp ((t / 2) * hB.eigenvalues j)) := by
                    rw [hSA, hSB]
                    simp only [Matrix.mul_assoc]
          _ = _ := rfl
      rw [hconj]
      ext i j
      simp only [X, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [mul_add, Real.exp_add]
      ring
    have hnormS : ‖X t‖ = ‖S‖ := by
      rw [hX_eq, l2_opNorm_mul_unitary, ← Unitary.coe_star, l2_opNorm_unitary_mul]
    rw [hprod, Matrix.l2_opNorm_conjTranspose_mul_self, sq, hnormS]
  constructor
  · rintro ⟨C, hC⟩ i j hWij
    by_contra hpos
    push Not at hpos
    have habs_pos : 0 < |W i j| := abs_pos.mpr hWij
    have hrate_pos : 0 < (hA.eigenvalues i + hB.eigenvalues j) / 2 := by linarith
    have hbound : ∀ t : ℝ, 0 ≤ t →
        (|W i j| * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j))) ^ 2 ≤ C := by
      intro t ht
      have hentry : |W i j| * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j)) ≤ ‖X t‖ := by
        have h1 := abs_entry_le_l2_opNorm (X t) i j
        have h2 : |X t i j| = |W i j| * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j)) := by
          simp only [X, abs_mul, abs_of_pos (Real.exp_pos _)]
        rwa [h2] at h1
      calc
        (|W i j| * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j))) ^ 2
            ≤ ‖X t‖ ^ 2 := by
              exact pow_le_pow_left₀ (by positivity) hentry 2
        _ = ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ := (hnorm_eq t).symm
        _ ≤ C := hC t ht
    let M : ℝ := max 1 (C + 1)
    let t : ℝ := (2 * (M / |W i j|)) / (hA.eigenvalues i + hB.eigenvalues j)
    have ht_nonneg : 0 ≤ t := by positivity
    have ht_mul : (t / 2) * (hA.eigenvalues i + hB.eigenvalues j) = M / |W i j| := by
      have hsum_ne : hA.eigenvalues i + hB.eigenvalues j ≠ 0 := by linarith
      dsimp only [t]
      field_simp [hsum_ne]
    have hexp_ge : M / |W i j| + 1 ≤ Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j)) := by
      rw [ht_mul]
      linarith [Real.add_one_le_exp (M / |W i j|)]
    have hmul_ge : M < |W i j| * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j)) := by
      have h1 : |W i j| * (M / |W i j| + 1) = M + |W i j| := by
        field_simp [ne_of_gt habs_pos]
      have h2 : M + |W i j| ≤
          |W i j| * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j)) := by
        rw [← h1]
        exact mul_le_mul_of_nonneg_left hexp_ge habs_pos.le
      linarith
    have hM_ge1 : 1 ≤ M := le_max_left _ _
    have hM_gtC : C < M := by linarith [le_max_right (1 : ℝ) (C + 1)]
    have hsq_gt : C < (|W i j| * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j))) ^ 2 := by
      have hM_le_sq : M ≤ M ^ 2 := by nlinarith
      have hsq_lt : M ^ 2 <
          (|W i j| * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j))) ^ 2 := by
        nlinarith
      linarith
    linarith [hbound t ht_nonneg]
  · intro hcond
    refine ⟨(∑ i : Fin n, ∑ j : Fin n, |W i j|) ^ 2, fun t ht => ?_⟩
    rw [hnorm_eq t]
    have hX_le : ‖X t‖ ≤ ∑ i : Fin n, ∑ j : Fin n, |W i j| := by
      calc
        ‖X t‖ ≤ ∑ i : Fin n, ∑ j : Fin n, |X t i j| := l2_opNorm_le_sum_abs (X t)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |W i j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hWij : W i j = 0
          · simp [X, hWij]
          · have hsum_le : hA.eigenvalues i + hB.eigenvalues j ≤ 0 := hcond i j hWij
            have hexp_le : Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j)) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              nlinarith
            simp only [X, abs_mul, abs_of_pos (Real.exp_pos _)]
            calc
              |W i j| * Real.exp ((t / 2) * (hA.eigenvalues i + hB.eigenvalues j))
                  ≤ |W i j| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
              _ = |W i j| := mul_one _
    exact pow_le_pow_left₀ (norm_nonneg _) hX_le 2

end OMA.P_mo_387043

theorem OMA.solution : type_of% @OMA.S_mo_387043.main := OMA.P_mo_387043.solution
