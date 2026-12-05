import OMAStatements.S_mo_230455

namespace OMA.P_mo_230455

open OMA.S_mo_230455 Matrix

private lemma frobeniusSq_eq_re_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusSq A = (A * Aᴴ).trace.re := by
  have hterm : ∀ i j : Fin n, (A i j * star (A i j)).re = ‖A i j‖ ^ 2 := by
    intro i j
    have hmul : A i j * star (A i j) = ((Complex.normSq (A i j) : ℝ) : ℂ) :=
      Complex.mul_conj (A i j)
    rw [hmul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  unfold frobeniusSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hterm i j).symm

private lemma frobeniusSq_unitary_conj {n : ℕ} {U V X : Matrix (Fin n) (Fin n) ℂ}
    (hU : UnitaryMatrix U) (hV : UnitaryMatrix V) :
    frobeniusSq (V * X * Uᴴ) = frobeniusSq X := by
  rw [frobeniusSq_eq_re_trace, frobeniusSq_eq_re_trace]
  have htr : (V * X * Uᴴ * (V * X * Uᴴ)ᴴ).trace = (X * Xᴴ).trace := by
    calc
      (V * X * Uᴴ * (V * X * Uᴴ)ᴴ).trace
          = (V * X * Uᴴ * (U * (Xᴴ * Vᴴ))).trace := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose]
      _ = (V * (X * (Uᴴ * U) * Xᴴ) * Vᴴ).trace := by
              simp only [Matrix.mul_assoc]
      _ = (V * (X * Xᴴ) * Vᴴ).trace := by
              rw [hU.1, Matrix.mul_one]
      _ = (Vᴴ * V * (X * Xᴴ)).trace := by
              rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (X * Xᴴ).trace := by
              rw [hV.1, Matrix.one_mul]
  rw [htr]

theorem solution :
    ∀ (n : ℕ) (U V : Matrix (Fin n) (Fin n) ℂ) (lams ν : Fin n → ℂ),
      UnitaryMatrix U → UnitaryMatrix V →
      ∃ π : Equiv.Perm (Fin n),
        (∑ i, ‖lams i - ν (π i)‖ ^ 2) ≤
          frobeniusSq (U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ) := by
  intro n U V lams ν hU hV
  set W : Matrix (Fin n) (Fin n) ℂ := Vᴴ * U
  have hW1 : Wᴴ * W = 1 := by
    calc
      Wᴴ * W = Uᴴ * (V * Vᴴ) * U := by
        simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = 1 := by rw [hV.2, Matrix.mul_one, hU.1]
  have hW2 : W * Wᴴ = 1 := by
    calc
      W * Wᴴ = Vᴴ * (U * Uᴴ) * V := by
        simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = 1 := by rw [hU.2, Matrix.mul_one, hV.1]
  set X : Matrix (Fin n) (Fin n) ℂ := W * diagonal lams - diagonal ν * W
  have hdiff : U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ = V * X * Uᴴ := by
    symm
    calc
      V * X * Uᴴ
          = V * (W * diagonal lams) * Uᴴ - V * (diagonal ν * W) * Uᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = (V * Vᴴ) * U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ * (U * Uᴴ) := by
              simp only [W, Matrix.mul_assoc]
      _ = U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ := by
              rw [hV.2, hU.2, Matrix.one_mul, Matrix.mul_one]
  have hfrob : frobeniusSq (U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ) = frobeniusSq X := by
    rw [hdiff]
    exact frobeniusSq_unitary_conj hU hV
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j => ‖W j i‖ ^ 2
  have hM : M ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => sq_nonneg _, fun i => ?_, fun j => ?_⟩
    · have h1 : ((Wᴴ * W) i i).re = 1 := by
        rw [hW1, Matrix.one_apply_eq, Complex.one_re]
      rw [Matrix.mul_apply, Complex.re_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, mul_comm]
      have hmul : W j i * star (W j i) = ((Complex.normSq (W j i) : ℝ) : ℂ) :=
        Complex.mul_conj (W j i)
      rw [hmul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · have h1 : ((W * Wᴴ) j j).re = 1 := by
        rw [hW2, Matrix.one_apply_eq, Complex.one_re]
      rw [Matrix.mul_apply, Complex.re_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply]
      have hmul : W j i * star (W j i) = ((Complex.normSq (W j i) : ℝ) : ℂ) :=
        Complex.mul_conj (W j i)
      rw [hmul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hX_entry : ∀ j i : Fin n, ‖X j i‖ ^ 2 = M i j * ‖lams i - ν j‖ ^ 2 := by
    intro j i
    have hval : X j i = W j i * (lams i - ν j) := by
      simp only [X, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      ring
    rw [hval, norm_mul, mul_pow]
  have hM_entry : ∀ i j : Fin n, M i j = ∑ σ : Equiv.Perm (Fin n), w σ * σ.permMatrix ℝ i j := by
    intro i j
    rw [← hw_eq]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  let g : Equiv.Perm (Fin n) → ℝ := fun σ => ∑ i : Fin n, ‖lams i - ν (σ i)‖ ^ 2
  have hperm_sum : ∀ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, ∑ j : Fin n, σ.permMatrix ℝ i j * ‖lams i - ν j‖ ^ 2 = g σ := by
    intro σ
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow : ∀ j : Fin n,
        σ.permMatrix ℝ i j * ‖lams i - ν j‖ ^ 2 =
          if j = σ i then ‖lams i - ν j‖ ^ 2 else 0 := by
      intro j
      change (σ.toPEquiv.toMatrix i j : ℝ) * ‖lams i - ν j‖ ^ 2 = _
      rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
      split_ifs <;> simp
    simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfrob_eq : frobeniusSq X = ∑ σ : Equiv.Perm (Fin n), w σ * g σ := by
    calc
      frobeniusSq X
          = ∑ j : Fin n, ∑ i : Fin n, M i j * ‖lams i - ν j‖ ^ 2 := by
              unfold frobeniusSq
              simp_rw [hX_entry]
      _ = ∑ i : Fin n, ∑ j : Fin n, M i j * ‖lams i - ν j‖ ^ 2 := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ∑ σ : Equiv.Perm (Fin n), w σ * σ.permMatrix ℝ i j * ‖lams i - ν j‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hM_entry i j, Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
            w σ * σ.permMatrix ℝ i j * ‖lams i - ν j‖ ^ 2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n,
            w σ * σ.permMatrix ℝ i j * ‖lams i - ν j‖ ^ 2 := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), w σ * g σ := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [← hperm_sum σ, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨π, -, hπ_min⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  refine ⟨π, ?_⟩
  rw [hfrob, hfrob_eq]
  calc
    g π = (∑ σ : Equiv.Perm (Fin n), w σ) * g π := by rw [hw_sum, one_mul]
    _ = ∑ σ : Equiv.Perm (Fin n), w σ * g π := Finset.sum_mul _ _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin n), w σ * g σ :=
      Finset.sum_le_sum fun σ _ =>
        mul_le_mul_of_nonneg_left (hπ_min σ (Finset.mem_univ σ)) (hw_nonneg σ)

end OMA.P_mo_230455

theorem OMA.solution : type_of% @OMA.S_mo_230455.main := OMA.P_mo_230455.solution
