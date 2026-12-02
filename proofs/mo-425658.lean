import OMAStatements.S_mo_425658
import Mathlib

namespace W283

open MeasureTheory ProbabilityTheory

noncomputable def Aco (n : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun j => if j = i then 0 else 1)

lemma Aco_inj (n : ℕ) : Function.Injective (Aco n) := by
  intro i j h
  by_contra hij
  have := congrFun (congrFun h i) i
  simp [Aco, Matrix.diagonal_apply_eq, hij] at this

lemma Aco_props (n : ℕ) (i : Fin n) :
    (Aco n i).transpose = Aco n i ∧ Aco n i * Aco n i = Aco n i ∧ (Aco n i).rank = n - 1 := by
  refine ⟨by simp [Aco], ?_, ?_⟩
  · simp only [Aco, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; split_ifs <;> simp
  · rw [Aco, Matrix.rank_diagonal]
    have : (Finset.univ.filter fun j : Fin n => (if j = i then (0:ℝ) else 1) ≠ 0) =
        Finset.univ.erase i := by
      ext j; by_cases h : j = i <;> simp [h]
    simp only [Fintype.card_subtype]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp

lemma Aco_sep (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (1:ℝ) ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Aco n i - Aco n j)‖ := by
  set f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Aco n i - Aco n j)
  have hv : ‖f (EuclideanSpace.single i 1)‖ = 1 := by
    have : f (EuclideanSpace.single i 1) = - EuclideanSpace.single i 1 := by
      ext k
      simp only [f, EuclideanSpace.single, Matrix.ofLp_toEuclideanCLM]
      simp [Aco, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases hk : k = i
      · subst hk; simp [hij]
      · simp [hk]
    rw [this, norm_neg]; simp
  have := f.le_opNorm (EuclideanSpace.single i 1)
  rw [hv] at this; simpa using this

lemma quad_le (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    OMA.S_mo_425658.quadratic (Aco n i) x ≤ ‖x‖ ^ 2 := by
  unfold OMA.S_mo_425658.quadratic
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro j _
  simp only [Matrix.ofLp_toEuclideanCLM, Aco, Matrix.mulVec_diagonal]
  split_ifs <;> simp [sq_nonneg]

lemma int_sq_le (n : ℕ) : ∫ x, ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤ n := by
  have h1 : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 =
      ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i x) ^ 2 := by
    intro x; rw [EuclideanSpace.real_norm_sq_eq]; simp
  simp_rw [h1]
  rw [integral_finsetSum]
  · calc ∑ i, ∫ x, (EuclideanSpace.proj (𝕜 := ℝ) i x) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
        ≤ ∑ _i : Fin n, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          set L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj (𝕜 := ℝ) i
          have hv := variance_dual_stdGaussian L
          rw [variance_of_integral_eq_zero L.continuous.aemeasurable
            (integral_strongDual_stdGaussian L)] at hv
          rw [show (fun x => L x ^ 2) = (fun x => (L x) ^ 2) from rfl]
          rw [hv]
          have : ‖L‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
            intro x
            simp only [L, one_mul]
            exact PiLp.norm_apply_le x i
          nlinarith [norm_nonneg L]
      _ = n := by simp
  · intro i _
    exact (IsGaussian.memLp_dual _ (EuclideanSpace.proj (𝕜 := ℝ) i) 2 (by simp)).integrable_sq

end W283

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425658.main) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (1 / C))
  have hn1 : (1:ℝ) < n := by
    have := Real.add_one_le_exp (1 / C)
    have : 0 < 1 / C := by positivity
    linarith
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have hlog : 1 / C < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hn
  have hClog : 1 < C * Real.log n := by
    rw [div_lt_iff₀ hC] at hlog; linarith
  set P : Finset (Matrix (Fin n) (Fin n) ℝ) := Finset.univ.image (W283.Aco n)
  have hP : P.Nonempty := ⟨W283.Aco n ⟨0, hn0⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hcard : P.card = n := by
    rw [Finset.card_image_of_injective _ (W283.Aco_inj n)]; simp
  have key := h n (n - 1) P hP (by
      intro A hA
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hA
      exact W283.Aco_props n i) 1 one_pos P (subset_refl _) hP (by
      intro A hA B hB hAB
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hB
      exact W283.Aco_sep n i j (fun e => hAB (by rw [e])))
  have hle : ∫ x, OMA.S_mo_425658.maxQuadratic P hP x ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
      ≤ n := by
    refine le_trans ?_ (W283.int_sq_le n)
    apply integral_mono_of_nonneg
    · refine Filter.Eventually.of_forall (fun x => ?_)
      obtain ⟨A, hA⟩ := hP
      refine le_trans ?_ (Finset.le_sup' (fun A => OMA.S_mo_425658.quadratic A x) hA)
      unfold OMA.S_mo_425658.quadratic; positivity
    · exact (IsGaussian.memLp_two_id).integrable_norm_pow (by norm_num)
    · refine Filter.Eventually.of_forall (fun x => ?_)
      unfold OMA.S_mo_425658.maxQuadratic
      apply Finset.sup'_le
      intro A hA
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hA
      exact W283.quad_le n i x
  rw [hcard] at key
  have hs : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hs] at key
  nlinarith
