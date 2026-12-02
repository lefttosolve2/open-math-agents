import OMAStatements.S_mo_425658

/- References:
De vinci, Sudakov's lower bound type inequality for supremum of Chi-squared random variables (2022), https://mathoverflow.net/questions/425658
-/

open OMA.S_mo_425658 MeasureTheory ProbabilityTheory

private def keep {n : ℕ} (i j : Fin n) : ℝ := if j = i then 0 else 1

private def dropCoord {n : ℕ} (i : Fin n) : Mat n :=
  Matrix.diagonal (keep i)

private lemma dropCoord_properties {n : ℕ} (i : Fin (n + 1)) :
    (dropCoord i).transpose = dropCoord i ∧
      dropCoord i * dropCoord i = dropCoord i ∧ (dropCoord i).rank = n := by
  classical
  refine ⟨by simp [dropCoord], ?_, ?_⟩
  · rw [dropCoord, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases h : j = i <;> simp [keep, h]
  · rw [dropCoord, Matrix.rank_diagonal, Fintype.card_subtype]
    have h : Finset.univ.filter (fun j => keep i j ≠ 0) =
        Finset.univ.erase i := by
      ext j
      by_cases hji : j = i <;> simp [keep, hji]
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp

private lemma dropCoord_apply {n : ℕ} (i j : Fin n) (x : Vec n) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (dropCoord i) x).ofLp j = keep i j * x.ofLp j := by
  have h := congrArg WithLp.ofLp
    (Matrix.toEuclideanCLM_toLp (𝕜 := ℝ) (dropCoord i) x.ofLp)
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (dropCoord i) x).ofLp =
    (dropCoord i).mulVec x.ofLp at h
  rw [h, dropCoord, Matrix.mulVec_diagonal]

private lemma dropCoord_separated {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    1 ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (dropCoord i - dropCoord j)‖ := by
  let e : Vec n := EuclideanSpace.single i 1
  let L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (dropCoord i - dropCoord j)
  have hcoord : (L e).ofLp i = -1 := by
    change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (dropCoord i - dropCoord j) e).ofLp i = -1
    rw [map_sub]
    change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (dropCoord i) e).ofLp i -
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (dropCoord j) e).ofLp i = -1
    rw [dropCoord_apply, dropCoord_apply]
    simp [keep, hij, e]
  calc
    1 = ‖(L e).ofLp i‖ := by simp [hcoord]
    _ ≤ ‖L e‖ := PiLp.norm_apply_le (L e) i
    _ ≤ ‖L‖ * ‖e‖ := L.le_opNorm e
    _ = ‖L‖ := by simp [e]

private lemma dropCoord_bound {n : ℕ} (i : Fin n) (x : Vec n) :
    quadratic (dropCoord i) x ≤ ‖x‖ ^ 2 := by
  unfold quadratic
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [dropCoord_apply]
  by_cases h : j = i <;> simp [keep, h, sq_nonneg]

private lemma stdGaussian_norm_sq {n : ℕ} :
    Integrable (fun x : Vec n => ‖x‖ ^ 2) (stdGaussian (Vec n)) ∧
      (∫ x : Vec n, ‖x‖ ^ 2 ∂stdGaussian (Vec n)) = (n : ℝ) := by
  have hInt (i : Fin n) :
      Integrable (fun x : Vec n => (x.ofLp i) ^ 2) (stdGaussian (Vec n)) :=
    (IsGaussian.memLp_dual (stdGaussian _) (EuclideanSpace.proj i) 2 (by norm_num)).integrable_sq
  have hMoment (i : Fin n) :
      (∫ x : Vec n, (x.ofLp i) ^ 2 ∂stdGaussian (Vec n)) = 1 := by
    let u : Vec n := EuclideanSpace.single i 1
    let L := innerSL ℝ u
    have h := variance_dual_stdGaussian L
    rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian] at h
    simpa [L, u, EuclideanSpace.inner_single_left] using h
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨integrable_finsetSum _ (fun i _ => hInt i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp [hMoment]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425658.main) := by
  classical
  rintro ⟨C, hC, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (1 / C))
  have hn' : Real.exp (1 / C) < ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hlog : 1 < C * Real.log ((n + 1 : ℕ) : ℝ) := by
    have hlt := (Real.lt_log_iff_exp_lt (by positivity)).mpr hn'
    simpa [mul_comm] using (div_lt_iff₀ hC).mp hlt
  let embedding : Fin (n + 1) ↪ Mat (n + 1) :=
    ⟨dropCoord, by
      intro i j heq
      by_contra hij
      have hsep := dropCoord_separated hij
      exact (not_le_of_gt zero_lt_one) (by simpa [heq] using hsep)⟩
  let P := Finset.univ.map embedding
  have hP : P.Nonempty := Finset.univ_nonempty.map
  have hcard : P.card = n + 1 := by simp [P]
  have hproj : ∀ A ∈ P, A.transpose = A ∧ A * A = A ∧ A.rank = n := by
    intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
    exact dropCoord_properties i
  have hsep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
      1 ≤ ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℝ) (A - B)‖ := by
    intro A hA B hB hAB
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hB
    exact dropCoord_separated (fun heq => hAB (congrArg embedding heq))
  have hupper : (∫ x, maxQuadratic P hP x ∂stdGaussian (Vec (n + 1))) ≤
      ((n + 1 : ℕ) : ℝ) := by
    obtain ⟨hInt, hMoment⟩ := stdGaussian_norm_sq (n := n + 1)
    rw [← hMoment]
    refine integral_mono_of_nonneg (ae_of_all _ ?_) hInt (ae_of_all _ ?_)
    · intro x
      obtain ⟨A, hA⟩ := hP
      exact (sq_nonneg _).trans (Finset.le_sup' (quadratic · x) hA)
    · intro x
      apply Finset.sup'_le
      intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
      exact dropCoord_bound i x
  have hclaim := h (n + 1) n P hP hproj 1 zero_lt_one P (Finset.Subset.refl P) hP hsep
  simp only [hcard, one_pow, mul_one] at hclaim
  push_cast at hupper
  linarith
