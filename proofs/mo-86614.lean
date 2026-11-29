import OMAStatements.S_mo_86614

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_86614.main := by
  intro m n A
  constructor
  · intro ⟨x, hx, hAx⟩ y hy hAy
    have h1 : ∑ i, y i * A.mulVec x i = ∑ j, A.transpose.mulVec y j * x j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h4 : ∑ j, A.transpose.mulVec y j * x j ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hAy j) (hx j).le
    have h2 : ∀ i ∈ Finset.univ, 0 ≤ y i * A.mulVec x i := fun i _ => mul_nonneg (hy i) (hAx i).le
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1
      (le_antisymm (h1 ▸ h4) (Finset.sum_nonneg h2))
    funext i
    exact (mul_eq_zero.1 (h3 i (Finset.mem_univ i))).resolve_right (hAx i).ne'
  · intro h
    let L := A.transpose.mulVecLin
    have hd : Disjoint (L '' stdSimplex ℝ (Fin m)) (Set.Iic (0 : Fin n → ℝ)) := by
      rw [Set.disjoint_left]
      rintro z ⟨y, hy, rfl⟩ hz
      have h0 := h y hy.1 (fun j => hz j)
      have := hy.2
      simp [h0] at this
    obtain ⟨f, s, t, hfK, hst, hfC⟩ :=
      geometric_hahn_banach_compact_closed ((convex_stdSimplex ℝ (Fin m)).linear_image L)
        ((isCompact_stdSimplex ℝ (Fin m)).image L.continuous_of_finiteDimensional)
        (convex_Iic (0 : Fin n → ℝ)) isClosed_Iic hd
    have ht : t < 0 := by simpa using hfC 0 (Set.mem_Iic.2 le_rfl)
    obtain ⟨x, hxdef⟩ : ∃ x : Fin n → ℝ, ∀ j, x j = -f (Pi.single j 1) := ⟨_, fun _ => rfl⟩
    have hx : ∀ j, 0 ≤ x j := by
      intro j
      rw [hxdef]
      by_contra hc
      have hp : 0 < f (Pi.single j 1) := by linarith
      have hm : (Pi.single j (t / f (Pi.single j 1)) : Fin n → ℝ) ∈ Set.Iic (0 : Fin n → ℝ) := by
        intro k
        rw [Pi.single_apply]
        split
        · exact (div_neg_of_neg_of_pos ht hp).le
        · exact le_rfl
      have h5 := hfC _ hm
      have : (Pi.single j (t / f (Pi.single j 1)) : Fin n → ℝ)
          = (t / f (Pi.single j 1)) • Pi.single j 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at h5
      exact lt_irrefl _ h5
    have hf : ∀ z : Fin n → ℝ, f z = -∑ j, z j * x j := by
      intro z
      conv_lhs => rw [pi_eq_sum_univ' z]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, hxdef, mul_neg, neg_neg]
    have hA : ∀ i, -s < A.mulVec x i := by
      intro i
      have h1 := hfK (L (Pi.single i 1)) ⟨_, single_mem_stdSimplex ℝ i, rfl⟩
      have h2 : L (Pi.single i 1) = A i := by
        funext j
        simp [L]
      rw [h2, hf] at h1
      have : A.mulVec x i = ∑ j, A i j * x j := rfl
      linarith
    obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∑ i, ∑ j, |A i j| := ⟨_, rfl⟩
    have hM : 0 ≤ M := hMdef ▸ Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have hs : 0 < -s := by linarith
    obtain ⟨e, he, h3⟩ : ∃ e : ℝ, 0 < e ∧ e * (M + 1) = -s :=
      ⟨-s / (M + 1), div_pos hs (by linarith), div_mul_cancel₀ _ (by linarith)⟩
    refine ⟨fun j => x j + e, fun j => by linarith [hx j], fun i => ?_⟩
    have h1 : A.mulVec (fun j => x j + e) i = A.mulVec x i + (∑ j, A i j) * e := by
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    have h2 : -M ≤ ∑ j, A i j := by
      have a : ∑ j, |A i j| ≤ M := hMdef ▸
          Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have b := (abs_le.1 ((Finset.abs_sum_le_sum_abs (fun j => A i j) Finset.univ).trans a)).1
      exact b
    have h4 := mul_le_mul_of_nonneg_right h2 he.le
    rw [h1]
    nlinarith [hA i]
