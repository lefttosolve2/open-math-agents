import OMAStatements.S_mo_403114

open Filter Matrix Set
open scoped ContDiff Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403114.main) := by
  classical
  intro h
  let f : ℝ × ℝ → ℝ := fun z => expNegInvGlue (z.1 - z.2)
  have hf : ContDiff ℝ ∞ f := expNegInvGlue.contDiff.comp (contDiff_fst.sub contDiff_snd)
  obtain ⟨p, q, a, b, c, d, _, _, hc, hd, hden, heq⟩ := h f hf
  let den : ℝ × ℝ → ℝ := fun z => ∑ i, c i z.1 * d i z.2
  have hcont : Continuous den := by
    have hc' (i : Fin q) : Continuous (c i) := (hc i).continuous
    have hd' (i : Fin q) : Continuous (d i) := (hd i).continuous
    unfold den
    fun_prop
  have hne : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), den z ≠ 0 :=
    ((isClosed_singleton : IsClosed ({0} : Set ℝ)).isOpen_compl.preimage hcont).mem_nhds
      (by simpa [den] using hden)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hne.and heq)
  let δ := r / (2 * ((p : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : 2 * ((p : ℝ) + 1) * δ = r := by dsimp [δ]; field_simp <;> ring
  let x (i : Fin (p + 1)) : ℝ := (2 * (i.val : ℝ) + 1) * δ
  let y (i : Fin (p + 1)) : ℝ := (2 * (i.val : ℝ)) * δ
  have hcoef (i : Fin (p + 1)) : (i.val : ℝ) ≤ p := by
    exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have hx (i : Fin (p + 1)) : 0 ≤ x i ∧ x i < r := by
    refine ⟨by dsimp [x]; positivity, ?_⟩
    rw [← hδr]
    exact mul_lt_mul_of_pos_right (by linarith [hcoef i]) hδ
  have hy (i : Fin (p + 1)) : 0 ≤ y i ∧ y i < r := by
    refine ⟨by dsimp [y]; positivity, ?_⟩
    rw [← hδr]
    exact mul_lt_mul_of_pos_right (by linarith [hcoef i]) hδ
  have hmem (i j : Fin (p + 1)) : (x i, y j) ∈ Metric.ball ((0, 0) : ℝ × ℝ) r := by
    change max (dist (x i) 0) (dist (y j) 0) < r
    simpa [Real.dist_eq, abs_of_nonneg (hx i).1, abs_of_nonneg (hy j).1] using ⟨(hx i).2, (hy j).2⟩
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.of fun i j => f (x i, y j) * den (x i, y j)
  let A : Matrix (Fin (p + 1)) (Fin p) ℝ := Matrix.of fun i j => a j (x i)
  let B : Matrix (Fin p) (Fin (p + 1)) ℝ := Matrix.of fun i j => b i (y j)
  have hM : M = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    exact (hball (hmem i j)).2
  have htri : M.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hxy : x i - y j ≤ 0 := by
      apply sub_nonpos.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
    simp [M, f, expNegInvGlue.zero_of_nonpos hxy]
  have hdiag (i : Fin (p + 1)) : M i i ≠ 0 := by
    have hi : x i - y i = δ := by dsimp [x, y]; ring
    exact mul_ne_zero (expNegInvGlue.pos_of_pos (hi.symm ▸ hδ)).ne' (hball (hmem i i)).1
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hdiag i
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hrank : M.rank = p + 1 := by rw [Matrix.rank_of_isUnit M hu, Fintype.card_fin]
  have hsmall : M.rank ≤ p := hM ▸ (Matrix.rank_mul_le_left A B).trans A.rank_le_width
  omega
