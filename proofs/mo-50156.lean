import OMAStatements.S_mo_50156

open OMA.S_mo_50156
open scoped BigOperators

private def coordSum : Vec →ₗ[ℝ] ℝ :=
  ∑ i : Fin 3, LinearMap.proj i

private lemma coordSum_apply (x : Vec) : coordSum x = ∑ j, x j := by
  simp [coordSum, LinearMap.sum_apply]

private lemma sum_single_coord (i : Fin 3) (r : ℝ) :
    (∑ j, Pi.single i r j) = r := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

private lemma compact_testBall (W : Submodule ℝ Vec) : IsCompact (testBall W) := by
  apply (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset
  · change IsClosed ((W : Set Vec) ∩ {y : Vec | ∑ j, |y j| ≤ 1})
    refine W.closed_of_finiteDimensional.inter (isClosed_le ?_ continuous_const)
    fun_prop
  · intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    exact (Finset.single_le_sum (f := fun k => |y k|) (fun k _ => abs_nonneg (y k))
      (Finset.mem_univ j)).trans hy.2

private lemma norming_coordinate (W : Submodule ℝ Vec)
    (hW : ∀ x ∈ coordSum.ker, ‖x‖ = sSup (pairing x '' testBall W))
    (i : Fin 3) : Pi.single i (1 : ℝ) ∈ W := by
  let x : Vec := fun j => (3 / 2 : ℝ) * (Pi.single i (1 : ℝ) : Vec) j - 1 / 2
  have hxi : x i = 1 := by norm_num [x]
  have hxj (j : Fin 3) (h : j ≠ i) : x j = -(1 / 2 : ℝ) := by
    simp [x, Pi.single_eq_of_ne h]
  have hxV : x ∈ coordSum.ker := by
    rw [LinearMap.mem_ker, coordSum_apply]
    norm_num [x, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_single_coord]
  have hnorm : ‖x‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_) ?_
    · intro j
      by_cases h : j = i
      · simp [h, hxi]
      · norm_num [hxj j h, Real.norm_eq_abs, abs_of_nonpos]
    · simpa [hxi] using (norm_le_pi_norm x i)
  obtain ⟨y, hy, hymax⟩ := (compact_testBall W).exists_isMaxOn (f := pairing x)
    ⟨0, by simp [testBall]⟩ (by unfold pairing; fun_prop)
  have hyval : pairing x y = 1 := by
    have hgreat : IsGreatest (pairing x '' testBall W) (pairing x y) :=
      ⟨⟨y, hy, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hymax hz⟩
    rw [← hgreat.csSup_eq, ← hW x hxV, hnorm]
  have ht (j : Fin 3) (h : j ≠ i) : x j * y j ≤ |y j| := by
    rw [hxj j h]
    nlinarith [neg_abs_le (y j), abs_nonneg (y j)]
  have hyzero (j : Fin 3) (h : j ≠ i) : y j = 0 := by
    by_contra hne
    have hlt : x j * y j < |y j| := by
      rw [hxj j h]
      nlinarith [neg_abs_le (y j), abs_pos.mpr hne]
    have hs : pairing x y < ∑ k, |y k| := by
      apply Finset.sum_lt_sum
      · intro k _
        by_cases hki : k = i
        · simpa [hki, hxi] using le_abs_self (y i)
        · exact ht k hki
      · exact ⟨j, Finset.mem_univ j, hlt⟩
    linarith [hy.2]
  have hyi : y i = 1 := by
    unfold pairing at hyval
    rw [Finset.sum_eq_single i (fun j _ h => by simp [hyzero j h]) (by simp),
      hxi, one_mul] at hyval
    exact hyval
  have hsingle : y = Pi.single i (1 : ℝ) := by
    funext j
    by_cases h : j = i
    · simp [h, hyi]
    · simp [hyzero j h, Pi.single_eq_of_ne h]
  exact hsingle ▸ hy.1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by
  intro h
  have hsurj : Function.Surjective coordSum := fun r =>
    ⟨Pi.single (0 : Fin 3) r, by rw [coordSum_apply, sum_single_coord]⟩
  have hd := coordSum.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at hd
  have hdim : Module.finrank ℝ coordSum.ker = 2 := by
    simp at hd
    omega
  obtain ⟨W, hWdim, hW⟩ := h coordSum.ker hdim
  have hb : Submodule.span ℝ (Set.range (Pi.basisFun ℝ (Fin 3))) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simpa [Pi.basisFun_apply] using norming_coordinate W hW i
  rw [Module.Basis.span_eq, top_le_iff] at hb
  rw [hb, finrank_top, Module.finrank_fintype_fun_eq_card] at hWdim
  simp at hWdim
