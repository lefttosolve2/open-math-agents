import OMAStatements.S_mo_210153

open scoped RealInnerProductSpace
open OMA.S_mo_210153

private theorem distanceSum_eq {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) :
    (∑ i ∈ S, ∑ j ∈ S, ‖X i - X j‖ ^ 2) = 2 * momentScore X S := by
  have hinner :
      (∑ i ∈ S, ∑ j ∈ S, inner ℝ (X i) (X j)) = ‖∑ i ∈ S, X i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hinner, momentScore]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_210153.main := by
  intro N d n hn X
  classical
  let candidates := (Finset.univ : Finset (Fin N)).powersetCard n
  have hn' : n ≤ (Finset.univ : Finset (Fin N)).card := by simpa using hn
  obtain ⟨U, hU⟩ := Finset.powersetCard_nonempty.mpr hn'
  have hnonempty : candidates.toList ≠ [] := by
    intro h
    have hmem : U ∈ candidates.toList := Finset.mem_toList.mpr hU
    simp [h] at hmem
  cases h : candidates.toList.argmax (momentScore X) with
  | none => exact False.elim (hnonempty (List.argmax_eq_none.mp h))
  | some S =>
    have hS : S ∈ candidates.toList.argmax (momentScore X) := by simp [h]
    refine ⟨S, h, (Finset.mem_powersetCard.mp
      (Finset.mem_toList.mp (List.argmax_mem hS))).2, ?_⟩
    intro T hT
    have hTm : T ∈ candidates.toList := Finset.mem_toList.mpr
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩)
    rw [distanceSum_eq, distanceSum_eq]
    exact mul_le_mul_of_nonneg_left (List.le_of_mem_argmax hTm hS) (by norm_num)
