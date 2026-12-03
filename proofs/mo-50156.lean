import OMAStatements.S_mo_50156
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by
  open OMA.S_mo_50156 Finset in
  intro h
  let A : Vec →ₗ[ℝ] ℝ := ∑ i : Fin 3, LinearMap.proj i
  let e (i : Fin 3) : Vec := Pi.single i 1
  have hA (x : Vec) : A x = ∑ i, x i := by simp [A,LinearMap.sum_apply]
  have hRange : LinearMap.range A = ⊤ := by
    apply LinearMap.range_eq_top.2
    intro r
    refine ⟨Pi.single 0 r,?_⟩
    simp [hA,Pi.single_apply,Fin.sum_univ_three]
  have hV : Module.finrank ℝ A.ker = 2 := by
    have hh := A.finrank_range_add_finrank_ker
    rw [hRange] at hh
    simp at hh
    omega
  obtain ⟨W,hW,hnorm⟩ := h A.ker hV
  have hcompact : IsCompact (testBall W) := by
    apply (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset
    · have hCon : Continuous (fun y : Vec => ∑ j, |y j|) := by fun_prop
      exact W.closed_of_finiteDimensional.inter (isClosed_le hCon continuous_const)
    · intro y hy
      have hy' := hy.2
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      intro i
      rw [Real.norm_eq_abs]
      exact (single_le_sum (fun j _ => abs_nonneg (y j)) (mem_univ i)).trans hy'
  have hzero : (0 : Vec) ∈ testBall W := by
    exact ⟨W.zero_mem,by simp⟩
  have hBasis (i : Fin 3) : e i ∈ W := by
    let x (j : Fin 3) : ℝ := if j = i then 1 else -1/2
    have hx : x ∈ A.ker := by
      rw [LinearMap.mem_ker,hA]
      have hx' (j : Fin 3) : x j = -1/2 + (if j=i then 3/2 else 0) := by
        by_cases hj : j=i <;> norm_num [x,hj]
      simp_rw [hx']
      rw [sum_add_distrib]
      norm_num
    have hnormx : ‖x‖ = 1 := by
      apply le_antisymm
      · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
        intro j
        by_cases hj : j = i <;> norm_num [x,hj,Real.norm_eq_abs]
      · simpa [x] using norm_le_pi_norm x i
    have hCon : Continuous (pairing x) := by
      unfold pairing
      fun_prop
    have hAtt := (hcompact.image hCon).sSup_mem (Set.Nonempty.image _ ⟨0,hzero⟩)
    rw [← hnorm x hx,hnormx] at hAtt
    obtain ⟨y,hy,hyp⟩ := hAtt
    have hyS : ∑ j, |y j| ≤ 1 := hy.2
    let d (j : Fin 3) := |y j| - x j * y j
    have hd (j : Fin 3) : 0 ≤ d j := by
      dsimp [d]
      by_cases hj : j = i
      · simp only [x,hj,if_true,one_mul]
        exact sub_nonneg.mpr (le_abs_self _)
      · simp only [x,hj,if_false]
        linarith [neg_le_abs (y j),abs_nonneg (y j)]
    have hdS : ∑ j, d j ≤ 0 := by
      change ∑ j, (|y j| - x j * y j) ≤ 0
      rw [sum_sub_distrib,show (∑ j, x j * y j) = 1 from hyp]
      linarith
    have hY (j : Fin 3) (hj : j ≠ i) : y j = 0 := by
      have hz : d j = 0 := le_antisymm
        ((single_le_sum (f := d) (fun k _ => hd k) (mem_univ j)).trans hdS) (hd j)
      simp only [d,x,hj,if_false] at hz
      have hAbs : |y j| = 0 := by linarith [neg_le_abs (y j),abs_nonneg (y j)]
      exact abs_eq_zero.mp hAbs
    have hPai : pairing x y = y i := by
      unfold pairing
      rw [sum_eq_single i]
      · simp [x]
      · intro j _ hj
        rw [hY j hj, mul_zero]
      · simp
    have hYi : y i = 1 := hPai.symm.trans hyp
    have hEq : y = e i := by
      funext j
      by_cases hj : j = i
      · subst j
        simpa [e] using hYi
      · simp [e,Pi.single_apply,hj,Ne.symm hj,hY j hj]
    exact hEq ▸ hy.1
  have hTop : W = ⊤ := by
    apply Submodule.eq_top_iff'.2
    intro v
    have hv : (∑ i, v i • e i) ∈ W := W.sum_mem fun i _ => W.smul_mem _ (hBasis i)
    have he : (∑ i, v i • e i) = v := by
      ext i
      simp [e,Finset.sum_apply,Pi.single_apply]
    rwa [he] at hv
  rw [hTop] at hW
  simp at hW
