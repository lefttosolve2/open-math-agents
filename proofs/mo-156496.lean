import OMAStatements.S_mo_156496

open Finset Submodule OMA.S_mo_156496
open scoped RealInnerProductSpace

namespace OMA.X_mo_156496

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def axis {n : ℕ} (i : Fin n) : Space n := EuclideanSpace.single i 1

private lemma axis_norm {n : ℕ} (i : Fin n) : ‖axis i‖ = 1 := by simp [axis]

private lemma axis_inner {n : ℕ} {i j : Fin n} (h : i ≠ j) : ⟪axis i,axis j⟫ = 0 := by
  simp [axis,EuclideanSpace.inner_single_left,h]

private noncomputable def lev {n : ℕ} (A : Submodule ℝ (Space n)) (i : Fin n) :=
  ‖A.starProjection (axis i)‖ ^ 2

private lemma total {n : ℕ} (A : Submodule ℝ (Space n)) : ∑ i, lev A i = (Module.finrank ℝ A : ℝ) := by
  let b := stdOrthonormalBasis ℝ A
  calc ∑ i, lev A i = ∑ i, ∑ j, ⟪(b j : Space n),axis i⟫ ^ 2 := by
         apply Finset.sum_congr rfl
         intro i _
         have h := b.sum_sq_inner_right (A.orthogonalProjectionOnto (axis i))
         simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h
         exact h.symm
       _ = ∑ j, ∑ i, ⟪(b j : Space n),axis i⟫ ^ 2 := Finset.sum_comm
       _ = ∑ _ : Fin (Module.finrank ℝ A), (1:ℝ) := by
         apply Finset.sum_congr rfl
         intro j _
         have H := (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_inner_left (b j : Space n)
         have hj : ‖(b j : Space n)‖ = 1 := b.orthonormal.norm_eq_one j
         simpa only [EuclideanSpace.basisFun_apply,axis,hj,one_pow] using H
       _ = _ := by simp

private lemma move {n : ℕ} (A : Submodule ℝ (Space n)) (i j : Fin n) (c : ℝ)
    (hi : lev A i < c) (hj : c < lev A j) :
    ∃ B : Submodule ℝ (Space n), Module.finrank ℝ B = Module.finrank ℝ A ∧ lev B i = c ∧
      ∀ t, t ≠ i → t ≠ j → lev B t = lev A t := by
  have hij : i ≠ j := by rintro rfl; linarith
  let v (s : ℝ) := Real.cos s • axis i + Real.sin s • axis j
  let f (s : ℝ) := ‖A.starProjection (v s)‖^2
  have hcont : Continuous f := by dsimp [f,v]; fun_prop
  have h0 : f 0 = lev A i := by simp [f,v,lev]
  have h1 : f (Real.pi/2) = lev A j := by simp [f,v,lev]
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show (0:ℝ) ≤ Real.pi/2 by positivity) hcont.continuousOn
    (show c ∈ Set.Icc (f 0) (f (Real.pi/2)) by rw [h0,h1]; exact ⟨hi.le,hj.le⟩)
  have hv : ‖v s‖ = 1 := by
    have H : ‖v s‖^2 = 1 := by
      simp [v,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,axis_inner hij,norm_smul,axis_norm,
        Real.norm_eq_abs,sq_abs,Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (v s)]
  let W := (ℝ ∙ (axis i - v s))ᗮ
  let R := W.reflection
  let B := A.map R.toLinearEquiv.toLinearMap
  have hB (t) : lev B t = ‖A.starProjection (R (axis t))‖^2 := by
    simp [B,lev,starProjection_map_apply,R,Submodule.reflection_symm]
  refine ⟨B,R.toLinearEquiv.finrank_map_eq A,?_,?_⟩
  · rw [hB,show R (axis i) = v s from Submodule.reflection_sub ((axis_norm i).trans hv.symm)]
    exact hs
  · intro t hti htj
    have ht : axis t ∈ W := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      simp [v,inner_sub_left,inner_add_left,real_inner_smul_left,axis_inner hti.symm,axis_inner htj.symm,
        inner_sub_right,inner_add_right,real_inner_smul_right,axis_inner hti,axis_inner htj]
    rw [hB,show R (axis t) = axis t from Submodule.reflection_mem_subspace_eq_self ht]
    rfl

end OMA.X_mo_156496
open OMA.X_mo_156496
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_156496.main := by
  classical
  intro n k hn hk
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let c : ℝ := k/n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hnc : (n:ℝ)*c = k := by dsimp [c]; field_simp
  let chooseCoord (i : Fin k) : Fin n := i.castLE hk
  let base := Submodule.span ℝ (Set.range (fun i : Fin k => axis (chooseCoord i)))
  have base_rank : Module.finrank ℝ base = k := by
    have hlin := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.comp chooseCoord
      (fun i j h => Fin.ext (congrArg (fun j : Fin n => j.val) h))
    have hl : LinearIndependent ℝ (fun i : Fin k => axis (chooseCoord i)) := by
      have he : (fun i => axis (chooseCoord i)) = ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis ∘ chooseCoord) := by
        funext i
        exact (EuclideanSpace.basisFun_apply (Fin n) ℝ (chooseCoord i)).symm
      rw [he]; exact hlin
    simpa [base] using finrank_span_eq_card hl
  have sum_eq (A : Submodule ℝ (Space n)) (hA : Module.finrank ℝ A = k) :
      ∑ i, lev A i = ∑ _ : Fin n, c := by
    rw [total,hA]; simp [hnc]
  have up (A : Submodule ℝ (Space n)) : incoherence A ≤ 1 := by
    apply ciSup_le
    intro i
    change ‖A.starProjection (axis i)‖ ≤ 1
    simpa only [axis_norm] using A.norm_starProjection_apply_le (axis i)
  have down (A : Submodule ℝ (Space n)) (hA : Module.finrank ℝ A = k) : Real.sqrt c ≤ incoherence A := by
    obtain ⟨i,hi⟩ : ∃ i, c ≤ lev A i := by
      by_contra! h
      have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun i _ => h i)
      linarith [sum_eq A hA]
    have hm := le_ciSup (f := fun i => ‖A.starProjection (axis i)‖) (Finite.bddAbove_range _) i
    exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hi⟩).trans hm
  refine ⟨fun A hA => ⟨(total A).trans (by rw [hA]),down A hA,up A⟩,?_,?_⟩
  · let bad (A : Submodule ℝ (Space n)) := Finset.univ.filter (fun i => lev A i ≠ c)
    let P (m : ℕ) := ∃ A : Submodule ℝ (Space n), Module.finrank ℝ A = k ∧ (bad A).card = m
    have ex : ∃ m, P m := ⟨_,base,base_rank,rfl⟩
    obtain ⟨A,hA,hmin⟩ := Nat.find_spec ex
    have allEq : ∀ i, lev A i = c := by
      by_contra! hne
      obtain ⟨i,hi⟩ : ∃ i, lev A i < c := by
        by_contra! h
        have H := Finset.sum_lt_sum (fun i _ => h i) (by
          obtain ⟨i,hi⟩ := hne; exact ⟨i,Finset.mem_univ _,lt_of_le_of_ne (h i) hi.symm⟩)
        linarith [sum_eq A hA]
      obtain ⟨j,hj⟩ : ∃ j, c < lev A j := by
        by_contra! h
        have H := Finset.sum_lt_sum (fun i _ => h i) ⟨i,Finset.mem_univ _,hi⟩
        linarith [sum_eq A hA]
      obtain ⟨B,hB,hBi,unchanged⟩ := move A i j c hi hj
      have hs : bad B ⊂ bad A := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro t ht
          have ht' : lev B t ≠ c := (Finset.mem_filter.mp ht).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
          by_cases hti : t = i
          · subst t; exact (ht' hBi).elim
          by_cases htj : t = j
          · subst t; exact hj.ne'
          · rwa [← unchanged t hti htj]
        · intro hh
          have hmem : i ∈ bad A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.ne⟩
          rw [← hh] at hmem; exact (Finset.mem_filter.mp hmem).2 hBi
      have hx := Nat.find_min' ex (show P (bad B).card from ⟨B,hB.trans hA,rfl⟩)
      have hlt := Finset.card_lt_card hs
      omega
    refine ⟨A,hA,le_antisymm ?_ (down A hA)⟩
    apply ciSup_le
    intro i
    have := allEq i
    change ‖A.starProjection (axis i)‖^2 = c at this
    change ‖A.starProjection (axis i)‖ ≤ Real.sqrt c
    rw [← this,Real.sqrt_sq (norm_nonneg _)]
  · intro hk'
    let i : Fin k := ⟨0,by omega⟩
    have hmem : axis (chooseCoord i) ∈ base := Submodule.subset_span ⟨i,rfl⟩
    refine ⟨base,base_rank,le_antisymm (up base) ?_⟩
    have hh := le_ciSup (f := fun j => ‖base.starProjection (axis j)‖) (Finite.bddAbove_range _) (chooseCoord i)
    rw [base.starProjection_eq_self_iff.mpr hmem,axis_norm] at hh
    exact hh
