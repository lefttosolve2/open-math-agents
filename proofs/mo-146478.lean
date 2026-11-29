import OMAStatements.S_mo_146478

noncomputable def bb : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 1/10, 1/10], !₂[1/10, 1, 1/10], !₂[1/10, 1/10, 1]]

noncomputable def ss : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![0, bb 0, bb 1, bb 2]

noncomputable def cc : EuclideanSpace ℝ (Fin 3) := !₂[17/40, 17/40, 17/40]

lemma bb_li : LinearIndependent ℝ bb := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) hg) 0
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) hg) 1
  have h2 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) hg) 2
  simp [bb, Fin.sum_univ_three] at h0 h1 h2
  intro i
  fin_cases i <;> simp <;> linarith

lemma ss_ai : AffineIndependent ℝ ss := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
  have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) hv) 0
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) hv) 1
  have h2 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) hv) 2
  simp [ss, bb, Fin.sum_univ_four] at h0 h1 h2 hw
  intro i
  fin_cases i <;> simp <;> linarith

lemma ss_mem : ∀ i, ss i ∈ Submodule.span ℤ (Set.range bb) := by
  intro i
  fin_cases i
  · simp [ss]
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩

lemma ss_dist : ∀ i, dist (ss i) cc = dist (0 : EuclideanSpace ℝ (Fin 3)) cc := by
  intro i
  fin_cases i <;>
  · simp [ss, bb, cc, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs] <;> norm_num

lemma ss_empty : ∀ x ∈ Submodule.span ℤ (Set.range bb),
    dist (0 : EuclideanSpace ℝ (Fin 3)) cc ≤ dist x cc := by
  intro x hx
  obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  by_contra hlt
  rw [not_le] at hlt
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq] at hlt
  have hlt2 := (Real.sqrt_lt_sqrt_iff (by positivity)).mp hlt
  simp [bb, cc, Fin.sum_univ_three, Real.dist_eq, sq_abs] at hlt2
  have hm : ∀ z : ℤ, (z : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro z
    have : z ≤ z ^ 2 := by nlinarith [sq_nonneg (z - 1), sq_nonneg z, sq_nonneg (z + 1)]
    exact_mod_cast this
  have hk : ((m 0 + m 1 + m 2 : ℤ) : ℝ) ≤ 0 ∨ (1 : ℝ) ≤ ((m 0 + m 1 + m 2 : ℤ) : ℝ) := by
    rcases le_or_gt (m 0 + m 1 + m 2) 0 with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  push_cast at hk
  have h0 := hm (m 0)
  have h1 := hm (m 1)
  have h2 := hm (m 2)
  generalize (m 0 : ℝ) = u at *
  generalize (m 1 : ℝ) = v at *
  generalize (m 2 : ℝ) = w at *
  rcases hk with hk | hk
  · nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w, sq_nonneg (u + v + w)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hk) (by linarith : (0:ℝ) ≤ u + v + w)]

lemma cc_not_mem : cc ∉ convexHull ℝ (Set.range ss) := by
  intro h
  let ψ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun v => (v 0 + v 1 + v 2) / (6/5)
      map_add' := by intro u v; simp; ring
      map_smul' := by intro a v; simp; ring }
  have hsub : convexHull ℝ (Set.range ss) ⊆ {x | ψ x ≤ 1} := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [ψ, ss, bb] <;> norm_num
    · exact convex_halfSpace_le ψ.isLinear 1
  have := hsub h
  simp [ψ, cc] at this
  norm_num at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146478.main) := by
  intro h
  exact cc_not_mem (h 3 bb bb_li ss cc _ ss_ai ss_mem ss_dist ss_empty)
