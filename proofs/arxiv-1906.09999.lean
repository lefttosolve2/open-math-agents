import OMAStatements.S_arxiv_1906_09999

/-!
The interval (0,9) is triangulated at 0, 4, 8 and 9. Uniformly bisecting
each interval at every refinement keeps the ratio of the longest to the
shortest element equal to four, giving a quasi-uniform mesh family.
For nodal values (0,25,22,0) the consistent mass matrix gives
−Δ_h v = (0,−5/8,13,0). The pairing in (44) is negative at ε = 1/100.
-/

open scoped BigOperators RealInnerProductSpace
open Set OMA.S_arxiv_1906_09999

namespace TVFlowCounterexample

private def p : Fin 4 → ℝ := ![0,4,8,9]

private def T : Mesh ℝ 1 4 3 :=
  ⟨p, fun t => ![t.castSucc,t.succ]⟩

private def left (t : Fin 3) : ℝ := p t.castSucc
private def right (t : Fin 3) : ℝ := p t.succ

private theorem left_le_right (t : Fin 3) : left t ≤ right t := by
  fin_cases t
  · change (0 : ℝ) ≤ 4
    norm_num
  · change (4 : ℝ) ≤ 8
    norm_num
  · change (8 : ℝ) ≤ 9
    norm_num

private theorem vertices_eq (t : Fin 3) : T.vertices t = {t.castSucc,t.succ} := by
  fin_cases t <;> decide

private theorem simplex_eq (t : Fin 3) : T.simplex t = Icc (left t) (right t) := by
  rw [Mesh.simplex, vertices_eq]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, image_singleton]
  change convexHull ℝ {left t, right t} = _
  rw [convexHull_pair, segment_eq_Icc (left_le_right t)]

private theorem simplex_zero : T.simplex 0 = Icc (0 : ℝ) 4 := simplex_eq 0
private theorem simplex_one : T.simplex 1 = Icc (4 : ℝ) 8 := simplex_eq 1
private theorem simplex_two : T.simplex 2 = Icc (8 : ℝ) 9 := simplex_eq 2

private theorem region_eq : T.region = Icc (0 : ℝ) 9 := by
  ext x
  simp only [Mesh.region, mem_iUnion, mem_Icc]
  constructor
  · rintro ⟨t, ht⟩
    fin_cases t
    · change x ∈ T.simplex 0 at ht
      rw [simplex_zero, mem_Icc] at ht
      exact ⟨ht.1, by linarith [ht.2]⟩
    · change x ∈ T.simplex 1 at ht
      rw [simplex_one, mem_Icc] at ht
      constructor <;> linarith [ht.1, ht.2]
    · change x ∈ T.simplex 2 at ht
      rw [simplex_two, mem_Icc] at ht
      exact ⟨by linarith [ht.1], ht.2⟩
  · rintro ⟨h0,h9⟩
    by_cases h4 : x ≤ 4
    · exact ⟨0, simplex_zero.symm ▸ ⟨h0, h4⟩⟩
    by_cases h8 : x ≤ 8
    · exact ⟨1, simplex_one.symm ▸ ⟨by linarith, h8⟩⟩
    · exact ⟨2, simplex_two.symm ▸ ⟨by linarith, h9⟩⟩

private theorem point_injective : Function.Injective T.point := by
  intro a b h
  change p a = p b at h
  fin_cases a <;> fin_cases b <;> first | rfl | exfalso; norm_num [p] at h

private theorem gram_eq (t : Fin 3) : (T.gram t).det = (right t - left t)^2 := by
  rw [Matrix.det_fin_one]
  change ⟪right t - left t, right t - left t⟫ = _
  rw [real_inner_comm, RCLike.inner_apply]
  change (right t - left t) * (right t - left t) = _
  ring

private theorem face_to_face (s t : Fin 3) : T.simplex s ∩ T.simplex t =
    convexHull ℝ (T.point '' ((T.vertices s ∩ T.vertices t : Finset (Fin 4)) : Set (Fin 4))) := by
  have h01 : T.simplex 0 ∩ T.simplex 1 =
      convexHull ℝ (T.point '' ((T.vertices 0 ∩ T.vertices 1 : Finset (Fin 4)) : Set (Fin 4))) := by
    have hv : T.vertices 0 ∩ T.vertices 1 = {1} := by decide
    rw [simplex_zero, simplex_one, hv]
    simp only [Finset.coe_singleton, image_singleton, convexHull_singleton]
    change Icc (0 : ℝ) 4 ∩ Icc 4 8 = {4}
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, h₁⟩, ⟨h₂, _⟩⟩
      exact le_antisymm h₁ h₂
    · rintro rfl
      norm_num
  have h02 : T.simplex 0 ∩ T.simplex 2 =
      convexHull ℝ (T.point '' ((T.vertices 0 ∩ T.vertices 2 : Finset (Fin 4)) : Set (Fin 4))) := by
    have hv : T.vertices 0 ∩ T.vertices 2 = ∅ := by decide
    rw [simplex_zero, simplex_two, hv, Finset.coe_empty, image_empty, convexHull_empty]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [mem_inter_iff, mem_Icc] at hx
    linarith [hx.1.2, hx.2.1]
  have h12 : T.simplex 1 ∩ T.simplex 2 =
      convexHull ℝ (T.point '' ((T.vertices 1 ∩ T.vertices 2 : Finset (Fin 4)) : Set (Fin 4))) := by
    have hv : T.vertices 1 ∩ T.vertices 2 = {2} := by decide
    rw [simplex_one, simplex_two, hv]
    simp only [Finset.coe_singleton, image_singleton, convexHull_singleton]
    change Icc (4 : ℝ) 8 ∩ Icc 8 9 = {8}
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, h₁⟩, ⟨h₂, _⟩⟩
      exact le_antisymm h₁ h₂
    · rintro rfl
      norm_num
  fin_cases s <;> fin_cases t
  · simp [Mesh.simplex]
  · exact h01
  · exact h02
  · rw [Set.inter_comm, Finset.inter_comm]
    exact h01
  · simp [Mesh.simplex]
  · exact h12
  · rw [Set.inter_comm, Finset.inter_comm]
    exact h02
  · rw [Set.inter_comm, Finset.inter_comm]
    exact h12
  · simp [Mesh.simplex]

private theorem conforming : T.Conforming := by
  refine ⟨point_injective, by decide, ?_, by decide, face_to_face, ?_, ?_⟩
  · intro t
    rw [gram_eq]
    fin_cases t
    · change 0 < ((4 : ℝ) - 0)^2
      norm_num
    · change 0 < ((8 : ℝ) - 4)^2
      norm_num
    · change 0 < ((9 : ℝ) - 8)^2
      norm_num
  · rw [region_eq]
    exact convex_Icc _ _
  · rw [region_eq, interior_Icc]
    exact ⟨1, by norm_num⟩

private theorem interior_eq : interior T.region = Ioo (0 : ℝ) 9 := by
  rw [region_eq, interior_Icc]

private def v : Fin 4 → ℝ := ![0,25,22,0]
private noncomputable def z : Fin 4 → ℝ := ![0,-5/8,13,0]
private noncomputable def g : Fin 3 → ℝ := ![25/4,-3/4,-22]
private noncomputable def h : Fin 3 → ℝ := ![-5/32,109/32,-13]

private theorem zeroBoundary_iff (w : Fin 4 → ℝ) :
    T.ZeroBoundary w ↔ w 0 = 0 ∧ w 3 = 0 := by
  constructor
  · intro hw
    refine ⟨hw 0 ?_, hw 3 ?_⟩ <;> rw [interior_eq]
    · change (0 : ℝ) ∉ Ioo 0 9
      norm_num
    · change (9 : ℝ) ∉ Ioo 0 9
      norm_num
  · rintro ⟨h0,h3⟩ i hi
    rw [interior_eq] at hi
    fin_cases i
    · exact h0
    · exact False.elim (hi (by change (4 : ℝ) ∈ Ioo 0 9; norm_num))
    · exact False.elim (hi (by change (8 : ℝ) ∈ Ioo 0 9; norm_num))
    · exact h3

private theorem gradients_iff (w : Fin 4 → ℝ) (k : Fin 3 → ℝ) :
    T.HasGradients w k ↔
      k 0 * 4 = w 1 - w 0 ∧ k 1 * 4 = w 2 - w 1 ∧ k 2 = w 3 - w 2 := by
  have hreal (a b : ℝ) : ⟪a,b⟫ = a*b := by
    rw [RCLike.inner_apply, mul_comm]
    rfl
  unfold Mesh.HasGradients
  constructor
  · intro hg
    have h0 := hg 0 0
    have h1 := hg 1 0
    have h2 := hg 2 0
    simp only [hreal] at h0 h1 h2
    change k 0 * (4 - 0) = w 1 - w 0 at h0
    change k 1 * (8 - 4) = w 2 - w 1 at h1
    change k 2 * (9 - 8) = w 3 - w 2 at h2
    norm_num at h0 h1 h2
    exact ⟨h0,h1,h2⟩
  · rintro ⟨ha,hb,hc⟩ t j
    rw [hreal]
    fin_cases t <;> fin_cases j
    · change k 0 * (4 - 0) = w 1 - w 0
      norm_num
      exact ha
    · change k 1 * (8 - 4) = w 2 - w 1
      norm_num
      exact hb
    · change k 2 * (9 - 8) = w 3 - w 2
      norm_num
      exact hc

private theorem volumes (t : Fin 3) : T.cellVolume t = right t - left t := by
  rw [Mesh.cellVolume, gram_eq, Real.sqrt_sq (sub_nonneg.mpr (left_le_right t))]
  norm_num

private theorem negLaplacian (w : Fin 4 → ℝ) (k : Fin 3 → ℝ)
    (hw : T.ZeroBoundary w) (hk : T.HasGradients w k) :
    T.mass z w = T.stiffness g k := by
  obtain ⟨h0,h3⟩ := (zeroBoundary_iff w).mp hw
  obtain ⟨ha,hb,hc⟩ := (gradients_iff w k).mp hk
  simp only [Mesh.mass, Mesh.stiffness, Fin.sum_univ_three, Nat.reduceAdd, Fin.sum_univ_two, volumes,
    RCLike.inner_apply]
  rw [show ((↑(1 : ℕ) : ℝ) + 1) * (↑(1 : ℕ) + 2) = 6 by norm_num]
  change (4-0)/6*((0 + -5/8)*(w 0 + w 1) + (0*w 0 + -5/8*w 1)) +
    (8-4)/6*((-5/8 + 13)*(w 1 + w 2) + (-5/8*w 1 + 13*w 2)) +
    (9-8)/6*((13 + 0)*(w 2 + w 3) + (13*w 2 + 0*w 3)) =
      (4-0)*(k 0*(25/4)) + (8-4)*(k 1*(-3/4)) + (9-8)*(k 2*(-22))
  rw [h0, h3] at *
  linarith

private theorem energy_negative : T.pairing (1/100) g h < 0 := by
  simp only [Mesh.pairing, Fin.sum_univ_three, volumes, RCLike.inner_apply]
  change (4-0)*((-5/32)*(25/4))/Real.sqrt ((25/4)*(25/4)+(1/100)^2) +
      (8-4)*((109/32)*(-3/4))/Real.sqrt ((-3/4)*(-3/4)+(1/100)^2) +
      (9-8)*((-13)*(-22))/Real.sqrt ((-22)*(-22)+(1/100)^2) < 0
  have hA : 4*((-5/32)*(25/4))/Real.sqrt ((25/4)*(25/4)+(1/100)^2) ≤ (0 : ℝ) :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hB : 4*((109/32)*(-3/4))/Real.sqrt ((-3/4)*(-3/4)+(1/100)^2) < (-13 : ℝ) := by
    have hpos : 0 < Real.sqrt ((-3/4)*(-3/4)+(1/100 : ℝ)^2) := Real.sqrt_pos.2 (by norm_num)
    have hub : Real.sqrt ((-3/4)*(-3/4)+(1/100 : ℝ)^2) < 25/32 :=
      (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    apply (div_lt_iff₀ hpos).2
    linarith
  have hC : ((-13)*(-22))/Real.sqrt ((-22)*(-22)+(1/100)^2) ≤ (13 : ℝ) := by
    have hlow : 22 ≤ Real.sqrt ((-22)*(-22)+(1/100 : ℝ)^2) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have hpos : 0 < Real.sqrt ((-22)*(-22)+(1/100 : ℝ)^2) := by linarith
    apply (div_le_iff₀ hpos).2
    linarith
  norm_num only [sub_zero, show (8 : ℝ) - 4 = 4 by norm_num,
    show (9 : ℝ) - 8 = 1 by norm_num, one_mul]
  linarith

theorem refute : ¬ (type_of% @OMA.S_arxiv_1906_09999.main) := by
  intro hc
  exact (not_le_of_gt energy_negative) (hc ℝ 1 4 3 (by decide) (by simp) T conforming
    v z g h (1/100) (by norm_num)
    ((zeroBoundary_iff _).mpr ⟨rfl, rfl⟩)
    ((zeroBoundary_iff _).mpr ⟨rfl, rfl⟩)
    ((gradients_iff _ _).mpr (by
      change 25/4*4 = (25:ℝ)-0 ∧ -3/4*4 = (22:ℝ)-25 ∧ (-22:ℝ) = 0-22
      norm_num))
    ((gradients_iff _ _).mpr (by
      change -5/32*4 = (-5/8:ℝ)-0 ∧ 109/32*4 = (13:ℝ)-(-5/8) ∧ (-13:ℝ) = 0-13
      norm_num)) negLaplacian)

end TVFlowCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09999.main) :=
  TVFlowCounterexample.refute
