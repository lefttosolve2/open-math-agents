import OMAStatements.S_arxiv_1912_06327

open Set OMA.S_arxiv_1912_06327

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06327.main := by
  intro n E f _ _ x _
  constructor
  · intro hpos
    apply subset_antisymm (fun P hP => hP.1)
    intro P hP
    obtain ⟨⟨a,L,hL⟩,hP⟩ := hP
    let A := f x
    let u := A⁻¹ • L
    have hA : 0 < A := hpos
    let F (y : EuclideanSpace ℝ (Fin n)) := A * (1 + Real.sin (u (y-x)))
    have hd (y : EuclideanSpace ℝ (Fin n)) :
        HasFDerivAt F (Real.cos (u (y-x)) • L) y := by
      have hu : HasFDerivAt (fun z => u (z-x)) u y := by
        have hu := (u.hasFDerivAt (x := y-x)).comp y ((hasFDerivAt_id y).sub_const x)
        rw [ContinuousLinearMap.comp_id] at hu
        exact hu
      have hs := (Real.hasDerivAt_sin _).comp_hasFDerivAt y hu
      have hF := (hs.const_add 1).const_mul A
      have hscalar : A • (Real.cos (u (y-x)) • u) = Real.cos (u (y-x)) • L := by
        dsimp only [u]
        simp only [smul_smul]
        congr 1
        field_simp [hA.ne']
      exact hscalar ▸ hF
    have hFx : F x = A := by simp [F]
    have hD : fderiv ℝ F x = L := by rw [(hd x).fderiv]; simp
    have hF1 : F ∈ C1plus n := by
      refine ⟨?_, ⟨2*A,?_⟩, ⟨‖L‖,?_⟩, ?_⟩
      · unfold F
        fun_prop
      · intro y
        have hl : 0 ≤ F y := mul_nonneg hA.le (by linarith [Real.neg_one_le_sin (u (y-x))])
        rw [abs_of_nonneg hl]
        have hle := mul_le_mul_of_nonneg_left (Real.sin_le_one (u (y-x))) hA.le
        dsimp [F]
        linarith
      · intro y
        rw [(hd y).fderiv, norm_smul, Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (u (y-x))) (norm_nonneg L)
      · intro y
        exact mul_nonneg hA.le (by linarith [Real.neg_one_le_sin (u (y-x))])
    refine ⟨⟨⟨a,L,hL⟩,hP⟩, F,hF1,?_⟩
    funext y
    unfold jet1
    rw [hFx, hD, map_sub, hL y]
    have hxP : a + L x = A := (hL x).symm.trans hP
    linarith
  · intro hzero
    ext P
    constructor
    · rintro ⟨hP,F,hF,hJ⟩
      rw [mem_singleton_iff]
      have hFx : F x = 0 := by
        have he := congrFun hJ x
        simpa [jet1, hP.2, hzero] using he
      have hmin : IsLocalMin F x := Filter.Eventually.of_forall fun y => by
        rw [hFx]
        exact hF.2.2.2 y
      rw [← hJ]
      funext y
      simp [jet1,hFx,hmin.fderiv_eq_zero]
    · rintro rfl
      refine ⟨⟨⟨0,0,by simp⟩,hzero.symm⟩, 0, ?_, ?_⟩
      · refine ⟨?_, ⟨0,?_⟩, ⟨0,?_⟩, ?_⟩
        · exact contDiff_const
        · intro y; simp
        · intro y; simp
        · intro y; simp
      · funext y
        simp [jet1]
