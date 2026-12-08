import OMAStatements.S_mo_368608

open OMA.S_mo_368608

theorem OMA.solution : type_of% @OMA.S_mo_368608.main := by
  classical
  intro X _ _ _ _ _ T hT hDense μ hμ hTμ hUnique
  let dist0 : X → X → ℝ := fun x y => if x = y then 0 else 1
  have hself : ∀ x : X, dist0 x x = 0 := by
    intro x
    simp [dist0]
  have heq : ∀ {x y : X}, dist0 x y = 0 → x = y := by
    intro x y hxy
    by_contra hne
    have hone : dist0 x y = 1 := by
      simp only [dist0, if_neg hne]
    rw [hone] at hxy
    norm_num at hxy
  have hcomm : ∀ x y : X, dist0 x y = dist0 y x := by
    intro x y
    by_cases hxy : x = y
    · subst y
      rfl
    · change (if x = y then (0 : ℝ) else 1) = if y = x then 0 else 1
      rw [if_neg hxy, if_neg (Ne.symm hxy)]
  have hnonneg : ∀ x y : X, 0 ≤ dist0 x y := by
    intro x y
    by_cases hxy : x = y
    · subst y
      simp [dist0]
    · simp [dist0, hxy]
  have htri : ∀ x y z : X, dist0 x z ≤ dist0 x y + dist0 y z := by
    intro x y z
    by_cases hxy : x = y
    · subst y
      rw [hself x, zero_add]
    by_cases hyz : y = z
    · subst z
      rw [hself y, add_zero]
    by_cases hxz : x = z
    · subst z
      rw [hself x]
      exact add_nonneg (hnonneg x y) (hnonneg y x)
    · have hxz1 : dist0 x z = 1 := by
        simp [dist0, hxz]
      have hxy1 : dist0 x y = 1 := by
        simp [dist0, hxy]
      have hyz1 : dist0 y z = 1 := by
        simp [dist0, hyz]
      rw [hxz1, hxy1, hyz1]
      norm_num
  let d : MetricSpace X :=
    { dist := dist0
      dist_self := hself
      eq_of_dist_eq_zero := heq
      dist_comm := hcomm
      dist_triangle := htri }
  let p : X := Classical.choice (inferInstance : Nonempty X)
  refine ⟨p, d, rfl, ?_⟩
  intro r hr
  have hAllOpen : ∀ s : Set X,
      @IsOpen X d.toUniformSpace.toTopologicalSpace s := by
    intro s
    refine (@Metric.isOpen_iff X d.toPseudoMetricSpace s).2 ?_
    intro x hx
    refine ⟨1, zero_lt_one, ?_⟩
    intro y hy
    have hyx : y = x := by
      by_contra hxy
      have hyd : dist0 y x < 1 := hy
      have hone : dist0 y x = 1 := by
        simp only [dist0, if_neg hxy]
      rw [hone] at hyd
      exact lt_irrefl 1 hyd
    subst y
    exact hx
  have hopen :
      @IsOpen X d.toUniformSpace.toTopologicalSpace
        (@Metric.ball X d.toPseudoMetricSpace p r) :=
    hAllOpen _
  have hclosed :
      @IsClosed X d.toUniformSpace.toTopologicalSpace
        (@Metric.ball X d.toPseudoMetricSpace p r) :=
    (@isOpen_compl_iff X
      (@Metric.ball X d.toPseudoMetricSpace p r)).mp (hAllOpen _)
  rw [frontier, hclosed.closure_eq, hopen.interior_eq]
  simp
