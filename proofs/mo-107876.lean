import OMAStatements.S_mo_107876

namespace OMA.X_mo_107876

/-- The circle group, given the discrete topology. -/
def Gd : Type := Circle

noncomputable instance : Group Gd := inferInstanceAs (Group Circle)
instance : TopologicalSpace Gd := ⊥
instance : DiscreteTopology Gd := ⟨rfl⟩
noncomputable instance : MulAction Gd Circle := inferInstanceAs (MulAction Circle Circle)

theorem smul_def (g : Gd) (x : Circle) : g • x = (show Circle from g) * x := rfl

theorem re_surj (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ z : Circle, ((z : ℂ)).re = t := by
  obtain ⟨h1, h2⟩ := ht
  have hs : 0 ≤ 1 - t ^ 2 := by nlinarith
  refine ⟨⟨⟨t, Real.sqrt (1 - t ^ 2)⟩, ?_⟩, rfl⟩
  show _ ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
  simp only
  rw [Real.sq_sqrt hs]
  simp

theorem dist_cmul (c x y : Circle) : dist (c * x) (c * y) = dist x y := by
  change dist (((c * x : Circle)) : ℂ) ((c * y : Circle) : ℂ) = dist (x : ℂ) (y : ℂ)
  rw [dist_eq_norm, dist_eq_norm,
    Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

theorem not_sigma : ¬ SigmaCompactSpace Gd := by
  intro hS
  have hc : (Set.univ : Set Gd).Countable := by
    rw [← iUnion_compactCovering Gd]
    exact Set.countable_iUnion fun n =>
      (isCompact_compactCovering Gd n).finite_of_discrete.countable
  have h2 : (Set.Icc (-1 : ℝ) 1).Countable := by
    refine (hc.image (fun g : Gd => (((show Circle from g) : ℂ)).re)).mono ?_
    intro t ht
    obtain ⟨z, hz⟩ := re_surj t ht
    exact ⟨z, Set.mem_univ _, hz⟩
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real (by norm_num)] at h2
  exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)

theorem X_main : ¬ (∀ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : MetricSpace X)
      (_ : MulAction G X), IsTopologicalGroup G → LocallyCompactSpace G →
      Nonempty X → CompactSpace X → ContinuousSMul G X → FaithfulSMul G X →
      (∀ x y : X, x ≠ y → ∃ ε : ℝ, 0 < ε ∧ ∀ g : G, ε ≤ dist (g • x) (g • y)) →
      SigmaCompactSpace G) := by
  intro h
  refine not_sigma (h Gd Circle inferInstance inferInstance inferInstance inferInstance
    (inferInstance : IsTopologicalGroup Gd) (inferInstance : LocallyCompactSpace Gd) ⟨1⟩
    (inferInstance : CompactSpace Circle) ?_ ?_ ?_)
  · refine ⟨?_⟩
    have hc : Continuous (fun p : Gd × Circle => (show Circle from p.1) * p.2) :=
      (continuous_of_discreteTopology (f := fun g : Gd => (show Circle from g)) |>.comp
        continuous_fst).mul continuous_snd
    exact hc
  · refine ⟨fun {g₁ g₂} hg => ?_⟩
    have := hg 1
    rw [smul_def, smul_def, mul_one, mul_one] at this
    exact this
  · intro x y hxy
    refine ⟨dist x y, dist_pos.2 hxy, fun g => le_of_eq ?_⟩
    rw [smul_def, smul_def]
    exact (dist_cmul _ x y).symm

end OMA.X_mo_107876

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107876.main) := OMA.X_mo_107876.X_main
