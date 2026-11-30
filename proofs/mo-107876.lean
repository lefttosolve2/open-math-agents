import OMAStatements.S_mo_107876

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107876.main) := by
  intro h
  let G := ULift.{0} Circle
  let t : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let : MulAction G Circle :=
    { smul := fun g x => g.down * x
      one_smul := fun x => one_mul x
      mul_smul := fun g h x => mul_assoc g.down h.down x }
  have hGroup : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have hAction : ContinuousSMul G Circle := by
    constructor
    have hd : Continuous (fun g : G => g.down) := continuous_of_discreteTopology
    exact (hd.comp continuous_fst).mul continuous_snd
  have hFaithful : FaithfulSMul G Circle := by
    constructor
    intro g k hg
    apply ULift.ext
    have hh := hg 1
    change g.down * 1 = k.down * 1 at hh
    simpa only [mul_one] using hh
  have hDist (x y : Circle) (hxy : x ≠ y) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : G, ε ≤ dist (g • x) (g • y) := by
    refine ⟨dist x y, dist_pos.mpr hxy, fun g => le_of_eq ?_⟩
    change dist (x : ℂ) (y : ℂ) = dist (↑(g.down * x) : ℂ) (↑(g.down * y) : ℂ)
    rw [Circle.coe_mul, Circle.coe_mul, dist_eq_norm, dist_eq_norm, ← mul_sub,
      norm_mul, Circle.norm_coe, one_mul]
  obtain ⟨K, hK, hu⟩ :=
    (h G Circle inferInstance t inferInstance inferInstance hGroup inferInstance
      ⟨1⟩ inferInstance hAction hFaithful hDist).isSigmaCompact_univ
  have hCount : Countable G := by
    rw [← Set.countable_univ_iff, ← hu]
    exact Set.countable_iUnion fun n => (hK n).finite_of_discrete.countable
  let f (x : ℝ) : G := ⟨Circle.exp (Real.arctan x)⟩
  have hArg (x : ℝ) : Complex.arg (Circle.exp (Real.arctan x)) = Real.arctan x :=
    Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_pos])
      (by linarith [Real.arctan_lt_pi_div_two x, Real.pi_pos])
  have hf : Function.Injective f := by
    intro x y hxy
    have he := congrArg (fun g : G => Complex.arg g.down) hxy
    change Complex.arg (Circle.exp (Real.arctan x)) =
      Complex.arg (Circle.exp (Real.arctan y)) at he
    rw [hArg, hArg] at he
    simpa using congrArg Real.tan he
  exact not_countable (hf.countable)
