import OMAStatements.S_mo_417762
import Mathlib

-- Problem: mo-417762
-- Upstream: https://mathoverflow.net/questions/417762
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_417762

open scoped Manifold ContDiff
open Function Set
open OMA.S_mo_417762

private theorem kernel_uncountable (f : ℝ →ₗ[ℚ] ℚ) (hf : f Real.pi = 1) :
    Uncountable (LinearMap.ker f) := by
  classical
  by_contra! h
  let : Countable (LinearMap.ker f) := h
  let e : ℝ → ℚ × LinearMap.ker f := fun x =>
    (f x, ⟨x - f x • Real.pi, by simp [hf]⟩)
  have he : Injective e := by
    intro x y hxy
    have h₁ : f x = f y := congrArg Prod.fst hxy
    have h₂ : x - f x • Real.pi = y - f y • Real.pi :=
      congrArg (fun z : ℚ × LinearMap.ker f => (z.2 : ℝ)) hxy
    rw [h₁] at h₂
    exact sub_left_injective h₂
  have hc : Countable ℝ := he.countable
  exact not_countable hc

private noncomputable def rotations (f : ℝ →ₗ[ℚ] ℚ) : Multiplicative (LinearMap.ker f) →* Equiv.Perm Circle where
  toFun a := Equiv.mulLeft (Circle.exp ((Multiplicative.toAdd a : LinearMap.ker f) : ℝ))
  map_one' := by
    apply Equiv.ext
    intro x
    change Circle.exp 0 * x = x
    simp
  map_mul' a b := by
    apply Equiv.ext
    intro x
    change Circle.exp ((Multiplicative.toAdd a : LinearMap.ker f) + Multiplicative.toAdd b : ℝ) * x =
      Circle.exp ((Multiplicative.toAdd a : LinearMap.ker f) : ℝ) *
        (Circle.exp ((Multiplicative.toAdd b : LinearMap.ker f) : ℝ) * x)
    rw [Circle.exp_add, mul_assoc]

private theorem rotations_apply (f : ℝ →ₗ[ℚ] ℚ) (a : Multiplicative (LinearMap.ker f))
    (x : Circle) :
    rotations f a x = Circle.exp ((Multiplicative.toAdd a : LinearMap.ker f) : ℝ) * x := rfl

private theorem rotations_injective (f : ℝ →ₗ[ℚ] ℚ) (hf : f Real.pi = 1) :
    Injective (rotations f) := by
  intro a b hab
  let x : LinearMap.ker f := Multiplicative.toAdd a
  let y : LinearMap.ker f := Multiplicative.toAdd b
  have hx : f (x : ℝ) = 0 := x.property
  have hy : f (y : ℝ) = 0 := y.property
  have h : Circle.exp (x : ℝ) = Circle.exp (y : ℝ) := by
    have h' := congrArg (fun p : Equiv.Perm Circle => p 1) hab
    simpa only [rotations_apply, mul_one] using! h'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hm' : (x : ℝ) = y + ((2 * (m : ℤ) : ℤ) : ℚ) • Real.pi := by
    rw [hm, Rat.smul_def]
    push_cast
    ring
  have hm0 := congrArg f hm'
  simp [hx, hy, hf] at hm0
  have hmz : m = 0 := by exact_mod_cast hm0
  have hxy : (x : ℝ) = y := by simpa [hmz] using hm
  exact congrArg Multiplicative.ofAdd (Subtype.ext hxy)

private theorem arg_integer (f : ℝ →ₗ[ℚ] ℚ) (hf : f Real.pi = 1)
    (z : Circle) (hz : ∃ x : LinearMap.ker f, Circle.exp (x : ℝ) = z) :
    ∃ m : ℤ, f (Complex.arg (z : ℂ)) = (2 : ℚ) * m := by
  obtain ⟨x, hx⟩ := hz
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp ((Circle.exp_arg z).trans hx.symm)
  have hm' : Complex.arg (z : ℂ) =
      (x : ℝ) + ((2 * (m : ℤ) : ℤ) : ℚ) • Real.pi := by
    rw [hm, Rat.smul_def]
    push_cast
    ring
  refine ⟨m, ?_⟩
  have hx0 : f (x : ℝ) = 0 := x.property
  rw [hm', map_add, map_smul, hx0, hf]
  simp

private theorem even_int_not_small (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (m : ℤ) :
    |(2 : ℚ) * m| ≠ q := by
  intro h
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2), ← Int.cast_abs] at h
  have h₁ : (0 : ℚ) < (|m| : ℤ) := by linarith
  have h₂ : ((|m| : ℤ) : ℚ) < 1 := by linarith
  have h₃ : (0 : ℤ) < |m| := by exact_mod_cast h₁
  exact (by exact_mod_cast h₂ : |m| < (1 : ℤ)).not_ge (by omega)

private theorem path_constant (f : ℝ →ₗ[ℚ] ℚ) (hf : f Real.pi = 1)
    (γ : ℝ → Circle) (hc : Continuous γ) (h0 : γ 0 = 1)
    (hr : ∀ t, ∃ x : LinearMap.ker f, Circle.exp (x : ℝ) = γ t) :
    ∀ t, γ t = 1 := by
  have hval : ∀ t, ∃ m : ℤ, f (Complex.arg (γ t : ℂ)) = (2 : ℚ) * m :=
    fun t => arg_integer f hf _ (hr t)
  have harg : Continuous (fun t => Complex.arg (γ t : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hslit : (γ t : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, Circle.coe_ne_zero _⟩
      intro he
      obtain ⟨m, hm⟩ := hval t
      rw [he, hf] at hm
      apply even_int_not_small 1 (by norm_num) le_rfl m
      rw [← hm]
      norm_num
    exact (Complex.continuousAt_arg hslit).comp (f := fun s => (γ s : ℂ)) (continuous_subtype_val.comp hc).continuousAt
  let a : ℝ → ℝ := fun t => |Complex.arg (γ t : ℂ)|
  have ha : Continuous a := harg.abs
  have ha0 : a 0 = 0 := by simp [a, h0]
  intro t
  by_contra h
  have ht : 0 < a t := abs_pos.mpr (fun h' => h (Circle.arg_eq_zero.mp h'))
  have ht' : a t ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (div_pos ht Real.pi_pos)
  have hq0 : 0 < q := by exact_mod_cast hq
  have hq1 : q ≤ 1 := by
    have : (q : ℝ) < 1 := hq'.trans_le ((div_le_iff₀ Real.pi_pos).mpr (by simpa using ht'))
    exact_mod_cast this.le
  have hqp : 0 ≤ (q : ℝ) * Real.pi := mul_nonneg hq.le Real.pi_pos.le
  have hqa : (q : ℝ) * Real.pi ≤ a t := (lt_div_iff₀ Real.pi_pos).mp hq' |>.le
  have hmem : (q : ℝ) * Real.pi ∈ range a := by
    apply (isPreconnected_range ha).ordConnected.out (x := 0) (y := a t)
    · exact ⟨0, ha0⟩
    · exact ⟨t, rfl⟩
    · exact ⟨hqp, hqa⟩
  obtain ⟨s, hs⟩ := hmem
  have hqs : |Complex.arg (γ s : ℂ)| = (q : ℝ) * Real.pi := hs
  obtain ⟨m, hm⟩ := hval s
  have hqeq : Complex.arg (γ s : ℂ) = q • Real.pi ∨
      Complex.arg (γ s : ℂ) = -q • Real.pi := by
    rw [Rat.smul_def, Rat.smul_def, Rat.cast_neg, neg_mul]
    rcases le_or_gt 0 (Complex.arg (γ s : ℂ)) with hpos | hneg
    · left
      rwa [abs_of_nonneg hpos] at hqs
    · right
      rw [abs_of_neg hneg] at hqs
      linarith
  apply even_int_not_small q hq0 hq1 m
  rcases hqeq with he | he
  · rw [he, map_smul, hf, smul_eq_mul, mul_one] at hm
    rw [← hm, abs_of_pos hq0]
  · rw [he, map_smul, hf, smul_eq_mul, mul_one] at hm
    rw [← hm, abs_neg, abs_of_pos hq0]

private theorem flow_constant (f : ℝ →ₗ[ℚ] ℚ) (hf : f Real.pi = 1)
    (X : Field 1 Circle) (φ : FlowIn (rotations f).range X) :
    ∀ t, φ.timeMap t = 1 := by
  let γ : ℝ → Circle := fun t => (φ.timeMap t).val 1
  have hc : Continuous γ := (φ.integral_curve 1).continuous
  have h0 : γ 0 = 1 := by simp [γ, φ.time_zero]
  have hr : ∀ t, ∃ x : LinearMap.ker f, Circle.exp (x : ℝ) = γ t := by
    intro t
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (φ.timeMap t).property
    refine ⟨Multiplicative.toAdd a, ?_⟩
    dsimp [γ]
    rw [← ha, rotations_apply, mul_one]
  have he := path_constant f hf γ hc h0 hr
  intro t
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (φ.timeMap t).property
  have ha1 : Circle.exp ((Multiplicative.toAdd a : LinearMap.ker f) : ℝ) = 1 := by
    simpa only [γ, ← ha, rotations_apply, mul_one] using he t
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change (φ.timeMap t).val x = x
  rw [← ha, rotations_apply, ha1, one_mul]

private theorem field_zero (f : ℝ →ₗ[ℚ] ℚ) (hf : f Real.pi = 1)
    (X : Field 1 Circle) (φ : FlowIn (rotations f).range X) :
    X = 0 := by
  funext x
  have hfun : (fun t => (φ.timeMap t).val x) = fun _ => x := by
    funext t
    rw [flow_constant f hf X φ t]
    rfl
  have hi : IsMIntegralCurve (I := 𝓡 1) (fun _ => x) X :=
    hfun ▸ φ.integral_curve x
  have hd := (hi 0).mfderiv
  have hz := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) x (0 : ℝ)).mfderiv
  have he := hd.symm.trans hz
  have h := congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 1) x => L 1) he
  change (1 : ℝ) • X x = 0 at h
  simpa only [one_smul, Pi.zero_apply] using h

private theorem lie_bot (f : ℝ →ₗ[ℚ] ℚ) (hf : f Real.pi = 1) :
    generatedLieAlgebra (n := 1) (rotations f).range = ⊥ := by
  apply le_antisymm _ bot_le
  apply sInf_le
  constructor
  · intro X hX
    obtain ⟨φ⟩ := hX
    exact (Submodule.mem_bot ℝ).mpr (field_zero f hf X φ)
  · intro X hX Y hY
    rw [(Submodule.mem_bot ℝ).mp hX, (Submodule.mem_bot ℝ).mp hY, VectorField.mlieBracket_zero_left]
    exact Submodule.zero_mem _

private theorem flow_bot (f : ℝ →ₗ[ℚ] ℚ) (hf : f Real.pi = 1) :
    flowSubgroup (n := 1) (rotations f).range = ⊥ := by
  apply le_antisymm _ bot_le
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨X, φ, t, rfl⟩
  exact Subgroup.mem_bot.mpr (flow_constant f hf X φ t)

end OMA.Aux_mo_417762

open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_417762.main := by
  classical
  open OMA.S_mo_417762 OMA.Aux_mo_417762 in
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ Real.pi_ne_zero
  let G := (rotations f).range
  refine ⟨1, Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, G, ?_, ?_, ?_⟩
  · intro g
    change ContMDiff (𝓡 1) (𝓡 1) ∞ (g.val : Circle → Circle)
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp g.property
    rw [← ha]
    exact contMDiff_mul_left
  · change FiniteDimensional ℝ (generatedLieAlgebra (n := 1) G)
    rw [lie_bot f hf]
    infer_instance
  · change Uncountable (G ⧸ flowSubgroup (n := 1) G)
    rw [flow_bot f hf]
    have : Uncountable (LinearMap.ker f) := kernel_uncountable f hf
    have : Uncountable (Multiplicative (LinearMap.ker f)) := this
    have hg : Uncountable G := by
      apply Function.Injective.uncountable (f := (rotations f).rangeRestrict)
      intro a b hab
      apply rotations_injective f hf
      exact congrArg Subtype.val hab
    exact QuotientGroup.quotientBot.symm.injective.uncountable
