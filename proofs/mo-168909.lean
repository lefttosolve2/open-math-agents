import OMAStatements.S_mo_168909

open scoped Manifold ContDiff TensorProduct
open OMA.S_mo_168909

namespace OMA.X_mo_168909

abbrev A := BoundedContinuousFunction ℕ ℂ

noncomputable def xs (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem xs_bound (n : ℕ) : ‖((xs n : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, xs, abs_of_pos (by positivity)]
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

noncomputable def a : A :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => ((xs n : ℝ) : ℂ)) 1 xs_bound

theorem range_fin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (z : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ ⊗[ℝ] B) :
    ∃ V : Submodule ℝ B, FiniteDimensional ℝ V ∧ ∀ x, canonical I M B z x ∈ V := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, fun x => by simp⟩
  | tmul f b =>
    refine ⟨Submodule.span ℝ {b}, inferInstance, fun x => ?_⟩
    have : canonical I M B (f ⊗ₜ b) x = f x • b := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
  | add z1 z2 h1 h2 =>
    obtain ⟨V1, hV1, h1⟩ := h1
    obtain ⟨V2, hV2, h2⟩ := h2
    refine ⟨V1 ⊔ V2, inferInstance, fun x => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (h1 x)) (Submodule.mem_sup_right (h2 x))

theorem deriv_mem {V : Submodule ℝ A} (hV : IsClosed (V : Set A)) {h : ℝ → A} {h' : A} {t : ℝ}
    (hd : HasDerivAt h h' t) (hmem : ∀ s, h s ∈ V) : h' ∈ V := by
  have := hasDerivAt_iff_tendsto_slope.mp hd
  refine hV.mem_of_tendsto this (Filter.Eventually.of_forall fun s => ?_)
  rw [slope_def_module]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem s) (hmem t))

theorem contDiff_g : ContDiff ℝ ∞ (fun t : ℝ => NormedSpace.exp (t • a)) := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr (differentiable_exp_smul_const ℝ a).continuous
  | succ n ih =>
    have hderiv : deriv (fun t : ℝ => NormedSpace.exp (t • a)) =
        fun t => NormedSpace.exp (t • a) * a :=
      funext fun t => (hasDerivAt_exp_smul_const a t).deriv
    have : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    rw [this, contDiff_succ_iff_deriv]
    refine ⟨differentiable_exp_smul_const ℝ a, fun h => by simp at h, ?_⟩
    rw [hderiv]
    exact ih.mul contDiff_const

noncomputable def ev (n : ℕ) : A →ₐ[ℝ] ℂ where
  toFun f := f n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem ev_a (n : ℕ) : ev n a = algebraMap ℝ ℂ (xs n) := rfl

theorem xs_inj : Function.Injective xs := by
  intro m n h
  unfold xs at h
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne'] at h
  exact_mod_cast (by linarith : (m : ℝ) = n)

theorem not_integral : ¬ IsIntegral ℝ a := by
  rintro ⟨p, hmon, hp⟩
  have hroot : ∀ n, p.IsRoot (xs n) := by
    intro n
    have h0 : Polynomial.aeval a p = 0 := hp
    have := congrArg (ev n) h0
    rw [← Polynomial.aeval_algHom_apply, ev_a,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_zero] at this
    exact (FaithfulSMul.algebraMap_eq_zero_iff ℝ ℂ).mp this
  have hinf : Set.Infinite {x | p.IsRoot x} :=
    Set.Infinite.mono (by rintro x ⟨n, rfl⟩; exact hroot n) (Set.infinite_range_of_injective xs_inj)
  exact hmon.ne_zero (Polynomial.eq_zero_of_infinite_isRoot p hinf)

end OMA.X_mo_168909

open OMA.X_mo_168909 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168909.main) := by
  intro h
  have hb := h ℝ ℝ 𝓘(ℝ, ℝ) ℝ A
  let g : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, A), A⟯ :=
    ⟨fun t => NormedSpace.exp (t • a), contDiff_g.contMDiff⟩
  obtain ⟨z, hz⟩ := hb.2 g
  obtain ⟨V, hVf, hV⟩ := range_fin 𝓘(ℝ, ℝ) ℝ A z
  have hmem : ∀ t : ℝ, NormedSpace.exp (t • a) ∈ V := fun t => by
    have := hV t; rw [hz] at this; exact this
  have hclosed : IsClosed (V : Set A) := Submodule.closed_of_finiteDimensional V
  have hpow : ∀ k : ℕ, ∀ t : ℝ, a ^ k * NormedSpace.exp (t • a) ∈ V := by
    intro k
    induction k with
    | zero => simpa using hmem
    | succ k ih =>
      intro t
      have hd : HasDerivAt (fun s : ℝ => a ^ k * NormedSpace.exp (s • a))
          (a ^ k * (a * NormedSpace.exp (t • a))) t :=
        (hasDerivAt_exp_smul_const' a t).const_mul (a ^ k)
      have := deriv_mem hclosed hd ih
      rwa [← mul_assoc, ← pow_succ] at this
  have hpow0 : ∀ k : ℕ, a ^ k ∈ V := fun k => by simpa using hpow k 0
  have hle : Subalgebra.toSubmodule (Algebra.adjoin ℝ {a}) ≤ V := by
    intro x hx
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_eq_sum_range]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hpow0 i)
  have hfd : FiniteDimensional ℝ (Subalgebra.toSubmodule (Algebra.adjoin ℝ {a})) :=
    Submodule.finiteDimensional_of_le hle
  have hfg : (Subalgebra.toSubmodule (Algebra.adjoin ℝ {a})).FG :=
    Submodule.fg_iff_finiteDimensional _ |>.mpr hfd
  exact not_integral (IsIntegral.of_mem_of_fg _ hfg a (Algebra.self_mem_adjoin_singleton ℝ a))
