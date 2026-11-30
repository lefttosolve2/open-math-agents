import OMAStatements.S_mo_168909

open scoped Manifold ContDiff TensorProduct

namespace OMA.P_mo_168909

abbrev A0 : Type := C(Set.Icc (0 : ℝ) 1, ℂ)

/-- The coordinate function `x ↦ x`. -/
noncomputable def a0 : A0 := ⟨fun x => ((x : ℝ) : ℂ), by fun_prop⟩

lemma a0_pow (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : (a0 ^ n) x = ((x : ℝ) : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, a0]

lemma a0_pow_li : LinearIndependent ℝ (fun n : ℕ => a0 ^ n) := by
  have hli : LinearIndependent ℂ (fun n : ℕ => a0 ^ n) := by
    have h1 := (Polynomial.basisMonomials ℂ).linearIndependent
    let f : Polynomial ℂ →ₗ[ℂ] A0 :=
      { toFun := fun p => ⟨fun x => p.eval ((x : ℝ) : ℂ), by fun_prop⟩
        map_add' := by intro p q; ext x; simp
        map_smul' := by intro c p; ext x; simp }
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p hp
      have hroot : ∀ x : Set.Icc (0 : ℝ) 1, p.eval ((x : ℝ) : ℂ) = 0 := by
        intro x
        have := congrArg (fun g : A0 => g x) hp
        simpa [f] using this
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
      have : Set.Infinite ((fun r : ℝ => (r : ℂ)) '' Set.Icc (0 : ℝ) 1) :=
        hinf.image (fun a _ b _ h => by exact_mod_cast h)
      refine this.mono ?_
      rintro _ ⟨r, hr, rfl⟩
      exact hroot ⟨r, hr⟩
    have h2 := h1.map' f (LinearMap.ker_eq_bot.mpr hinj)
    have e : ⇑f ∘ ⇑(Polynomial.basisMonomials ℂ) = fun n => a0 ^ n := by
      funext n
      ext x
      simp [f, Polynomial.coe_basisMonomials]
      rfl
    rw [e] at h2
    exact h2
  exact hli.restrict_scalars' ℝ

lemma deriv_mem {V : Submodule ℝ A0} (hV : IsClosed (V : Set A0)) {f : ℝ → A0}
    (hf : ∀ t, f t ∈ V) (t : ℝ) (hd : DifferentiableAt ℝ f t) : deriv f t ∈ V := by
  have h := hd.hasDerivAt.tendsto_slope_zero
  refine hV.mem_of_tendsto h (Filter.Eventually.of_forall fun s => ?_)
  exact V.smul_mem _ (V.sub_mem (hf _) (hf t))

lemma exists_fd (z : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ ⊗[ℝ] A0) :
    ∃ V : Submodule ℝ A0, FiniteDimensional ℝ V ∧
      ∀ t, OMA.S_mo_168909.canonical 𝓘(ℝ) ℝ A0 z t ∈ V := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, fun t => by simp⟩
  | tmul f a =>
    refine ⟨Submodule.span ℝ {a}, inferInstance, fun t => ?_⟩
    have : OMA.S_mo_168909.canonical 𝓘(ℝ) ℝ A0 (f ⊗ₜ[ℝ] a) t = f t • a := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  | add x y hx hy =>
    obtain ⟨V, hV, hVx⟩ := hx
    obtain ⟨W, hW, hWy⟩ := hy
    refine ⟨V ⊔ W, inferInstance, fun t => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hVx t)) (Submodule.mem_sup_right (hWy t))

noncomputable def F (t : ℝ) : A0 := NormedSpace.exp (t • a0)

lemma F_contDiff : ContDiff ℝ ∞ F := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have h1 : AnalyticAt ℝ (fun s : ℝ => s • a0) t :=
    analyticAt_id.smul analyticAt_const
  exact (AnalyticAt.comp (g := fun x : A0 => NormedSpace.exp x) (f := fun s : ℝ => s • a0)
    (NormedSpace.exp_analytic (𝕂 := ℝ) (t • a0)) h1).contDiffAt

lemma F_iter (n : ℕ) : iteratedDeriv n F = fun t => NormedSpace.exp (t • a0) * a0 ^ n := by
  induction n with
  | zero => funext t; simp [F]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [((hasDerivAt_exp_smul_const a0 t).mul_const (a0 ^ n)).deriv, mul_assoc, ← pow_succ']

lemma F_iter_zero (n : ℕ) : iteratedDeriv n F 0 = a0 ^ n := by
  have e0 : (0 : ℝ) • a0 = 0 := by ext x; simp
  rw [F_iter]
  show NormedSpace.exp ((0 : ℝ) • a0) * a0 ^ n = a0 ^ n
  rw [e0, NormedSpace.exp_zero, one_mul]

end OMA.P_mo_168909

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168909.main) := by
  intro h
  have hs := (h ℝ ℝ 𝓘(ℝ) ℝ OMA.P_mo_168909.A0).2
  let g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, OMA.P_mo_168909.A0), OMA.P_mo_168909.A0⟯ :=
    ⟨OMA.P_mo_168909.F, contMDiff_iff_contDiff.mpr OMA.P_mo_168909.F_contDiff⟩
  obtain ⟨z, hz⟩ := hs g
  obtain ⟨V, hV, hmem⟩ := OMA.P_mo_168909.exists_fd z
  have hF : ∀ t, OMA.P_mo_168909.F t ∈ V := by
    intro t
    have := hmem t
    rw [hz] at this
    exact this
  have hclosed : IsClosed (V : Set OMA.P_mo_168909.A0) := Submodule.closed_of_finiteDimensional V
  have hit : ∀ n t, iteratedDeriv n OMA.P_mo_168909.F t ∈ V := by
    intro n
    induction n with
    | zero => intro t; simpa using hF t
    | succ n ih =>
      intro t
      rw [iteratedDeriv_succ]
      exact OMA.P_mo_168909.deriv_mem hclosed ih t
        ((OMA.P_mo_168909.F_contDiff.differentiable_iteratedDeriv n (by exact_mod_cast ENat.coe_lt_top n)) t)
  have hp : ∀ n, OMA.P_mo_168909.a0 ^ n ∈ V := by
    intro n
    have := hit n 0
    rwa [OMA.P_mo_168909.F_iter_zero] at this
  let v : ℕ → V := fun n => ⟨_, hp n⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp V.subtype OMA.P_mo_168909.a0_pow_li
  have := hv.finite
  exact not_finite ℕ
