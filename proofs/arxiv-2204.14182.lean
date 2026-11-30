import OMAStatements.S_arxiv_2204_14182

-- Every k-linear map T from the dual to A with T (g ∘ R_a) = a * T g gives a compatible
-- product m f g = f ∘ R_(T g). A counital compatible product forces a Frobenius form, and
-- for a Frobenius form e the inverse of a ↦ e ∘ R_a is such a T with counit e. Otherwise a
-- nonzero T comes from the left self-injectivity of A, extended from a cyclic submodule
-- of the dual that maps onto a minimal left ideal.

namespace OMA.P_arxiv_2204_14182

open OMA.S_arxiv_2204_14182

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

theorem rtd_apply (a : A) (f : Module.Dual k A) (x : A) :
    rightTranslateDual a f x = f (x * a) := rfl

/-- The product built from `T`. -/
noncomputable def mOf (T : Module.Dual k A →ₗ[k] A) : DualProduct k A :=
  LinearMap.mk₂ k (fun f g => rightTranslateDual (T g) f)
    (fun f f' g => by ext x; simp [rtd_apply])
    (fun c f g => by ext x; simp [rtd_apply])
    (fun f g g' => by ext x; simp [rtd_apply, mul_add])
    (fun c f g => by ext x; simp [rtd_apply])

theorem mOf_apply (T : Module.Dual k A →ₗ[k] A) (f g : Module.Dual k A) (x : A) :
    mOf T f g x = f (x * T g) := rfl

theorem compat_mOf (T : Module.Dual k A →ₗ[k] A)
    (hT : ∀ a g, T (rightTranslateDual a g) = a * T g) : Compatible (mOf T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g h
    ext x
    have e : mOf T g h = rightTranslateDual (T h) g := rfl
    simp only [mOf_apply, e, hT, mul_assoc]
  · intro f g a x
    simp only [mOf_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc]
  · intro f g a x
    simp only [mOf_apply, hT, mul_assoc]

theorem mOf_ne_zero (T : Module.Dual k A →ₗ[k] A) (hT : T ≠ 0) : mOf T ≠ 0 := by
  intro h
  apply hT
  ext g
  rw [LinearMap.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff k (T g)).1 fun f => ?_
  have := congrArg (fun m : DualProduct k A => m f g 1) h
  simpa [mOf_apply] using this

/-- The map `a ↦ e ∘ R_a`. -/
noncomputable def Phi (e : Module.Dual k A) : A →ₗ[k] Module.Dual k A where
  toFun a := rightTranslateDual a e
  map_add' a b := by ext x; simp [rtd_apply, mul_add]
  map_smul' c a := by ext x; simp [rtd_apply]

theorem Phi_apply (e : Module.Dual k A) (a : A) : Phi e a = rightTranslateDual a e := rfl

theorem counital_frobenius [FiniteDimensional k A] (m : DualProduct k A) (hm : Compatible m)
    (hc : Counital m) : Frobenius k A := by
  obtain ⟨e, he⟩ := hc
  refine ⟨e, ?_⟩
  have inj : Function.Injective (Phi e) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    refine (Module.forall_dual_apply_eq_zero_iff k a).1 fun f => ?_
    have h3 := hm.2.2 f e a 1
    rw [(he f).2] at h3
    have h0 : rightTranslateDual a e = 0 := ha
    rw [h0, map_zero, LinearMap.zero_apply] at h3
    simpa using h3
  have hdim : Module.finrank k A = Module.finrank k (Module.Dual k A) :=
    (Subspace.dual_finrank_eq).symm
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 inj⟩


/-- The dual with the left `A`-action `a • g = g ∘ R_a`. -/
abbrev D (k A : Type) [Field k] [Ring A] [Algebra k A] := Module.Dual k A

noncomputable instance instModD : Module A (D k A) where
  smul a g := (rightTranslateDual a (g : Module.Dual k A) : Module.Dual k A)
  one_smul g := LinearMap.ext fun x => show g (x * 1) = g x by rw [mul_one]
  mul_smul a b g := LinearMap.ext fun x => show g (x * (a * b)) = g (x * a * b) by
    rw [mul_assoc]
  smul_zero a := LinearMap.ext fun x => rfl
  smul_add a g h := LinearMap.ext fun x => rfl
  add_smul a b g := LinearMap.ext fun x => show g (x * (a + b)) = g (x * a) + g (x * b) by
    rw [mul_add, map_add]
  zero_smul g := LinearMap.ext fun x => show g (x * 0) = 0 by rw [mul_zero, map_zero]

theorem smulD (a : A) (g : D k A) :
    a • g = (rightTranslateDual a (g : Module.Dual k A) : D k A) := rfl

theorem exists_T [FiniteDimensional k A] [Nontrivial A] [Module.Injective A A] :
    ∃ T : Module.Dual k A →ₗ[k] A, T ≠ 0 ∧ ∀ a g, T (rightTranslateDual a g) = a * T g := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨I, hI, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule A A)).resolve_left top_ne_bot
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.1
  have key : ∀ a : A, a * x ≠ 0 → ∃ y : A, y * (a * x) = x := by
    intro a hax
    have hle : Submodule.span A {a * x} ≤ I :=
      (Submodule.span_singleton_le_iff_mem _ _).2 (I.smul_mem a hxI)
    have hne : Submodule.span A {a * x} ≠ ⊥ := by
      simpa [Submodule.span_singleton_eq_bot] using hax
    have heq := (hI.le_iff.1 hle).resolve_left hne
    have hx : x ∈ Submodule.span A {a * x} := heq ▸ hxI
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨y, hy⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k A, φ x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx0 ((Module.forall_dual_apply_eq_zero_iff k x).1 hc)
  let f : D k A := rightTranslateDual x φ
  let ψ0 : A →ₗ[A] D k A := LinearMap.toSpanSingleton A (D k A) f
  have hker : LinearMap.ker ψ0 ≤ LinearMap.ker (LinearMap.toSpanSingleton A A x) := by
    intro a ha
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at ha ⊢
    by_contra hax
    obtain ⟨y, hy⟩ := key a hax
    have h1 := LinearMap.congr_fun (show (a • f : Module.Dual k A) = 0 from ha) y
    rw [smulD, rtd_apply] at h1
    simp only [f, rtd_apply, LinearMap.zero_apply, mul_assoc, hy] at h1
    exact hφ h1
  let g : (A ⧸ LinearMap.ker ψ0) →ₗ[A] A :=
    (LinearMap.ker ψ0).liftQ (LinearMap.toSpanSingleton A A x) hker
  let ι : (A ⧸ LinearMap.ker ψ0) →ₗ[A] D k A :=
    (LinearMap.range ψ0).subtype ∘ₗ ψ0.quotKerEquivRange.toLinearMap
  have hι : Function.Injective ι := by
    intro u v huv
    exact ψ0.quotKerEquivRange.injective (Subtype.ext huv)
  obtain ⟨h, hh⟩ := Module.Injective.extension_property A A _ _ ι hι g
  have hf : h f = x := by
    have e1 : ι (Submodule.Quotient.mk 1) = f := by
      simp [ι, ψ0]
    have e2 := LinearMap.congr_fun hh (Submodule.Quotient.mk 1)
    simp only [LinearMap.comp_apply, e1] at e2
    rw [e2]
    simp [g]
  have hsc : ∀ (c : k) (u : Module.Dual k A),
      ((c • u : Module.Dual k A) : D k A) = (algebraMap k A c) • (u : D k A) := by
    intro c u
    rw [smulD]
    ext y
    simp [rtd_apply, ← Algebra.commutes, ← Algebra.smul_def]
  refine ⟨{ toFun := fun u => h u
            map_add' := fun u v => h.map_add u v
            map_smul' := fun c u => by
              simp only [RingHom.id_apply]
              rw [hsc, h.map_smul, smul_eq_mul, Algebra.smul_def] }, ?_, ?_⟩
  · intro h0
    have := LinearMap.congr_fun h0 (rightTranslateDual x φ)
    rw [LinearMap.zero_apply] at this
    exact hx0 (hf.symm.trans this)
  · intro a u
    show h (rightTranslateDual a u) = a * h u
    rw [← smulD, h.map_smul, smul_eq_mul]

end OMA.P_arxiv_2204_14182

open OMA.P_arxiv_2204_14182 OMA.S_arxiv_2204_14182 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2204_14182.main := by
  intro k A _ _ _ _ _ _ hinj _
  by_cases hF : Frobenius k A
  · obtain ⟨e, he⟩ := hF
    let Ψ := LinearEquiv.ofBijective (Phi e) he
    let T : Module.Dual k A →ₗ[k] A := Ψ.symm.toLinearMap
    have hΨ : ∀ g, rightTranslateDual (T g) e = g := fun g => Ψ.apply_symm_apply g
    have hT : ∀ a g, T (rightTranslateDual a g) = a * T g := by
      intro a g
      apply Ψ.injective
      show _ = Phi e (a * T g)
      rw [show Ψ (T (rightTranslateDual a g)) = rightTranslateDual a g from hΨ _, Phi_apply]
      ext x
      conv_lhs => rw [rtd_apply, ← hΨ g, rtd_apply]
      rw [rtd_apply, mul_assoc]
    have hT1 : T e = 1 := by
      apply Ψ.injective
      rw [show Ψ (T e) = e from hΨ e]
      show e = rightTranslateDual 1 e
      ext x; simp [rtd_apply]
    have he0 : e ≠ 0 := by
      intro h0
      have : Phi e 1 = Phi e 0 := by
        rw [map_zero, Phi_apply, h0]; ext x; simp [rtd_apply]
      exact one_ne_zero (he.1 this)
    refine ⟨mOf T, ?_, compat_mOf T hT, ⟨counital_frobenius _ (compat_mOf T hT), fun _ => ⟨e, ?_⟩⟩⟩
    · intro h0
      apply he0
      have := LinearMap.congr_fun (LinearMap.congr_fun h0 e) e
      rw [show mOf T e e = rightTranslateDual (T e) e from rfl, hT1] at this
      ext x
      have := LinearMap.congr_fun this x
      simpa [rtd_apply] using this
    · intro f
      refine ⟨hΨ f, ?_⟩
      show rightTranslateDual (T e) f = f
      rw [hT1]; ext x; simp [rtd_apply]
  · obtain ⟨T, hT0, hT⟩ := exists_T (k := k) (A := A)
    exact ⟨mOf T, mOf_ne_zero T hT0, compat_mOf T hT,
      ⟨counital_frobenius _ (compat_mOf T hT), fun h => (hF h).elim⟩⟩
