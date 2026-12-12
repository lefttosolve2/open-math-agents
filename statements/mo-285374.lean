import Mathlib

/-!
# Question on de Rham complex with distributional coefficients

Source: https://mathoverflow.net/questions/285374

Let `X` be a smooth paracompact manifold, and let `Ω^{p,-∞}_X` be the sheaf of real-valued
`p`-forms on `X` with Schwartz distributional coefficients, forming the distributional de Rham
complex `0 → Ω^{0,-∞}_X → Ω^{1,-∞}_X → ⋯ → Ω^{dim X,-∞}_X → 0` (a fine resolution of the constant
sheaf `ℝ_X`). For a closed subset `A ⊆ X`, taking global sections supported in `A` gives the
cochain complex `Γ_A(X, Ω^{•,-∞}_X)`. Does the `i`-th cohomology of `Γ_A(X, Ω^{•,-∞}_X)` coincide
with `(R^i Γ_A)(ℝ_X)`, the `i`-th right derived functor of `Γ_A` applied to the constant sheaf
`ℝ_X`, for every `i ≥ 0`?
-/

namespace OMA.S_mo_285374

open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace

/-- Model Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Predicate for smooth test functions `φ ∈ C_c^∞(V, ℝ)` compactly supported in `V ⊆ ℝ^n`. -/
def IsTestFun (n : ℕ) (V : Set (Euc n)) (φ : Euc n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ V ∧ IsCompact (tsupport φ)

/-- The `ℝ`-vector space `C_c^∞(V, ℝ)` of smooth test functions compactly supported in `V`. -/
def testFunSubmodule (n : ℕ) (V : Set (Euc n)) : Submodule ℝ (Euc n → ℝ) where
  carrier := { φ | IsTestFun n V φ }
  zero_mem' :=
    have h0 : tsupport (0 : Euc n → ℝ) = ∅ := tsupport_eq_empty_iff.2 rfl
    ⟨contDiff_const, h0.trans_subset (Set.empty_subset V), h0.symm ▸ isCompact_empty⟩
  add_mem' {φ ψ} hφ hψ :=
    ⟨hφ.1.add hψ.1,
      (tsupport_add φ ψ).trans (Set.union_subset hφ.2.1 hψ.2.1),
      (hφ.2.2.union hψ.2.2).of_isClosed_subset (isClosed_tsupport _) (tsupport_add φ ψ)⟩
  smul_mem' c {φ} hφ :=
    have hsub : tsupport (c • φ) ⊆ tsupport φ :=
      closure_minimal
        (fun _ hx => subset_tsupport φ fun h0 => hx ((congrArg (c * ·) h0).trans (mul_zero c)))
        (isClosed_tsupport φ)
    ⟨hφ.1.const_smul c,
      hsub.trans hφ.2.1,
      hφ.2.2.of_isClosed_subset (isClosed_tsupport _) hsub⟩

/-- `j`-th coordinate partial derivative `∂_j φ` on `ℝ^n`. -/
noncomputable def partialFun {n : ℕ} (j : Fin n) (φ : Euc n → ℝ) (x : Euc n) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- `j`-th partial derivative as an `ℝ`-linear endomorphism of `C_c^∞(V, ℝ)`. -/
noncomputable def partialTestFun {n : ℕ} {V : Set (Euc n)} (j : Fin n) :
    testFunSubmodule n V →ₗ[ℝ] testFunSubmodule n V where
  toFun φ :=
    have hsub : tsupport (partialFun j φ.1) ⊆ tsupport φ.1 :=
      closure_minimal
        (fun x hx => Classical.byContradiction fun hnot =>
          hx (have hev : φ.1 =ᶠ[nhds x] (0 : Euc n → ℝ) :=
                Filter.eventually_of_mem ((isClosed_tsupport φ.1).isOpen_compl.mem_nhds hnot)
                  (fun _ hy => Function.notMem_support.1 fun hys => hy (subset_tsupport φ.1 hys))
              congrArg (fun L : Euc n →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
                (hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ)))))
        (isClosed_tsupport φ.1)
    ⟨partialFun j φ.1,
      (φ.2.1.fderiv_right (le_rfl : (∞ : ℕ∞ω) ≤ ∞)).clm_apply contDiff_const,
      hsub.trans φ.2.2.1,
      φ.2.2.2.of_isClosed_subset (isClosed_tsupport _) hsub⟩
  map_add' φ ψ := Subtype.ext (funext fun _ =>
    have hne : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.2 WithTop.top_ne_zero
    congrArg (fun L : Euc n →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
      (fderiv_add (φ.2.1.contDiffAt.differentiableAt hne)
        (ψ.2.1.contDiffAt.differentiableAt hne)))
  map_smul' c φ := Subtype.ext (funext fun _ =>
    have hne : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.2 WithTop.top_ne_zero
    congrArg (fun L : Euc n →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
      (fderiv_const_smul (φ.2.1.contDiffAt.differentiableAt hne) c))

/-- Continuity of a linear functional on `C_c^∞(V, ℝ)` in the Schwartz LF-topology: on every compact
`K ⊆ V`, `T` is bounded by a finite-order `C^M` seminorm. -/
def IsSchwartzContinuous {n : ℕ} {V : Set (Euc n)}
    (T : testFunSubmodule n V →ₗ[ℝ] ℝ) : Prop :=
  ∀ K : Set (Euc n), IsCompact K → K ⊆ V →
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (φ : testFunSubmodule n V) (B : ℝ), 0 ≤ B → tsupport φ.1 ⊆ K →
        (∀ k ≤ M, ∀ x ∈ K, ‖iteratedFDeriv ℝ k φ.1 x‖ ≤ B) → |T φ| ≤ C * B

/-- An alternating `p`-form of Schwartz distributions on `V ⊆ ℝ^n`. -/
def IsLocalDistForm (n p : ℕ) (V : Set (Euc n))
    (ξ : (Fin p → Fin n) → (testFunSubmodule n V →ₗ[ℝ] ℝ)) : Prop :=
  (∀ v : Fin p → Fin n, IsSchwartzContinuous (ξ v)) ∧
    ∀ (v : Fin p → Fin n) (σ : Equiv.Perm (Fin p)),
      ξ (v ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • ξ v

/-- The `ℝ`-vector space of distributional `p`-forms on an open set `V ⊆ ℝ^n`. -/
def localDistFormSubmodule (n p : ℕ) (V : Set (Euc n)) :
    Submodule ℝ ((Fin p → Fin n) → (testFunSubmodule n V →ₗ[ℝ] ℝ)) where
  carrier := { ξ | IsLocalDistForm n p V ξ }
  zero_mem' :=
    ⟨fun _ _ _ _ => ⟨0, 0, le_rfl, fun _ _ _ _ _ => (abs_zero.trans (zero_mul _).symm).le⟩,
      fun _ _ => (smul_zero _).symm⟩
  add_mem' {ξ₁ ξ₂} h₁ h₂ :=
    ⟨fun v K hK hKV =>
      Exists.elim (h₁.1 v K hK hKV) fun M₁ hM₁ =>
      Exists.elim hM₁ fun C₁ hC₁ =>
      Exists.elim (h₂.1 v K hK hKV) fun M₂ hM₂ =>
      Exists.elim hM₂ fun C₂ hC₂ =>
        ⟨max M₁ M₂, C₁ + C₂, add_nonneg hC₁.1 hC₂.1, fun φ B hB hφ hb =>
          (abs_add_le (ξ₁ v φ) (ξ₂ v φ)).trans
            ((add_le_add
              (hC₁.2 φ B hB hφ fun k hk => hb k (hk.trans (le_max_left M₁ M₂)))
              (hC₂.2 φ B hB hφ fun k hk => hb k (hk.trans (le_max_right M₁ M₂)))).trans_eq
              (add_mul C₁ C₂ B).symm)⟩,
      fun v σ => (congrArg₂ (· + ·) (h₁.2 v σ) (h₂.2 v σ)).trans (smul_add _ _ _).symm⟩
  smul_mem' c {ξ} hξ :=
    ⟨fun v K hK hKV =>
      Exists.elim (hξ.1 v K hK hKV) fun M hM =>
      Exists.elim hM fun C hC =>
        ⟨M, |c| * C, mul_nonneg (abs_nonneg c) hC.1, fun φ B hB hφ hb =>
          (abs_mul c (ξ v φ)).trans_le
            ((mul_le_mul_of_nonneg_left (hC.2 φ B hB hφ hb) (abs_nonneg c)).trans_eq
              (mul_assoc |c| C B).symm)⟩,
      fun v σ => (congrArg (c • ·) (hξ.2 v σ)).trans (smul_comm c _ (ξ v))⟩

/-- Distributional de Rham differential
`(dξ)(v_0, …, v_p) = ∑_r (-1)^r ∂_{v_r}(ξ(v ∘ succAbove r))`,
where `(∂_j T)(φ) = -T(∂_j φ)`. -/
noncomputable def localExtDeriv {n p : ℕ} {V : Set (Euc n)} :
    ((Fin p → Fin n) → (testFunSubmodule n V →ₗ[ℝ] ℝ)) →ₗ[ℝ]
      ((Fin (p + 1) → Fin n) → (testFunSubmodule n V →ₗ[ℝ] ℝ)) where
  toFun ξ v :=
    ∑ r : Fin (p + 1), (-1 : ℝ) ^ r.1 • (-(ξ (v ∘ r.succAbove)).comp (partialTestFun (v r)))
  map_add' ξ₁ ξ₂ := funext fun v =>
    (Finset.sum_congr rfl fun r _ =>
      (congrArg ((-1 : ℝ) ^ r.1 • ·)
        (LinearMap.ext fun φ => neg_add (ξ₁ (v ∘ r.succAbove) (partialTestFun (v r) φ))
          (ξ₂ (v ∘ r.succAbove) (partialTestFun (v r) φ)))).trans
        (smul_add _ _ _)).trans Finset.sum_add_distrib
  map_smul' c ξ := funext fun v =>
    (Finset.sum_congr rfl fun r _ =>
      (congrArg ((-1 : ℝ) ^ r.1 • ·)
        (LinearMap.ext fun φ =>
          (mul_neg c (ξ (v ∘ r.succAbove) (partialTestFun (v r) φ))).symm)).trans
        (smul_comm ((-1 : ℝ) ^ r.1) c _)).trans Finset.smul_sum.symm

/-- Atlas-indexed family of local `p`-form functionals on a manifold `X`. -/
abbrev AtlasDistForm (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Euc n) X] (p : ℕ) :
    Type :=
  ∀ e : atlas (Euc n) X, (Fin p → Fin n) → (testFunSubmodule n e.1.target →ₗ[ℝ] ℝ)

/-- Atlas-transition compatibility for a global distributional `p`-form on a smooth `n`-manifold
`X`: on every overlap of charts `e₁, e₂ ∈ atlas (ℝ^n) X`, the local representations agree under
distributional pullback along `e₂ ∘ e₁⁻¹`. -/
def IsChartCompatible (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Euc n) X] (p : ℕ)
    (ξ : AtlasDistForm n X p) : Prop :=
  ∀ (e₁ e₂ : atlas (Euc n) X) (v : Fin p → Fin n) (φ : testFunSubmodule n e₁.1.target),
    tsupport φ.1 ⊆ e₁.1.target ∩ e₁.1.symm ⁻¹' e₂.1.source →
    ∀ ψ : (Fin p → Fin n) → testFunSubmodule n e₂.1.target,
      (∀ (w : Fin p → Fin n) (y : Euc n),
        (ψ w).1 y =
          Set.indicator (e₂.1.target ∩ e₂.1.symm ⁻¹' e₁.1.source)
            (fun z =>
              |LinearMap.det (fderiv ℝ (e₁.1 ∘ e₂.1.symm) z).toLinearMap| *
                (∏ r : Fin p,
                  @inner ℝ (Euc n) _
                    (fderiv ℝ (e₂.1 ∘ e₁.1.symm) (e₁.1 (e₂.1.symm z))
                      (EuclideanSpace.single (v r) 1))
                    (EuclideanSpace.single (w r) 1)) *
                φ.1 (e₁.1 (e₂.1.symm z))) y) →
      ξ e₁ v φ = ∑ w : Fin p → Fin n, ξ e₂ w (ψ w)

/-- A global distributional `p`-form on `X` has support contained in `A ⊆ X` when each chart
component vanishes on every test function compactly supported in the preimage of `X \ A`. -/
def IsDistFormSupportedIn (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Euc n) X]
    (A : Set X) (p : ℕ) (ξ : AtlasDistForm n X p) : Prop :=
  ∀ (e : atlas (Euc n) X) (v : Fin p → Fin n) (φ : testFunSubmodule n e.1.target),
    tsupport φ.1 ⊆ e.1.target ∩ e.1.symm ⁻¹' Aᶜ → ξ e v φ = 0

/-- The `ℝ`-vector space `Γ_A(X, Ω^{p,-∞}_X)` of global distributional `p`-forms on `X` with
support contained in `A`. -/
def distFormSupportedSubmodule (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Euc n) X]
    (A : Set X) (p : ℕ) : Submodule ℝ (AtlasDistForm n X p) where
  carrier := { ξ | (∀ e : atlas (Euc n) X, IsLocalDistForm n p e.1.target (ξ e)) ∧
    IsChartCompatible n X p ξ ∧ IsDistFormSupportedIn n X A p ξ }
  zero_mem' :=
    ⟨fun e => (localDistFormSubmodule n p e.1.target).zero_mem,
      fun _ _ _ _ _ _ _ => Finset.sum_const_zero.symm,
      fun _ _ _ _ => rfl⟩
  add_mem' h₁ h₂ :=
    ⟨fun e => (localDistFormSubmodule n p e.1.target).add_mem (h₁.1 e) (h₂.1 e),
      fun e₁ e₂ v φ hφ ψ hψ =>
        (congrArg₂ (· + ·) (h₁.2.1 e₁ e₂ v φ hφ ψ hψ) (h₂.2.1 e₁ e₂ v φ hφ ψ hψ)).trans
          Finset.sum_add_distrib.symm,
      fun e v φ hφ => (congrArg₂ (· + ·) (h₁.2.2 e v φ hφ) (h₂.2.2 e v φ hφ)).trans (add_zero 0)⟩
  smul_mem' c _ hξ :=
    ⟨fun e => (localDistFormSubmodule n p e.1.target).smul_mem c (hξ.1 e),
      fun e₁ e₂ v φ hφ ψ hψ =>
        (congrArg (c * ·) (hξ.2.1 e₁ e₂ v φ hφ ψ hψ)).trans (Finset.mul_sum Finset.univ _ c),
      fun e v φ hφ => (congrArg (c * ·) (hξ.2.2 e v φ hφ)).trans (mul_zero c)⟩

/-- Subspace of degree-`i` cocycles `ker(d^i : Γ_A(X, Ω^{i,-∞}_X) → Γ_A(X, Ω^{i+1,-∞}_X))`. -/
noncomputable def distCocycleSubmodule (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Euc n) X] (A : Set X) (i : ℕ) :
    Submodule ℝ (AtlasDistForm n X i) where
  carrier := { ξ | ξ ∈ distFormSupportedSubmodule n X A i ∧
    ∀ e : atlas (Euc n) X, localExtDeriv (ξ e) = 0 }
  zero_mem' := ⟨(distFormSupportedSubmodule n X A i).zero_mem, fun _ => map_zero localExtDeriv⟩
  add_mem' h₁ h₂ :=
    ⟨(distFormSupportedSubmodule n X A i).add_mem h₁.1 h₂.1, fun e =>
      (map_add localExtDeriv _ _).trans ((congrArg₂ (· + ·) (h₁.2 e) (h₂.2 e)).trans (add_zero 0))⟩
  smul_mem' c _ hξ :=
    ⟨(distFormSupportedSubmodule n X A i).smul_mem c hξ.1, fun e =>
      (map_smul localExtDeriv c _).trans ((congrArg (c • ·) (hξ.2 e)).trans (smul_zero c))⟩

noncomputable instance instAddCommGroupDistCocycle (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Euc n) X] (A : Set X) (i : ℕ) :
    AddCommGroup (distCocycleSubmodule n X A i) :=
  (distCocycleSubmodule n X A i).addCommGroup

/-- Subspace of degree-`i` coboundaries `im(d^{i-1} : Γ_A(X, Ω^{i-1,-∞}_X) → ker d^i)`. -/
noncomputable def distCoboundarySubmodule (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Euc n) X] (A : Set X) :
    ∀ i : ℕ, Submodule ℝ (distCocycleSubmodule n X A i)
  | 0 => ⊥
  | p + 1 =>
    { carrier := { ξ | ∃ η : distFormSupportedSubmodule n X A p,
        ∀ e : atlas (Euc n) X, localExtDeriv (η.1 e) = ξ.1 e }
      zero_mem' := ⟨0, fun _ => map_zero localExtDeriv⟩
      add_mem' := fun ⟨η₁, h₁⟩ ⟨η₂, h₂⟩ =>
        ⟨η₁ + η₂, fun e => (map_add localExtDeriv _ _).trans (congrArg₂ (· + ·) (h₁ e) (h₂ e))⟩
      smul_mem' := fun c _ ⟨η, hη⟩ =>
        ⟨c • η, fun e => (map_smul localExtDeriv c _).trans (congrArg (c • ·) (hη e))⟩ }

/-- The `i`-th cohomology `H^i(Γ_A(X, Ω^{•,-∞}_X))` of the global distributional de Rham complex on
`X` with support contained in `A`. -/
noncomputable abbrev DistDeRhamCohomologySupported (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Euc n) X] (A : Set X) (i : ℕ) : Type :=
  distCocycleSubmodule n X A i ⧸ distCoboundarySubmodule n X A i

/-- Locally constant real-valued functions on an open set `U ⊆ X`, as an `ℝ`-vector space. -/
def locConstSubmodule {X : Type} [TopologicalSpace X] (U : Opens (TopCat.of X)) :
    Submodule ℝ (U → ℝ) where
  carrier := { f | IsLocallyConstant f }
  zero_mem' := IsLocallyConstant.const 0
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.comp (c * ·)

/-- The constant sheaf `ℝ_X` (sheaf of locally constant `ℝ`-valued functions) on `X`, as an object
of `TopCat.Sheaf (ModuleCat ℝ) (TopCat.of X)`. -/
def constantRealSheaf (X : Type) [TopologicalSpace X] :
    TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of X) where
  obj :=
    { obj := fun U => ModuleCat.of ℝ (locConstSubmodule U.unop)
      map := fun h => ModuleCat.ofHom
        { toFun := fun f =>
            ⟨f.1 ∘ Set.inclusion (leOfHom h.unop),
              f.2.comp_continuous (continuous_inclusion (leOfHom h.unop))⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun {ι} U sf hcompat =>
      let cover : Opens (TopCat.of X) := iSup U
      let sec : ∀ i : ι, locConstSubmodule (U i) := sf
      let idx : cover → ι := fun x => (Opens.mem_iSup.1 x.2).choose
      let idx_mem : ∀ x : cover, x.1 ∈ U (idx x) := fun x => (Opens.mem_iSup.1 x.2).choose_spec
      let g : cover → ℝ := fun x => (sec (idx x)).1 ⟨x.1, idx_mem x⟩
      have hagree : ∀ (i : ι) (x : U i), g ⟨x.1, Opens.mem_iSup.2 ⟨i, x.2⟩⟩ = (sec i).1 x :=
        fun i x =>
          congrFun (congrArg Subtype.val
            (hcompat (idx ⟨x.1, Opens.mem_iSup.2 ⟨i, x.2⟩⟩) i))
            ⟨x.1, ⟨idx_mem ⟨x.1, Opens.mem_iSup.2 ⟨i, x.2⟩⟩, x.2⟩⟩
      have hloc : IsLocallyConstant g :=
        (IsLocallyConstant.iff_exists_open g).2 fun x =>
          Exists.elim ((IsLocallyConstant.iff_exists_open (sec (idx x)).1).1
            (sec (idx x)).2 ⟨x.1, idx_mem x⟩) fun W hW =>
            ⟨Subtype.val ⁻¹' (Subtype.val '' W),
              ((U (idx x)).is_open'.isOpenMap_subtype_val W hW.1).preimage continuous_subtype_val,
              ⟨⟨x.1, idx_mem x⟩, hW.2.1, rfl⟩,
              fun y ⟨z, hzW, hzy⟩ =>
                have hyi : y.1 ∈ U (idx x) := hzy ▸ z.2
                have hzeq : (⟨y.1, hyi⟩ : U (idx x)) = z := Subtype.ext hzy.symm
                (hagree (idx x) ⟨y.1, hyi⟩).trans
                  ((congrArg (sec (idx x)).1 hzeq).trans (hW.2.2 z hzW))⟩
      ⟨(⟨g, hloc⟩ : locConstSubmodule cover),
        fun i => Subtype.ext (funext fun x => hagree i x),
        fun _ hf => Subtype.ext (funext fun x =>
          congrFun (congrArg Subtype.val (hf (idx x))) ⟨x.1, idx_mem x⟩)⟩

/-- The functor `Γ_A : Sh(X, Mod_ℝ) ⥤ Mod_ℝ` of global sections with support contained in a closed
subset `A ⊆ X`, defined by `Γ_A(F) = ker(F(X) → F(X \ A))`. -/
def sectionsSupportedFunctor (X : Type) [TopologicalSpace X] (A : Set X) (hA : IsClosed A) :
    TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of X) ⥤ ModuleCat.{0} ℝ :=
  let U : Opens (TopCat.of X) := ⟨Aᶜ, hA.isOpen_compl⟩
  let r : Opposite.op (⊤ : Opens (TopCat.of X)) ⟶ Opposite.op U := (homOfLE le_top).op
  { obj := fun F => ModuleCat.of ℝ (LinearMap.ker (F.obj.map r).hom)
    map := fun α => ModuleCat.ofHom
      { toFun := fun s =>
          ⟨α.hom.app (Opposite.op ⊤) s.1,
            LinearMap.mem_ker.2
              ((ConcreteCategory.congr_hom (α.hom.naturality r) s.1).symm.trans
                ((congrArg (α.hom.app (Opposite.op U)) s.2).trans
                  (map_zero (α.hom.app (Opposite.op U)).hom)))⟩
        map_add' := fun s t => Subtype.ext (map_add (α.hom.app (Opposite.op ⊤)).hom s.1 t.1)
        map_smul' := fun c s => Subtype.ext (map_smul (α.hom.app (Opposite.op ⊤)).hom c s.1) }
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

instance instAdditiveSectionsSupportedFunctor (X : Type) [TopologicalSpace X]
    (A : Set X) (hA : IsClosed A) :
    (sectionsSupportedFunctor X A hA).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl)

/-- For every smooth paracompact manifold `X`, closed subset `A ⊆ X`, and degree `i ≥ 0`, the
`i`-th cohomology of global sections of the distributional de Rham complex on `X` supported in `A`
is isomorphic as an `ℝ`-vector space to `(R^i Γ_A)(ℝ_X)`. -/
theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ParacompactSpace X] [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
      (A : Set X) (hA : IsClosed A) (i : ℕ),
      Nonempty (DistDeRhamCohomologySupported n X A i ≃ₗ[ℝ]
        (((sectionsSupportedFunctor X A hA).rightDerived i).obj (constantRealSheaf X))) := by
  sorry

end OMA.S_mo_285374
