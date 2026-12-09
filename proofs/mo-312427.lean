import OMAStatements.S_mo_312427

/-!
# Sum of All Projective Dimensions of Simple Modules (MathOverflow 312427)

Self-contained affirmative solution of MathOverflow question 312427 (posed by `Mare`, October 9,
2018): for all integers `1 ≤ n` and `2 ≤ t` and every universe `u`, there exists a
finite-dimensional algebra `A` of left global dimension `n` with `t` isomorphism classes of simple
left modules whose projective dimensions sum to `n * t - 1` (constructed over every field `k` as a
connected split-basic quadratic-monomial bound-quiver algebra of dimension
`Nat.fib (n + 3) + 2 * (t - 2)` and unit Cartan determinant, alongside the complete left-Artinian
No-Top-Gap theorem and simple projective-dimension tuple and sum spectrum classification).
-/

namespace Mathoverflow312427

section

open CategoryTheory

universe u

/-! ### Section 1. Global dimension, left Artinian rings, and the No-Top-Gap theorem -/

/-- The left global dimension of a ring `A`, defined as the supremum of the projective dimensions
of all left `A`-modules in `ModuleCat.{u} A`. -/
noncomputable def globalDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{u} A), projectiveDimension M

/-- A family `S : Fin t → ModuleCat.{u} A` is a complete irredundant list of simple left
`A`-modules if each `S i` is simple, distinct indices are non-isomorphic, and every simple left
`A`-module is isomorphic to some `S i`. -/
def IsCompleteSimpleFamily {A : Type u} [Ring A] {t : ℕ}
    (S : Fin t → ModuleCat.{u} A) : Prop :=
  (∀ i, Simple (S i)) ∧
    (∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) ∧
      (∀ (M : ModuleCat.{u} A), Simple M → ∃ i, Nonempty (M ≅ S i))

/-- A tuple `p : Fin t → ℕ` records the projective dimensions of the family `S`. -/
def IsSimplePDTuple {A : Type u} [Ring A] {t : ℕ}
    (S : Fin t → ModuleCat.{u} A) (p : Fin t → ℕ) : Prop :=
  ∀ i, projectiveDimension (S i) = p i

/-- A ring `A` is connected if it is nontrivial and its only central idempotents are `0` and
`1`. -/
def IsConnectedRing (A : Type u) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, IsIdempotentElem e → (∀ x : A, e * x = x * e) → e = 0 ∨ e = 1

/-- A finite-dimensional `k`-algebra `A` is split-basic with `t` simple modules if `A` modulo a
nilpotent two-sided ideal `I` is `k`-algebra isomorphic to the product `Fin t → k`. -/
def IsSplitBasicAlgebra (k A : Type u) [Field k] [Ring A] [Algebra k A] (t : ℕ) : Prop :=
  ∃ I : TwoSidedIdeal A,
    (∃ m : ℕ, ∀ x : A, x ∈ (I.asIdeal ^ m : Ideal A) → x = 0) ∧
      ∃ φ : A →ₐ[k] (Fin t → k), Function.Surjective φ ∧ ∀ x : A, φ x = 0 ↔ x ∈ I

/-- The admissible simple projective-dimension tuples for global dimension `n` and `t` simple
modules: every entry is at most `n`, and both `n` and `n - 1` appear. -/
def IsAdmissiblePDTuple (n : ℕ) {t : ℕ} (p : Fin t → ℕ) : Prop :=
  (∀ i, p i ≤ n) ∧ (∃ i, p i = n) ∧ (∃ j, p j = n - 1)

/-- The set of sums `φ(A) = ∑ i, pd_A(S_i)` realized by finite-dimensional `k`-algebras `A` of
left global dimension `n` with `t` isomorphism classes of simple left `A`-modules. -/
def realizedPDSums (k : Type u) [Field k] (n t : ℕ) : Set ℕ :=
  {s : ℕ | ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A),
    globalDimension A = n ∧
      ∃ (S : Fin t → ModuleCat.{u} A) (p : Fin t → ℕ),
        IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p ∧ ∑ i, p i = s}

/-- The set of sums `φ(A) = ∑ i, pd_A(S_i)` realized by connected split-basic finite-dimensional
`k`-algebras `A` with `globalDimension A = n`, `globalDimension Aᵐᵒᵖ = n`, and `t` simple
modules. -/
def realizedConnectedBasicPDSums (k : Type u) [Field k] (n t : ℕ) : Set ℕ :=
  {s : ℕ | ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A),
    IsConnectedRing A ∧ IsSplitBasicAlgebra k A t ∧
      globalDimension A = n ∧ globalDimension Aᵐᵒᵖ = n ∧
        ∃ (S : Fin t → ModuleCat.{u} A) (p : Fin t → ℕ),
          IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p ∧ ∑ i, p i = s}

private theorem shortExact_of_linearMap {A : Type u} [Ring A]
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module A X] [Module A Y] [Module A Z]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : ∀ x, g (f x) = 0) (hex : ∀ y, g y = 0 → ∃ x, f x = y) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (by ext x; exact hfg x)).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hg
  exact := (ShortComplex.moduleCat_exact_iff _).mpr hex

private theorem shortExact_submodule_quotient {A : Type u} [Ring A]
    {M : Type u} [AddCommGroup M] [Module A M] (N : Submodule A M) :
    (ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ)
      (by ext x; simp)).ShortExact :=
  shortExact_of_linearMap N.subtype N.mkQ Subtype.val_injective N.mkQ_surjective
    (fun x => by simp)
    (fun y hy => ⟨⟨y, (Submodule.Quotient.mk_eq_zero N).mp hy⟩, rfl⟩)

private theorem shortExact_submodules {A : Type u} [Ring A]
    {M : Type u} [AddCommGroup M] [Module A M] {K L : Submodule A M} (hKL : K ≤ L) :
    (ShortComplex.mk (ModuleCat.ofHom (Submodule.inclusion hKL))
      (ModuleCat.ofHom (K.comap L.subtype).mkQ)
      (by ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr x.2)).ShortExact :=
  shortExact_of_linearMap (Submodule.inclusion hKL) (K.comap L.subtype).mkQ
    (Submodule.inclusion_injective hKL) (Submodule.mkQ_surjective _)
    (fun x => (Submodule.Quotient.mk_eq_zero _).mpr x.2)
    (fun y hy => ⟨⟨y.1, (Submodule.Quotient.mk_eq_zero (K.comap L.subtype)).mp hy⟩, rfl⟩)

private theorem hasProjectiveDimensionLT_dfinsupp {A : Type u} [Ring A]
    {ι : Type u} (F : ι → Type u) [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)] :
    ∀ (d : ℕ), (∀ i, HasProjectiveDimensionLT (ModuleCat.of A (F i)) d) →
      HasProjectiveDimensionLT (ModuleCat.of A (Π₀ i, F i)) d
  | 0, h => by
    have hzero : ∀ i, Subsingleton (F i) := fun i => by
      have hi : Limits.IsZero (ModuleCat.of A (F i)) :=
        (hasProjectiveDimensionLT_zero_iff_isZero _).mp (h i)
      exact (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of A (F i))).mp hi
    have hsub : Subsingleton (Π₀ i, F i) :=
      ⟨fun x y => DFinsupp.ext fun i => (hzero i).elim _ _⟩
    exact (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
      ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of A (Π₀ i, F i))).mpr hsub)
  | 1, h => by
    have _ : ∀ i, Module.Projective A (F i) := fun i =>
      (IsProjective.iff_projective _).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr (h i))
    have hsum : Projective (ModuleCat.of A (Π₀ i, F i)) :=
      (IsProjective.iff_projective _).mp inferInstance
    exact projective_iff_hasProjectiveDimensionLT_one.mp hsum
  | d + 2, h => by
    classical
    let P : ι → Type u := fun i => F i →₀ A
    let π : ∀ i, P i →ₗ[A] F i := fun i => Finsupp.linearCombination A id
    have hπ : ∀ i, Function.Surjective (π i) := fun i x =>
      ⟨Finsupp.single x 1, by rw [Finsupp.linearCombination_single, id_eq, one_smul]⟩
    let K : ι → Type u := fun i => LinearMap.ker (π i)
    let _ (i : ι) : AddCommGroup (K i) := (LinearMap.ker (π i)).toAddSubgroup.toAddCommGroup
    let _ (i : ι) : Module A (K i) := Submodule.module (LinearMap.ker (π i))
    have hK (i : ι) : HasProjectiveDimensionLT (ModuleCat.of A (K i)) (d + 1) := by
      have hSi := shortExact_of_linearMap (X := K i) (Y := P i) (LinearMap.ker (π i)).subtype
        (π i) Subtype.val_injective (hπ i) (fun x => x.2) (fun y h => ⟨⟨y, h⟩, rfl⟩)
      have _ : HasProjectiveDimensionLT (ModuleCat.of A (F i)) (d + 2) := h i
      exact (hSi.hasProjectiveDimensionLT_X₃_iff d ((IsProjective.iff_projective _).mp
        inferInstance)).mp inferInstance
    have _ := hasProjectiveDimensionLT_dfinsupp K (d + 1) hK
    let ιMap : (Π₀ i, K i) →ₗ[A] (Π₀ i, P i) :=
      DFinsupp.mapRange.linearMap fun i => (LinearMap.ker (π i)).subtype
    let πMap : (Π₀ i, P i) →ₗ[A] (Π₀ i, F i) :=
      DFinsupp.mapRange.linearMap π
    have hι : Function.Injective ιMap := fun x y hxy =>
      DFinsupp.ext fun i => Subtype.ext (by
        have hi := congr_arg (fun z : Π₀ j, P j => z i) hxy
        exact hi)
    have hπs : Function.Surjective πMap := fun z =>
      ⟨z.mapRange (fun _ y => if y = 0 then 0 else Finsupp.single y 1) (by simp),
        DFinsupp.ext fun i => by
          by_cases hzi : z i = 0
          · simp [πMap, π, hzi]
          · change Finsupp.linearCombination A id
              (if z i = 0 then 0 else Finsupp.single (z i) 1) = _
            rw [if_neg hzi, Finsupp.linearCombination_single, id_eq, one_smul]⟩
    have hcomp : ∀ x, πMap (ιMap x) = 0 := fun x =>
      DFinsupp.ext fun i => (x i).2
    have hex : ∀ y, πMap y = 0 → ∃ x, ιMap x = y := fun y hy =>
      ⟨⟨fun i => ⟨y i, congr_arg (fun z : Π₀ j, F j => z i) hy⟩,
        Trunc.map (fun s => ⟨s.1, fun i => (s.2 i).imp_right Subtype.ext⟩) y.support'⟩,
        DFinsupp.ext fun _ => rfl⟩
    have hPsum : Projective (ModuleCat.of A (Π₀ i, P i)) :=
      (IsProjective.iff_projective _).mp inferInstance
    have hS := shortExact_of_linearMap (X := Π₀ i, K i) (Y := Π₀ i, P i) ιMap πMap hι hπs hcomp hex
    exact (hS.hasProjectiveDimensionLT_X₃_iff d hPsum).mpr inferInstance

private theorem hasProjectiveDimensionLT_pi_finite {A : Type u} [Ring A]
    {ι : Type} (hfin : Finite ι) (F : ι → Type u)
    [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)]
    (d : ℕ) (h : ∀ i, HasProjectiveDimensionLT (ModuleCat.of A (F i)) d) :
    HasProjectiveDimensionLT (ModuleCat.of A (∀ i, F i)) d := by
  classical
  have _ : Finite ι := hfin
  let _ : Fintype (ULift.{u} ι) := Fintype.ofFinite (ULift.{u} ι)
  let G : ULift.{u} ι → Type u := fun j => F j.down
  have _ : HasProjectiveDimensionLT (ModuleCat.of A (Π₀ j, G j)) d :=
    hasProjectiveDimensionLT_dfinsupp G d (fun j : ULift.{u} ι => h j.down)
  let e1 : (Π₀ j, G j) ≃ₗ[A] (∀ j, G j) :=
    DFinsupp.linearEquivFunOnFintype (R := A) (M := G)
  let e2 : (∀ j, G j) ≃ₗ[A] (∀ i, F i) :=
    { toFun := fun f i => f (ULift.up i)
      invFun := fun g j => g j.down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact hasProjectiveDimensionLT_of_iso (e1.trans e2).toModuleIso d

private theorem artinian_hasProjectiveDimensionLE_all {A : Type u} [Ring A] [IsArtinianRing A]
    {t : ℕ} {S : Fin t → ModuleCat.{u} A} (hS : IsCompleteSimpleFamily S)
    (n : ℕ) (hbound : ∀ i, HasProjectiveDimensionLE (S i) n)
    (M : ModuleCat.{u} A) : HasProjectiveDimensionLE M n := by
  have hmod : ∀ (N : Type u) [AddCommGroup N] [Module A N],
      HasProjectiveDimensionLE (ModuleCat.of A N) n := fun N _ _ => by
    refine IsSemiprimaryRing.induction A A N
      (P := fun X => HasProjectiveDimensionLE (ModuleCat.of A X) n) ?_ ?_
    · intro X _ _ _ _ hss _
      obtain ⟨s, e, hsimp⟩ := isSemisimpleModule_iff_exists_linearEquiv_dfinsupp.mp hss
      have hfac : ∀ m : s, HasProjectiveDimensionLT (ModuleCat.of A m.1) (n + 1) := fun m => by
        have hm : Simple (ModuleCat.of A m.1) :=
          simple_iff_isSimpleModule.mpr (hsimp m)
        obtain ⟨i, ⟨ei⟩⟩ := hS.2.2 _ hm
        have _ : HasProjectiveDimensionLT (S i) (n + 1) := hbound i
        exact hasProjectiveDimensionLT_of_iso ei.symm (n + 1)
      have _ : HasProjectiveDimensionLT (ModuleCat.of A (Π₀ m : s, m.1)) (n + 1) :=
        hasProjectiveDimensionLT_dfinsupp (fun m : s => (m.1 : Type u)) (n + 1) hfac
      exact hasProjectiveDimensionLT_of_iso (LinearEquiv.toModuleIso e.symm) (n + 1)
    · intro X _ _ _ _ N hN hQ
      exact (shortExact_submodule_quotient N).hasProjectiveDimensionLT_X₂ (n + 1) hN hQ
  exact hmod M

private theorem globalDimension_le_nat_iff {A : Type u} [Ring A] (n : ℕ) :
    globalDimension A ≤ n ↔ ∀ M : ModuleCat.{u} A, HasProjectiveDimensionLE M n := by
  simp only [globalDimension, iSup_le_iff, projectiveDimension_le_iff]

private theorem projectiveDimension_le_globalDimension {A : Type u} [Ring A]
    (M : ModuleCat.{u} A) : projectiveDimension M ≤ globalDimension A :=
  le_iSup (fun N : ModuleCat.{u} A => projectiveDimension N) M

private theorem projectiveDimension_eq_nat_of_bounds {A : Type u} [Ring A]
    (M : ModuleCat.{u} A) (hM : ¬ Limits.IsZero M) (d : ℕ)
    (hle : HasProjectiveDimensionLE M d) :
    ∃ m : ℕ, m ≤ d ∧ projectiveDimension M = m := by
  have h1 : projectiveDimension M ≤ (d : WithBot ℕ∞) := (projectiveDimension_le_iff M d).mpr hle
  have h2 : projectiveDimension M ≠ ⊥ := (projectiveDimension_eq_bot_iff M).not.mpr hM
  cases hx : projectiveDimension M with
  | bot => exact absurd hx h2
  | coe v =>
    cases v with
    | top =>
      rw [hx] at h1
      exact absurd (WithBot.coe_le_coe.mp h1) (not_le_of_gt (WithTop.coe_lt_top d))
    | coe m =>
      rw [hx] at h1
      exact ⟨m, by exact_mod_cast h1, rfl⟩

private theorem projectiveDimension_eq_nat_iff {A : Type u} [Ring A]
    (M : ModuleCat.{u} A) (hM : ¬ Limits.IsZero M) (m : ℕ) :
    projectiveDimension M = m ↔
      HasProjectiveDimensionLE M m ∧ (m = 0 ∨ ¬ HasProjectiveDimensionLT M m) := by
  constructor
  · intro h
    refine ⟨(projectiveDimension_le_iff M m).mp (le_of_eq h), ?_⟩
    cases m with
    | zero => exact Or.inl rfl
    | succ k =>
      refine Or.inr ((projectiveDimension_ge_iff M (k + 1)).mp (le_of_eq h.symm))
  · rintro ⟨hle, hge⟩
    have h1 : projectiveDimension M ≤ m := (projectiveDimension_le_iff M m).mpr hle
    cases hge with
    | inl hm =>
      subst hm
      obtain ⟨r, hr, hreq⟩ := projectiveDimension_eq_nat_of_bounds M hM 0 hle
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
      simpa using hreq
    | inr hlt =>
      exact le_antisymm h1 ((projectiveDimension_ge_iff M m).mpr hlt)

private theorem mk_isSimpleModule {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    (hnt : Nontrivial M) (h : ∀ N : Submodule R M, N = ⊥ ∨ N = ⊤) : IsSimpleModule R M :=
  have _ : Nontrivial M := hnt
  { toNontrivial := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
    eq_bot_or_eq_top := h }

/-- **Auslander's global-dimension theorem for left Artinian rings**: for every nontrivial left
Artinian ring `A` with a complete irredundant family `S : Fin t → ModuleCat.{u} A` of simple left
`A`-modules whose projective dimensions are finite (`p : Fin t → ℕ`), the left global dimension of
`A` equals the maximum of `p i`. -/
theorem artinian_globalDimension_eq_sup {A : Type u} [Ring A] [IsArtinianRing A] [Nontrivial A]
    {t : ℕ} {S : Fin t → ModuleCat.{u} A} {p : Fin t → ℕ}
    (hS : IsCompleteSimpleFamily S) (hp : IsSimplePDTuple S p) :
    globalDimension A = Finset.univ.sup (fun i : Fin t => (p i : WithBot ℕ∞)) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal A
  have hI_simp : Simple (ModuleCat.of A (A ⧸ I)) := by
    rw [simple_iff_isSimpleModule]
    have hco : IsCoatom I := Ideal.isMaximal_def.mp hI
    exact mk_isSimpleModule (Submodule.Quotient.nontrivial_iff.mpr hco.1) fun N => by
          let J : Ideal A := N.comap I.mkQ
          have hIJ : I ≤ J := fun x hx => by
            change I.mkQ x ∈ N
            have h0 : I.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hx
            rw [h0]; exact N.zero_mem
          by_cases hJI : J = I
          · left
            rw [Submodule.eq_bot_iff]
            intro y hy
            obtain ⟨x, rfl⟩ := I.mkQ_surjective y
            have hxJ : x ∈ J := hy
            rw [hJI] at hxJ
            exact (Submodule.Quotient.mk_eq_zero I).mpr hxJ
          · right
            have hJtop : J = ⊤ := hco.2 J (lt_of_le_of_ne hIJ (Ne.symm hJI))
            rw [eq_top_iff]
            intro y _
            obtain ⟨x, rfl⟩ := I.mkQ_surjective y
            have : x ∈ J := hJtop ▸ Submodule.mem_top
            exact this
  obtain ⟨i₀, _⟩ := hS.2.2 _ hI_simp
  have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin t => p i)
  have hsup_eq : Finset.univ.sup (fun i : Fin t => (p i : WithBot ℕ∞)) = (p im : WithBot ℕ∞) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i : Fin t => (p i : WithBot ℕ∞)) (Finset.mem_univ im))
    have hle : p i ≤ p im := him ▸ Finset.le_sup (f := p) (Finset.mem_univ i)
    exact_mod_cast hle
  rw [hsup_eq]
  refine le_antisymm ?_ ?_
  · rw [globalDimension_le_nat_iff]
    refine artinian_hasProjectiveDimensionLE_all hS (p im) fun i => ?_
    rw [← projectiveDimension_le_iff, hp i]
    have hle : p i ≤ p im := him ▸ Finset.le_sup (f := p) (Finset.mem_univ i)
    exact_mod_cast hle
  · rw [← hp im]
    exact projectiveDimension_le_globalDimension (S im)

private theorem nontrivial_of_globalDimension_eq_nat {A : Type u} [Ring A]
    {n : ℕ} (hgl : globalDimension A = n) : Nontrivial A := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hbot : globalDimension A = ⊥ := by
    simp only [globalDimension]
    refine le_antisymm (iSup_le fun M => ?_) bot_le
    have hsub : Subsingleton M := Module.subsingleton A M
    have hzero : Limits.IsZero M := (ModuleCat.isZero_iff_subsingleton (M := M)).mpr hsub
    rw [(projectiveDimension_eq_bot_iff M).mpr hzero]
  rw [hbot] at hgl
  exact WithBot.bot_ne_coe hgl

private theorem exists_simple_pd_tuple_of_globalDimension {A : Type u} [Ring A]
    {n t : ℕ} (hgl : globalDimension A = n)
    {S : Fin t → ModuleCat.{u} A} (hS : IsCompleteSimpleFamily S) :
    ∃ p : Fin t → ℕ, IsSimplePDTuple S p ∧ ∀ i, p i ≤ n := by
  have hall : ∀ i, ∃ m : ℕ, m ≤ n ∧ projectiveDimension (S i) = m := fun i => by
    have hle : HasProjectiveDimensionLE (S i) n :=
      ((globalDimension_le_nat_iff n).mp (le_of_eq hgl)) (S i)
    have _ : Simple (S i) := hS.1 i
    exact projectiveDimension_eq_nat_of_bounds (S i) (Simple.not_isZero (S i)) n hle
  exact ⟨fun i => (hall i).choose, fun i => (hall i).choose_spec.2,
    fun i => (hall i).choose_spec.1⟩

private theorem exists_minimal_left_ideal {A : Type u} [Ring A] [IsArtinianRing A] [Nontrivial A] :
    ∃ L : Submodule A A, IsSimpleModule A L := by
  obtain ⟨L, hLne, hLmin⟩ :=
    IsArtinian.set_has_minimal (R := A) (M := A) {I : Submodule A A | I ≠ ⊥} ⟨⊤, top_ne_bot⟩
  refine ⟨L, mk_isSimpleModule ((subsingleton_or_nontrivial L).resolve_left fun hs =>
    hLne ((Submodule.eq_bot_iff L).mpr fun x hx => congr_arg Subtype.val (hs.elim ⟨x, hx⟩ 0)))
    fun K => ?_⟩
  by_cases hK : K = ⊥
  · exact Or.inl hK
  · right
    let K' : Submodule A A := K.map L.subtype
    have hK'ne : K' ≠ ⊥ := fun h0 => hK ((Submodule.eq_bot_iff K).mpr fun x hx => by
      have : (x : A) ∈ K' := ⟨x, hx, rfl⟩
      rw [h0, Submodule.mem_bot] at this
      exact Subtype.ext this)
    have hK'le : K' ≤ L := Submodule.map_subtype_le L K
    have hK'eq : K' = L := eq_of_le_of_not_lt hK'le (hLmin K' hK'ne)
    rw [eq_top_iff]
    intro x _
    have hx : (x : A) ∈ K' := by rw [hK'eq]; exact x.2
    obtain ⟨y, hy, hyx⟩ := hx
    have hye : y = x := Subtype.ext hyx
    rw [← hye]; exact hy

private theorem simple_quotient_of_maximal_sub {A : Type u} [Ring A]
    {M : Type u} [AddCommGroup M] [Module A M]
    {K L : Submodule A M} (hKL : K < L) (hmax : ∀ N : Submodule A M, K ≤ N → N < L → N = K) :
    IsSimpleModule A (L ⧸ K.comap L.subtype) :=
  mk_isSimpleModule
    (Submodule.Quotient.nontrivial_iff.mpr fun htop =>
      hKL.not_ge fun x hx => by
        have hmem : (⟨x, hx⟩ : L) ∈ (⊤ : Submodule A L) := Submodule.mem_top
        rw [← htop] at hmem
        exact hmem)
    fun Q => by
      let N : Submodule A M := (Q.comap (K.comap L.subtype).mkQ).map L.subtype
      have hKN : K ≤ N := fun x hx =>
        ⟨⟨x, hKL.le hx⟩, by
          change (K.comap L.subtype).mkQ ⟨x, hKL.le hx⟩ ∈ Q
          have h0 : (K.comap L.subtype).mkQ ⟨x, hKL.le hx⟩ = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr hx
          rw [h0]; exact Q.zero_mem, rfl⟩
      have hNL : N ≤ L := Submodule.map_subtype_le L _
      by_cases hNlt : N < L
      · left
        have heq := hmax N hKN hNlt
        rw [Submodule.eq_bot_iff]
        intro y hy
        obtain ⟨x, rfl⟩ := (K.comap L.subtype).mkQ_surjective y
        have hxN : (x : M) ∈ N := ⟨x, hy, rfl⟩
        rw [heq] at hxN
        exact (Submodule.Quotient.mk_eq_zero _).mpr hxN
      · right
        have heq : N = L := eq_of_le_of_not_lt hNL hNlt
        rw [eq_top_iff]
        intro y _
        obtain ⟨x, rfl⟩ := (K.comap L.subtype).mkQ_surjective y
        have hxN : (x : M) ∈ N := by rw [heq]; exact x.2
        obtain ⟨z, hz, hzx⟩ := hxN
        have hze : z = x := Subtype.ext hzx
        rw [← hze]; exact hz

/-- **Universal left-Artinian No-Top-Gap theorem**: for every left Artinian ring `A` of finite left
global dimension `n ≥ 1` and every complete irredundant family `S : Fin t → ModuleCat.{u} A` of
simple left `A`-modules with projective dimensions `p : Fin t → ℕ`, we have `2 ≤ t` and
`IsAdmissiblePDTuple n p`, i.e., `∀ i, p i ≤ n`, `∃ i, p i = n`, and `∃ j, p j = n - 1`. -/
theorem artinian_no_top_gap {A : Type u} [Ring A] [IsArtinianRing A]
    {n t : ℕ} (hn : 1 ≤ n) (hgl : globalDimension A = n)
    {S : Fin t → ModuleCat.{u} A} {p : Fin t → ℕ}
    (hS : IsCompleteSimpleFamily S) (hp : IsSimplePDTuple S p) :
    2 ≤ t ∧ IsAdmissiblePDTuple n p := by
  have _ : Nontrivial A := nontrivial_of_globalDimension_eq_nat hgl
  have hle : ∀ i, p i ≤ n := fun i => by
    have h1 : (p i : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
      rw [← hp i, ← hgl]
      exact projectiveDimension_le_globalDimension (S i)
    exact_mod_cast h1
  have hmax : ∃ i, p i = n := by
    by_contra hno
    have hlt : ∀ i, p i ≤ n - 1 := fun i => by
      have hne : p i ≠ n := fun heq => hno ⟨i, heq⟩
      have hi := hle i
      omega
    have hsup := artinian_globalDimension_eq_sup hS hp
    rw [hgl] at hsup
    have hle' : (n : WithBot ℕ∞) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
      rw [hsup]
      exact Finset.sup_le fun i _ => by exact_mod_cast hlt i
    have hnat : n ≤ n - 1 := by exact_mod_cast hle'
    omega
  have hpred : ∃ j, p j = n - 1 := by
    have hPfree : Projective (ModuleCat.of A A) :=
      (IsProjective.iff_projective _).mp inferInstance
    obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
    · obtain ⟨L, hLsimp⟩ := exists_minimal_left_ideal (A := A)
      obtain ⟨j, ⟨ej⟩⟩ := hS.2.2 _ (simple_iff_isSimpleModule.mpr hLsimp)
      refine ⟨j, ?_⟩
      have hQA : HasProjectiveDimensionLT (ModuleCat.of A (A ⧸ L)) 2 :=
        ((globalDimension_le_nat_iff 1).mp (le_of_eq hgl)) (ModuleCat.of A (A ⧸ L))
      have hLpd : HasProjectiveDimensionLT (ModuleCat.of A L) 1 :=
        ((shortExact_submodule_quotient L).hasProjectiveDimensionLT_X₃_iff 0 hPfree).mp hQA
      have hSj : HasProjectiveDimensionLT (S j) 1 := hasProjectiveDimensionLT_of_iso ej 1
      have hjle : (p j : WithBot ℕ∞) < (1 : ℕ) := by
        rw [← hp j]
        exact projectiveDimension_lt_iff.mpr hSj
      have hj0 : p j < 1 := by exact_mod_cast hjle
      omega
    · by_contra hno
      have hgap : ∀ j, p j ≠ n → p j ≤ n - 2 := fun j hj => by
        have h1 := hle j
        have h2 : p j ≠ n - 1 := fun h => hno ⟨j, h⟩
        omega
      let Bad : Set (Submodule A A) :=
        {N | ∃ K : Submodule A A, K < N ∧
          ∃ i : Fin t, p i = n ∧ Nonempty (ModuleCat.of A (N ⧸ K.comap N.subtype) ≅ S i)}
      have htop_bad : (⊤ : Submodule A A) ∈ Bad := by
        obtain ⟨i₁, hi₁⟩ := hmax
        have hSi₁ : IsSimpleModule A (S i₁) :=
          (simple_iff_isSimpleModule' (S i₁)).mp (hS.1 i₁)
        have _ : Nontrivial (S i₁) := hSi₁.nontrivial
        obtain ⟨x, hx⟩ := exists_ne (0 : S i₁)
        let f : A →ₗ[A] S i₁ := LinearMap.toSpanSingleton A (S i₁) x
        have hfsurj : Function.Surjective f := fun y => by
          have hspan : Submodule.span A ({x} : Set (S i₁)) = ⊤ :=
            (hSi₁.eq_bot_or_eq_top _).resolve_left fun hb => hx (by
              have hm : x ∈ Submodule.span A ({x} : Set (S i₁)) :=
                Submodule.subset_span (Set.mem_singleton x)
              rw [hb, Submodule.mem_bot] at hm; exact hm)
          have hy : y ∈ Submodule.span A ({x} : Set (S i₁)) := hspan ▸ Submodule.mem_top
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
          exact ⟨a, rfl⟩
        let K : Submodule A A := LinearMap.ker f
        have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr fun htop => hx (by
          have h1 : (1 : A) ∈ K := htop ▸ Submodule.mem_top
          simpa [K, f] using h1)
        let g : (⊤ : Submodule A A) →ₗ[A] S i₁ := f.comp (Submodule.topEquiv.toLinearMap)
        have hgsurj : Function.Surjective g := hfsurj.comp Submodule.topEquiv.surjective
        have hgker : LinearMap.ker g = K.comap (⊤ : Submodule A A).subtype := by
          ext z; rfl
        let e : ((⊤ : Submodule A A) ⧸ K.comap (⊤ : Submodule A A).subtype) ≃ₗ[A] S i₁ :=
          (Submodule.quotEquivOfEq _ _ hgker.symm).trans (g.quotKerEquivOfSurjective hgsurj)
        exact ⟨K, hKlt, i₁, hi₁, ⟨e.toModuleIso⟩⟩
      obtain ⟨L, ⟨K, hKL, i₁, hi₁, ⟨eLK⟩⟩, hLmin⟩ :=
        IsArtinian.set_has_minimal (R := A) (M := A) Bad ⟨⊤, htop_bad⟩
      have hKpd : HasProjectiveDimensionLT (ModuleCat.of A K) (n - 1) := by
        by_contra hKnot
        obtain ⟨M, ⟨hMK, hMnot⟩, hMmin⟩ := IsArtinian.set_has_minimal (R := A) (M := A)
          {M : Submodule A A | M ≤ K ∧ ¬ HasProjectiveDimensionLT (ModuleCat.of A M) (n - 1)}
          ⟨K, le_rfl, hKnot⟩
        have hMne : M ≠ ⊥ := fun h0 => hMnot (by
          subst h0
          have hz : Limits.IsZero (ModuleCat.of A (⊥ : Submodule A A)) :=
            (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of A (⊥ : Submodule A A))).mpr
              inferInstance
          have _ : HasProjectiveDimensionLT (ModuleCat.of A (⊥ : Submodule A A)) 0 :=
            (hasProjectiveDimensionLT_zero_iff_isZero _).mpr hz
          exact hasProjectiveDimensionLT_of_ge _ 0 (n - 1) (Nat.zero_le _))
        obtain ⟨M', hM'lt, hM'max⟩ :=
          set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A)
            {N : Submodule A A | N < M} ⟨⊥, bot_lt_iff_ne_bot.mpr hMne⟩
        have hqsimp : IsSimpleModule A (M ⧸ M'.comap M.subtype) :=
          simple_quotient_of_maximal_sub hM'lt fun N hM'N hNM =>
            (eq_of_le_of_not_lt hM'N (hM'max N hNM)).symm
        obtain ⟨j, ⟨ej⟩⟩ := hS.2.2 _ (simple_iff_isSimpleModule.mpr hqsimp)
        have hjn : p j ≠ n := fun hjeq => by
          have hMbad : M ∈ Bad := ⟨M', hM'lt, j, hjeq, ⟨ej⟩⟩
          exact hLmin M hMbad (lt_of_le_of_lt hMK hKL)
        have hjle : p j ≤ n - 2 := hgap j hjn
        have hSj : HasProjectiveDimensionLT (S j) (n - 1) := by
          rw [← projectiveDimension_lt_iff, hp j]
          exact_mod_cast (show p j < n - 1 by omega)
        have hqpd : HasProjectiveDimensionLT (ModuleCat.of A (M ⧸ M'.comap M.subtype)) (n - 1) :=
          hasProjectiveDimensionLT_of_iso ej.symm (n - 1)
        have hM'pd : HasProjectiveDimensionLT (ModuleCat.of A M') (n - 1) := by
          by_contra hM'not
          exact hMmin M' ⟨hM'lt.le.trans hMK, hM'not⟩ hM'lt
        exact hMnot ((shortExact_submodules hM'lt.le).hasProjectiveDimensionLT_X₂
          (n - 1) hM'pd hqpd)
      have hLnot : ¬ HasProjectiveDimensionLT (ModuleCat.of A L) n := fun hLpd => by
        have hsub : (n - 1) + 1 = n := by omega
        have hLpd' : HasProjectiveDimensionLT (ModuleCat.of A L) ((n - 1) + 1) := hsub ▸ hLpd
        have hqpd : HasProjectiveDimensionLT (ModuleCat.of A (L ⧸ K.comap L.subtype)) n :=
          hsub ▸ (shortExact_submodules hKL.le).hasProjectiveDimensionLT_X₃ (n - 1) hKpd hLpd'
        have _ : HasProjectiveDimensionLT (ModuleCat.of A (L ⧸ K.comap L.subtype)) n := hqpd
        have hSi : HasProjectiveDimensionLT (S i₁) n := hasProjectiveDimensionLT_of_iso eLK n
        have hlt : (p i₁ : WithBot ℕ∞) < (n : ℕ) := by
          rw [← hp i₁]
          exact projectiveDimension_lt_iff.mpr hSi
        have : p i₁ < n := by exact_mod_cast hlt
        omega
      have hQA : HasProjectiveDimensionLT (ModuleCat.of A (A ⧸ L)) ((n - 1) + 2) := by
        have h1 : HasProjectiveDimensionLT (ModuleCat.of A (A ⧸ L)) (n + 1) :=
          ((globalDimension_le_nat_iff n).mp (le_of_eq hgl)) (ModuleCat.of A (A ⧸ L))
        exact (show n + 1 = (n - 1) + 2 by omega) ▸ h1
      have hLpd : HasProjectiveDimensionLT (ModuleCat.of A L) n := by
        have h1 := ((shortExact_submodule_quotient L).hasProjectiveDimensionLT_X₃_iff
          (n - 1) hPfree).mp hQA
        exact (show (n - 1) + 1 = n by omega) ▸ h1
      exact hLnot hLpd
  obtain ⟨i₁, hi₁⟩ := hmax
  obtain ⟨i₀, hi₀⟩ := hpred
  have hne : i₁ ≠ i₀ := fun heq => by
    have : p i₁ = p i₀ := congr_arg p heq
    omega
  have ht2 : 2 ≤ t := by
    have h1 := i₁.isLt
    have h0 := i₀.isLt
    have hv : i₁.1 ≠ i₀.1 := fun h => hne (Fin.ext h)
    omega
  exact ⟨ht2, hle, ⟨i₁, hi₁⟩, ⟨i₀, hi₀⟩⟩

/-- **Sharp universal two-sided bounds and extremal-multiset characterizations for left Artinian
rings**: every admissible tuple (and hence every left Artinian ring of left global dimension
`n ≥ 1` with `t` simple modules) satisfies `2 * n - 1 ≤ ∑ i, p i ≤ n * t - 1`, with upper
equality if and only if a unique index equals `n - 1` and all others equal `n`, and lower equality
if and only if one index equals `n`, one equals `n - 1`, and all others equal `0`. -/
theorem admissible_sum_bounds_and_cases {n t : ℕ} (hn : 1 ≤ n) {p : Fin t → ℕ}
    (hp : IsAdmissiblePDTuple n p) :
    2 * n - 1 ≤ ∑ i, p i ∧
      ∑ i, p i ≤ n * t - 1 ∧
      (∑ i, p i = n * t - 1 ↔ ∃ j : Fin t, p j = n - 1 ∧ ∀ i : Fin t, i ≠ j → p i = n) ∧
      (∑ i, p i = 2 * n - 1 ↔
        ∃ i₁ i₀ : Fin t, i₁ ≠ i₀ ∧ p i₁ = n ∧ p i₀ = n - 1 ∧
          ∀ i : Fin t, i ≠ i₁ → i ≠ i₀ → p i = 0) := by
  obtain ⟨hle, ⟨i₁, hi₁⟩, ⟨i₀, hi₀⟩⟩ := hp
  have hne : i₁ ≠ i₀ := fun h => by
    have : p i₁ = p i₀ := congr_arg p h
    omega
  have ht2 : 2 ≤ t := by
    have hv : i₁.1 ≠ i₀.1 := fun h => hne (Fin.ext h)
    omega
  have hpair : ({i₁, i₀} : Finset (Fin t)).sum p = 2 * n - 1 := by
    rw [Finset.sum_pair hne, hi₁, hi₀]
    omega
  have hsplit_pair : ∑ i, p i = (2 * n - 1) + (Finset.univ \ {i₁, i₀}).sum p := by
    rw [← hpair, add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
  have hsplit_i₀ : ∑ i, p i = (n - 1) + (Finset.univ.erase i₀).sum p := by
    rw [← hi₀, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
  have herase_le : (Finset.univ.erase i₀).sum p ≤ (t - 1) * n := by
    calc (Finset.univ.erase i₀).sum p
        ≤ (Finset.univ.erase i₀).sum (fun _ => n) := Finset.sum_le_sum fun i _ => hle i
      _ = (t - 1) * n := by simp [Finset.card_erase_of_mem]
  have htop_arith : (n - 1) + (t - 1) * n = n * t - 1 := by
    cases t with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have : n * (k + 1) = n + k * n := by ring
      omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · constructor
    · intro hsum
      have heq : (Finset.univ.erase i₀).sum p = (Finset.univ.erase i₀).sum (fun _ => n) := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      refine ⟨i₀, hi₀, fun i hi => ?_⟩
      exact (Finset.sum_eq_sum_iff_of_le (fun x _ => hle x)).mp heq i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    · rintro ⟨j, hj, hrest⟩
      have hsplit_j : ∑ i, p i = (n - 1) + (Finset.univ.erase j).sum p := by
        rw [← hj, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      have hrest_sum : (Finset.univ.erase j).sum p = (t - 1) * n := by
        calc (Finset.univ.erase j).sum p
            = (Finset.univ.erase j).sum (fun _ => n) :=
              Finset.sum_congr rfl fun i hi => hrest i (Finset.mem_erase.mp hi).1
          _ = (t - 1) * n := by simp [Finset.card_erase_of_mem]
      omega
  · constructor
    · intro hsum
      have hzero : (Finset.univ \ {i₁, i₀}).sum p = 0 := by omega
      refine ⟨i₁, i₀, hne, hi₁, hi₀, fun i h1 h0 => ?_⟩
      refine (Finset.sum_eq_zero_iff.mp hzero) i ?_
      simp [Finset.mem_sdiff, h1, h0]
    · rintro ⟨j₁, j₀, hjne, hj₁, hj₀, hrest⟩
      have hsp : ∑ i, p i = ({j₁, j₀} : Finset (Fin t)).sum p +
          (Finset.univ \ {j₁, j₀}).sum p := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
      have hpj : ({j₁, j₀} : Finset (Fin t)).sum p = 2 * n - 1 := by
        rw [Finset.sum_pair hjne, hj₁, hj₀]; omega
      have hzj : (Finset.univ \ {j₁, j₀}).sum p = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or] at hi
          exact hrest i hi.1 hi.2
      omega

/-- Corollary for every left Artinian ring `A` of left global dimension `n ≥ 1`: its simple
projective dimensions exist as finite natural numbers summing into `[2 * n - 1, n * t - 1]`. -/
theorem artinian_simple_pd_sum_bounds {A : Type u} [Ring A] [IsArtinianRing A]
    {n t : ℕ} (hn : 1 ≤ n) (hgl : globalDimension A = n)
    {S : Fin t → ModuleCat.{u} A} (hS : IsCompleteSimpleFamily S) :
    2 ≤ t ∧ ∃ p : Fin t → ℕ, IsSimplePDTuple S p ∧ IsAdmissiblePDTuple n p ∧
      2 * n - 1 ≤ ∑ i, p i ∧ ∑ i, p i ≤ n * t - 1 := by
  obtain ⟨p, hp, _⟩ := exists_simple_pd_tuple_of_globalDimension hgl hS
  obtain ⟨ht2, hadm⟩ := artinian_no_top_gap hn hgl hS hp
  obtain ⟨hlo, hhi, _, _⟩ := admissible_sum_bounds_and_cases hn hadm
  exact ⟨ht2, p, hp, hadm, hlo, hhi⟩

/-- Every integer `s ∈ [2 * n - 1, n * t - 1]` is the sum of an admissible tuple for `(n, t)` when
`1 ≤ n` and `2 ≤ t`. -/
private theorem exists_admissible_tuple_with_sum {n t s : ℕ}
    (hn : 1 ≤ n) (ht : 2 ≤ t) (hlo : 2 * n - 1 ≤ s) (hhi : s ≤ n * t - 1) :
    ∃ p : Fin t → ℕ, IsAdmissiblePDTuple n p ∧ ∑ i, p i = s := by
  let d : ℕ := s - (2 * n - 1)
  have hd_le : d ≤ (t - 2) * n := by
    have : n * t = 2 * n + (t - 2) * n := by
      cases t with
      | zero => omega
      | succ t1 =>
        cases t1 with
        | zero => omega
        | succ m =>
          simp only [show m + 1 + 1 - 2 = m from rfl]
          ring
    omega
  let p : Fin t → ℕ := fun i =>
    if i.1 = 0 then n - 1
    else if i.1 = 1 then n
    else min n (d - (i.1 - 2) * n)
  have hadm : IsAdmissiblePDTuple n p := by
    refine ⟨fun i => ?_, ⟨⟨1, by omega⟩, by simp [p]⟩, ⟨⟨0, by omega⟩, by simp [p]⟩⟩
    simp only [p]
    split_ifs <;> omega
  have htail : ∀ k : ℕ, ∀ rem : ℕ, rem ≤ k * n →
      ∑ j : Fin k, min n (rem - j.1 * n) = rem := by
    intro k
    induction k with
    | zero =>
      intro rem hrem
      have h0 : rem = 0 := by simpa using hrem
      simp [h0]
    | succ k ih =>
      intro rem hrem
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, zero_mul, Nat.sub_zero, Fin.val_succ]
      have hrec : ∀ j : Fin k, rem - (j.1 + 1) * n = (rem - n) - j.1 * n := fun j => by
        have : (j.1 + 1) * n = n + j.1 * n := by ring
        omega
      simp_rw [hrec]
      rw [ih (rem - n) (by
        have : (k + 1) * n = k * n + n := by ring
        omega)]
      omega
  have hsum : ∑ i, p i = s := by
    cases t with
    | zero => omega
    | succ t1 =>
      cases t1 with
      | zero => omega
      | succ m =>
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [p, Fin.val_zero, Fin.val_succ, ↓reduceIte, Nat.add_eq_zero_iff,
          one_ne_zero, and_false]
        have hne1 : ∀ j : Fin m, j.1 + 1 + 1 ≠ 1 := fun _ => by omega
        have hsimp : ∀ j : Fin m, j.1 + 1 + 1 - 2 = j.1 := fun _ => rfl
        simp_rw [if_neg (hne1 _), hsimp]
        have htm := htail m d (by simpa using hd_le)
        rw [htm]
        dsimp [d]; omega
  exact ⟨p, hadm, hsum⟩

/-- Exact inclusion-exclusion count of admissible ordered tuples: for every `n ≥ 1` and `t ≥ 2`,
the number of admissible tuples `p : Fin t → Fin (n + 1)` (equivalently `p : Fin t → ℕ` with
`IsAdmissiblePDTuple n p`) equals `(n + 1) ^ t - 2 * n ^ t + (n - 1) ^ t`. -/
theorem card_admissible_ordered_tuples (n t : ℕ) (hn : 1 ≤ n) :
    Nat.card {p : Fin t → ℕ // IsAdmissiblePDTuple n p} + 2 * n ^ t =
      (n + 1) ^ t + (n - 1) ^ t ∧
    Nat.card {p : Fin t → ℕ // IsAdmissiblePDTuple n p} =
      (n + 1) ^ t + (n - 1) ^ t - 2 * n ^ t := by
  classical
  let U : Finset (Fin t → Fin (n + 1)) := Finset.univ
  let A : Finset (Fin t → Fin (n + 1)) := U.filter fun f => ∀ i, (f i).1 ≠ n
  let B : Finset (Fin t → Fin (n + 1)) := U.filter fun f => ∀ i, (f i).1 ≠ n - 1
  let G : Finset (Fin t → Fin (n + 1)) :=
    U.filter fun f => (∃ i, (f i).1 = n) ∧ (∃ j, (f j).1 = n - 1)
  have hcardU : U.card = (n + 1) ^ t := by simp [U]
  have hcard_avoid : ∀ a : Fin (n + 1),
      (U.filter fun f : Fin t → Fin (n + 1) => ∀ i, f i ≠ a).card = n ^ t := fun a => by
    let S : Finset (Fin (n + 1)) := Finset.univ.erase a
    have hS : S.card = n := by simp [S, Finset.card_erase_of_mem]
    have heq : (U.filter fun f : Fin t → Fin (n + 1) => ∀ i, f i ≠ a) =
        Fintype.piFinset (fun _ : Fin t => S) := by
      ext f
      simp [U, S, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hS]
  have hcardA : A.card = n ^ t := by
    have : A = U.filter fun f => ∀ i, f i ≠ ⟨n, Nat.lt_succ_self n⟩ := by
      ext f; simp [A, Fin.ext_iff]
    rw [this]; exact hcard_avoid _
  have hcardB : B.card = n ^ t := by
    have : B = U.filter fun f => ∀ i, f i ≠ ⟨n - 1, by omega⟩ := by
      ext f; simp [B, Fin.ext_iff]
    rw [this]; exact hcard_avoid _
  have hcardAB : (A ∩ B).card = (n - 1) ^ t := by
    let a1 : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let a0 : Fin (n + 1) := ⟨n - 1, by omega⟩
    have hne : a0 ≠ a1 := fun h => by
      have : a0.1 = a1.1 := congr_arg Fin.val h
      simp only [a0, a1] at this
      omega
    let S : Finset (Fin (n + 1)) := (Finset.univ.erase a1).erase a0
    have hS : S.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a0⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a1), Finset.card_univ, Fintype.card_fin]
      omega
    have heq : A ∩ B = Fintype.piFinset (fun _ : Fin t => S) := by
      ext f
      simp only [A, B, U, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, Finset.mem_erase, a0, a1]
      exact ⟨fun ⟨h1, h2⟩ i => ⟨fun h => h2 i (congr_arg Fin.val h),
          fun h => h1 i (congr_arg Fin.val h), trivial⟩,
        fun h => ⟨fun i hi => (h i).2.1 (Fin.ext hi), fun i hi => (h i).1 (Fin.ext hi)⟩⟩
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hS]
  have hpart : G.card + (A ∪ B).card = U.card := by
    have hdisj : Disjoint G (A ∪ B) := Finset.disjoint_left.mpr fun f hfG hfAB => by
      simp only [G, A, B, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hfG hfAB
      rcases hfAB with hA | hB
      · obtain ⟨i, hi⟩ := hfG.1; exact hA i hi
      · obtain ⟨j, hj⟩ := hfG.2; exact hB j hj
    have hunion : G ∪ (A ∪ B) = U := by
      ext f
      simp only [G, A, B, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      by_cases h1 : ∃ i, (f i).1 = n
      · by_cases h2 : ∃ j, (f j).1 = n - 1
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inr fun j hj => h2 ⟨j, hj⟩)
      · exact Or.inr (Or.inl fun i hi => h1 ⟨i, hi⟩)
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hie := Finset.card_union_add_card_inter A B
  let e : {f : Fin t → Fin (n + 1) // f ∈ G} ≃ {p : Fin t → ℕ // IsAdmissiblePDTuple n p} :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨fun i => (f i).1, fun i => Nat.lt_succ_iff.mp (f i).2,
          (Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).2.2⟩
      invFun := fun ⟨p, hp⟩ =>
        ⟨fun i => ⟨p i, Nat.lt_succ_of_le (hp.1 i)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.2.2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hnat : Nat.card {p : Fin t → ℕ // IsAdmissiblePDTuple n p} = G.card := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hmain : Nat.card {p : Fin t → ℕ // IsAdmissiblePDTuple n p} + 2 * n ^ t =
      (n + 1) ^ t + (n - 1) ^ t := by omega
  exact ⟨hmain, by omega⟩

/-- The unordered admissible simple projective-dimension multisets for global dimension `n` and `t`
simple modules. -/
def IsAdmissiblePDMultiset (n t : ℕ) (M : Multiset ℕ) : Prop :=
  M.card = t ∧ (∀ x ∈ M, x ≤ n) ∧ n ∈ M ∧ (n - 1) ∈ M

/-- Exact binomial count of admissible unordered multisets: for every `n ≥ 1` and `t ≥ 2`, there
are `Nat.choose (n + t - 2) (t - 2)` multisets `M : Multiset ℕ` satisfying
`IsAdmissiblePDMultiset n t M` (equivalently, multisets `Finset.univ.val.map p` as `p` ranges over
admissible tuples `Fin t → ℕ`). -/
theorem card_admissible_multisets (n t : ℕ) (hn : 1 ≤ n) (ht : 2 ≤ t) :
    Nat.card {M : Multiset ℕ // IsAdmissiblePDMultiset n t M} =
      Nat.choose (n + t - 2) (t - 2) := by
  classical
  let e : Sym (Fin (n + 1)) (t - 2) ≃ {M : Multiset ℕ // IsAdmissiblePDMultiset n t M} :=
    { toFun := fun s =>
        ⟨n ::ₘ (n - 1) ::ₘ s.1.map Fin.val, by
          refine ⟨?_, ?_, Multiset.mem_cons_self _ _,
            Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
          · simp only [Multiset.card_cons, Multiset.card_map, s.2]; omega
          · intro x hx
            simp only [Multiset.mem_cons, Multiset.mem_map] at hx
            rcases hx with rfl | rfl | ⟨a, _, rfl⟩
            · exact le_rfl
            · omega
            · exact Nat.lt_succ_iff.mp a.2⟩
      invFun := fun ⟨M, hcard, hle, hmn, hmn1⟩ =>
        let M' : Multiset ℕ := (M.erase n).erase (n - 1)
        have hM'le : ∀ x ∈ M', x < n + 1 := fun x hx =>
          Nat.lt_succ_of_le (hle x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx)))
        ⟨M'.pmap (fun x hx => (⟨x, hx⟩ : Fin (n + 1))) hM'le, by
          have hmn1' : n - 1 ∈ M.erase n :=
            (Multiset.mem_erase_of_ne (by omega)).mpr hmn1
          have hc1 : (M.erase n).card = M.card - 1 := Multiset.card_erase_of_mem hmn
          have hc2 : ((M.erase n).erase (n - 1)).card = (M.erase n).card - 1 :=
            Multiset.card_erase_of_mem hmn1'
          rw [Multiset.card_pmap, hc2, hc1, hcard]
          omega⟩
      left_inv := fun s => Subtype.ext (by
        have herase : ((n ::ₘ (n - 1) ::ₘ s.1.map Fin.val).erase n).erase (n - 1) =
            s.1.map Fin.val := by
          rw [Multiset.erase_cons_head, Multiset.erase_cons_head]
        have hpm : ∀ (m : Multiset (Fin (n + 1))) (hpf : ∀ x ∈ m.map Fin.val, x < n + 1),
            (m.map Fin.val).pmap (fun x hx => (⟨x, hx⟩ : Fin (n + 1))) hpf = m := fun m =>
          Multiset.induction_on m (fun _ => rfl) fun a m' ih hpf => by
            simp only [Multiset.map_cons, Multiset.pmap_cons]
            exact congr_arg (a ::ₘ ·) (ih _)
        dsimp only
        generalize_proofs hpf
        revert hpf
        rw [herase]
        exact hpm s.1)
      right_inv := fun ⟨M, hcard, hle, hmn, hmn1⟩ => Subtype.ext (by
        dsimp only
        rw [Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
        have hmn1' : n - 1 ∈ M.erase n :=
          (Multiset.mem_erase_of_ne (by omega)).mpr hmn1
        rw [Multiset.cons_erase hmn1', Multiset.cons_erase hmn]) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-! ### Section 2. General quadratic-monomial bound-quiver algebras and master PD formula -/

/-- A quiver on vertex type `V` and arrow type `E` with a relation `zeroRel a b` of forbidden
length-two compositions `a * b = 0`, restricted to composable arrow pairs (`src a = tgt b`). -/
structure QuadMonomialQuiver (V E : Type) where
  /-- Source vertex of an arrow. -/
  src : E → V
  /-- Target vertex of an arrow. -/
  tgt : E → V
  /-- Forbidden length-two compositions `a * b = 0` (`a` applied after `b`). -/
  zeroRel : E → E → Prop
  /-- Every forbidden pair is composable (`src a = tgt b`). -/
  zeroRel_composable : ∀ ⦃a b : E⦄, zeroRel a b → src a = tgt b

/-- A quiver-relation isomorphism between two quadratic-monomial quivers: bijections on vertices
and arrows intertwining `src`, `tgt`, and `zeroRel`. -/
structure QuadMonomialQuiver.Iso {V₁ E₁ V₂ E₂ : Type}
    (Q₁ : QuadMonomialQuiver V₁ E₁) (Q₂ : QuadMonomialQuiver V₂ E₂) where
  /-- Bijection on vertices. -/
  vertEquiv : V₁ ≃ V₂
  /-- Bijection on arrows. -/
  arrowEquiv : E₁ ≃ E₂
  /-- Compatibility with source maps. -/
  map_src : ∀ e : E₁, Q₂.src (arrowEquiv e) = vertEquiv (Q₁.src e)
  /-- Compatibility with target maps. -/
  map_tgt : ∀ e : E₁, Q₂.tgt (arrowEquiv e) = vertEquiv (Q₁.tgt e)
  /-- Exact compatibility with forbidden length-two relations. -/
  map_zeroRel : ∀ a b : E₁, Q₂.zeroRel (arrowEquiv a) (arrowEquiv b) ↔ Q₁.zeroRel a b

/-- The opposite quadratic-monomial quiver, reversing every arrow and every forbidden pair. -/
def QuadMonomialQuiver.opp {V E : Type} (Q : QuadMonomialQuiver V E) :
    QuadMonomialQuiver V E where
  src := Q.tgt
  tgt := Q.src
  zeroRel a b := Q.zeroRel b a
  zeroRel_composable {_ _} h := (Q.zeroRel_composable h).symm

/-- Admissibility of an arrow word `l : List E` (read left-to-right as a composite `a₁ ⋯ aᵣ`)
starting at vertex `s : V` in a quadratic-monomial quiver `Q`. -/
inductive QuadMonomialQuiver.IsAdm {V E : Type} (Q : QuadMonomialQuiver V E) :
    V → List E → Prop
  /-- Trivial length-zero path `e_v` at vertex `v`. -/
  | nil (v : V) : Q.IsAdm v []
  /-- Single arrow `a` starting at `Q.src a`. -/
  | single (a : E) : Q.IsAdm (Q.src a) [a]
  /-- Prepending `a` to a nonempty admissible path `b :: l` when `src a = tgt b` and
  `¬ zeroRel a b`. -/
  | cons {s : V} {a b : E} {l : List E} :
      Q.src a = Q.tgt b → ¬ Q.zeroRel a b → Q.IsAdm s (b :: l) → Q.IsAdm s (a :: b :: l)

/-- The type of admissible paths in a quadratic-monomial quiver `Q`, forming the canonical basis of
its bound-quiver algebra `Q.Alg k`. -/
structure QuadMonomialQuiver.AdmPath {V E : Type} (Q : QuadMonomialQuiver V E) where
  /-- Starting (source) vertex of the path. -/
  start : V
  /-- Sequence of arrows read from last-applied (head) to first-applied (last). -/
  arrows : List E
  /-- Proof that `arrows` is an admissible path starting at `start`. -/
  adm : Q.IsAdm start arrows

/-- Target (ending) vertex of an admissible path in `Q`. -/
def QuadMonomialQuiver.AdmPath.target {V E : Type} {Q : QuadMonomialQuiver V E}
    (p : Q.AdmPath) : V :=
  match p.arrows with
  | [] => p.start
  | a :: _ => Q.tgt a

/-- Weak connectedness of the underlying undirected graph of a quiver `Q`. -/
def QuadMonomialQuiver.IsWeaklyConnected {V E : Type} (Q : QuadMonomialQuiver V E) : Prop :=
  Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen
    (fun x y => ∃ a : E, (Q.src a = x ∧ Q.tgt a = y) ∨ (Q.src a = y ∧ Q.tgt a = x)) u v

/-- Bounded path length (nilpotency of the arrow ideal) for a quadratic-monomial quiver `Q`. -/
def QuadMonomialQuiver.HasPathBound {V E : Type} (Q : QuadMonomialQuiver V E) (B : ℕ) : Prop :=
  ∀ p : Q.AdmPath, p.arrows.length ≤ B

/-- The quadratic-monomial bound-quiver `k`-algebra `kQ / ⟨zeroRel⟩`, realized directly in
universe `u` as finitely supported `k`-linear combinations of admissible paths `Q.AdmPath`. -/
abbrev QuadMonomialQuiver.Alg {V E : Type} (Q : QuadMonomialQuiver V E) (k : Type u) [Field k] :
    Type u :=
  ULift.{u} Q.AdmPath →₀ k

/-- The Cartan matrix `C` of a quadratic-monomial quiver `Q`, with entry `C u v` counting
admissible paths from `v` to `u` (i.e. the multiplicity of `S_u` in `P_v`). -/
noncomputable def QuadMonomialQuiver.cartanMatrix {V E : Type}
    (Q : QuadMonomialQuiver V E) : Matrix V V ℤ :=
  fun u v => (Nat.card {p : Q.AdmPath // p.start = v ∧ p.target = u} : ℤ)

namespace QuadMonomialQuiver

section PathAlgebra

variable {V E : Type} {Q : QuadMonomialQuiver V E}

-- Extensionality for `Q.AdmPath` in terms of `start` and `arrows`.
private theorem AdmPath.ext {p q : Q.AdmPath} (hs : p.start = q.start)
    (ha : p.arrows = q.arrows) : p = q := by
  cases p; cases q; cases hs; cases ha; rfl

/-- Concatenation closure of `Q.IsAdm` when source matches target and no forbidden length-two
product crosses the boundary. -/
theorem isAdm_append {s₁ s₂ : V} {l₁ l₂ : List E}
    (h₁ : Q.IsAdm s₁ l₁) (h₂ : Q.IsAdm s₂ l₂)
    (hs : s₁ = AdmPath.target ⟨s₂, l₂, h₂⟩)
    (hnr : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, ¬ Q.zeroRel a b) :
    Q.IsAdm s₂ (l₁ ++ l₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | single a =>
    revert h₂ hs hnr
    cases l₂ with
    | nil => intro h₂ hs _; cases h₂; dsimp only [AdmPath.target] at hs; exact hs ▸ IsAdm.single a
    | cons b rs => intro h₂ hs hnr; exact IsAdm.cons hs (hnr a rfl b rfl) h₂
  | @cons _ a c rest hsc hnr₁ _ ih =>
    exact IsAdm.cons hsc hnr₁ (ih hs fun x hx y hy =>
      hnr x (by rw [List.getLast?_cons_cons]; exact hx) y hy)

private theorem isAdm_prefix_suffix {s : V} :
    ∀ (l₁ l₂ : List E), Q.IsAdm s (l₁ ++ l₂) →
      ∃ m : V, Q.IsAdm m l₁ ∧ Q.IsAdm s l₂ ∧
        m = (match l₂ with | [] => s | b :: _ => Q.tgt b) ∧
        (∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, ¬ Q.zeroRel a b)
  | [], l₂, h => by
    cases l₂ with
    | nil => exact ⟨s, .nil _, h, rfl, fun _ ha => by simp at ha⟩
    | cons b bs => exact ⟨Q.tgt b, .nil _, h, rfl, fun _ ha => by simp at ha⟩
  | [a], [], h => by
    cases h with
    | single _ => exact ⟨Q.src a, .single a, .nil _, rfl, fun _ _ _ hb => by simp at hb⟩
  | [a], b :: l₂, h => by
    cases h with
    | cons hsc hnr h₂ =>
      refine ⟨Q.src a, .single a, h₂, hsc, fun x hx y hy => ?_⟩
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hx ▸ hy ▸ hnr
  | a :: c :: l₁, l₂, h => by
    change Q.IsAdm s (a :: (c :: (l₁ ++ l₂))) at h
    cases h with
    | cons hsc hnr₁ hrest =>
      obtain ⟨m, hm₁, hm₂, hmeq, hbd⟩ := isAdm_prefix_suffix (c :: l₁) l₂ hrest
      refine ⟨m, .cons hsc hnr₁ hm₁, hm₂, hmeq, fun x hx y hy => ?_⟩
      rw [List.getLast?_cons_cons] at hx
      exact hbd x hx y hy

private theorem isAdm_start_eq_last_src {s : V} :
    ∀ {l : List E} {e : E}, Q.IsAdm s l → l.getLast? = some e → s = Q.src e
  | [], _, _, h => by simp at h
  | [b], _, .single _, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact h ▸ rfl
  | _ :: c :: l, _, .cons _ _ hrest, h => by
    rw [List.getLast?_cons_cons] at h
    exact isAdm_start_eq_last_src hrest h

private theorem isAdm_reverse {s : V} :
    ∀ {l : List E}, Q.IsAdm s l →
      Q.opp.IsAdm (match l with | [] => s | a :: _ => Q.tgt a) l.reverse
  | [], .nil v => .nil v
  | [a], .single _ => .single a
  | a :: b :: l, .cons hsc hnr hrest => by
    have hrev : Q.opp.IsAdm (Q.tgt b) (b :: l).reverse := isAdm_reverse hrest
    have h1 : Q.opp.IsAdm (Q.tgt a) [a] := .single a
    have happ : Q.opp.IsAdm (Q.tgt a) ((b :: l).reverse ++ [a]) :=
      isAdm_append (Q := Q.opp) hrev h1 hsc.symm fun x hx y hy => by
        have hxb : x = b := by
          rw [List.getLast?_reverse, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          exact hx.symm
        have hya : y = a := by
          simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
          exact hy.symm
        exact hxb ▸ hya ▸ hnr
    simpa [List.reverse_cons, List.append_assoc] using happ

private def AdmPath.rev (p : Q.AdmPath) : Q.opp.AdmPath where
  start := p.target
  arrows := p.arrows.reverse
  adm := isAdm_reverse p.adm

private theorem AdmPath.rev_target (p : Q.AdmPath) : p.rev.target = p.start := by
  rcases p with ⟨s, l, h⟩
  cases l with
  | nil => rfl
  | cons a rest =>
    dsimp [AdmPath.rev, AdmPath.target]
    have hne : (a :: rest).reverse ≠ [] := by simp
    cases hrev : (a :: rest).reverse with
    | nil => exact absurd hrev hne
    | cons x xs =>
      have hlast : (a :: rest).getLast? = some x := by
        rw [← List.head?_reverse, hrev, List.head?_cons]
      exact (isAdm_start_eq_last_src h hlast).symm

private def AdmPath.revEquiv (Q : QuadMonomialQuiver V E) : Q.AdmPath ≃ Q.opp.AdmPath where
  toFun := AdmPath.rev
  invFun := AdmPath.rev (Q := Q.opp)
  left_inv p := AdmPath.ext (AdmPath.rev_target p) (List.reverse_reverse p.arrows)
  right_inv q := AdmPath.ext (AdmPath.rev_target (Q := Q.opp) q) (List.reverse_reverse q.arrows)

/-- Predicate asserting that admissible path `p` may be concatenated on the left of `q` without
creating a forbidden length-two subword at the junction. -/
def pathCanMul (p q : Q.AdmPath) : Prop :=
  p.start = q.target ∧ ∀ a ∈ p.arrows.getLast?, ∀ b ∈ q.arrows.head?, ¬ Q.zeroRel a b

/-- Concatenation of two composable admissible paths `p` and `q` when `pathCanMul p q` holds. -/
def pathConcat (p q : Q.AdmPath) (h : pathCanMul p q) : Q.AdmPath where
  start := q.start
  arrows := p.arrows ++ q.arrows
  adm := isAdm_append p.adm q.adm h.1 h.2

private theorem pathConcat_target (p q : Q.AdmPath) (h : pathCanMul p q) :
    (pathConcat p q h).target = p.target := by
  rcases p with ⟨sp, lp, hp⟩
  cases lp with
  | nil => exact h.1.symm
  | cons a _ => rfl

private theorem pathCanMul_assoc (p q r : Q.AdmPath) :
    (∃ hpq : pathCanMul p q, pathCanMul (pathConcat p q hpq) r) ↔
      (∃ hqr : pathCanMul q r, pathCanMul p (pathConcat q r hqr)) := by
  constructor
  · rintro ⟨⟨hs1, hb1⟩, ⟨hs2, hb2⟩⟩
    have hqr : pathCanMul q r := ⟨hs2, fun a ha b hb => by
      apply hb2 a _ b hb
      change a ∈ (p.arrows ++ q.arrows).getLast?
      rcases q with ⟨sq, lq, hq⟩
      cases lq with
      | nil => simp at ha
      | cons c cs =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c cs)]
        exact ha⟩
    refine ⟨hqr, ⟨by rw [pathConcat_target]; exact hs1, fun a ha b hb => ?_⟩⟩
    change b ∈ (q.arrows ++ r.arrows).head? at hb
    cases hq : q.arrows with
    | nil =>
      simp only [hq, List.nil_append] at hb
      apply hb2 a _ b hb
      change a ∈ (p.arrows ++ q.arrows).getLast?
      simp [hq, ha]
    | cons c cs =>
      have hcb : c = b := by
        rw [hq, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        exact hb
      exact hb1 a ha b (by rw [hq, List.head?_cons, Option.mem_def, hcb])
  · rintro ⟨⟨hs2, hb2⟩, ⟨hs1, hb1⟩⟩
    let hqr0 : pathCanMul q r := ⟨hs2, hb2⟩
    have hpq : pathCanMul p q := ⟨by
      have ht := pathConcat_target q r hqr0
      exact hs1.trans ht, fun a ha b hb =>
      hb1 a ha b (by
        change b ∈ (q.arrows ++ r.arrows).head?
        cases hq : q.arrows with
        | nil => simp [hq] at hb
        | cons c cs =>
          rw [hq, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          rw [List.cons_append, List.head?_cons, Option.mem_def, hb])⟩
    refine ⟨hpq, ⟨hs2, fun a ha b hb => ?_⟩⟩
    change a ∈ (p.arrows ++ q.arrows).getLast? at ha
    cases hq : q.arrows with
    | nil =>
      simp only [hq, List.append_nil] at ha
      exact hb1 a ha b (by change b ∈ (q.arrows ++ r.arrows).head?; simp [hq, hb])
    | cons c cs =>
      rw [hq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c cs)] at ha
      exact hb2 a (by rwa [hq]) b hb

/-- Finiteness of `Q.AdmPath` whenever both `V` and `E` are finite and path lengths are bounded. -/
theorem finite_admPath_of_bound [Finite V] [Finite E] {B : ℕ}
    (hB : Q.HasPathBound B) : Finite Q.AdmPath := by
  let f : Q.AdmPath → V × (Fin B → Option E) := fun p =>
    ⟨p.start, fun i => p.arrows[i.1]?⟩
  refine Finite.of_injective f fun p q hpq => ?_
  have hs : p.start = q.start := congr_arg Prod.fst hpq
  have hfn := congr_fun (congr_arg Prod.snd hpq)
  refine AdmPath.ext hs (List.ext_getElem? fun m => ?_)
  by_cases hm : m < B
  · exact hfn ⟨m, hm⟩
  · have hp : p.arrows[m]? = none := List.getElem?_eq_none (le_trans (hB p) (by omega))
    have hq : q.arrows[m]? = none := List.getElem?_eq_none (le_trans (hB q) (by omega))
    exact hp.trans hq.symm

private theorem hasPathBound_of_finite [Finite Q.AdmPath] :
    ∃ B : ℕ, Q.HasPathBound B := by
  have _ : Fintype Q.AdmPath := Fintype.ofFinite Q.AdmPath
  exact ⟨Finset.univ.sup (fun p : Q.AdmPath => p.arrows.length),
    fun p => Finset.le_sup (f := fun q : Q.AdmPath => q.arrows.length) (Finset.mem_univ p)⟩

/-- Product of two basis path elements in `Q.Alg k`: their concatenated path when composable and
relation-free at the junction, and `0` otherwise. -/
noncomputable def basisMul (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    (p q : Q.AdmPath) : Q.Alg k :=
  @dite _ (pathCanMul p q) (Classical.propDecidable _)
    (fun h => Finsupp.single (ULift.up (pathConcat p q h)) 1)
    (fun _ => 0)

/-- Bilinear multiplication map on the path-basis space `Q.Alg k`. -/
noncomputable def algMulLin (Q : QuadMonomialQuiver V E) (k : Type u) [Field k] :
    Q.Alg k →ₗ[k] Q.Alg k →ₗ[k] Q.Alg k :=
  Finsupp.lsum k (R := k) fun p : ULift.{u} Q.AdmPath =>
    LinearMap.toSpanSingleton k (Q.Alg k →ₗ[k] Q.Alg k)
      (Finsupp.lsum k (R := k) fun q : ULift.{u} Q.AdmPath =>
        LinearMap.toSpanSingleton k (Q.Alg k) (basisMul Q k p.down q.down))

/-- Length-zero stationary admissible path `e_v` at vertex `v : V`. -/
def idPath (Q : QuadMonomialQuiver V E) (v : V) : Q.AdmPath :=
  ⟨v, [], .nil v⟩

/-- Multiplicative identity `∑ v, e_v` of `Q.Alg k`. -/
noncomputable def algOne (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : Q.Alg k :=
  ∑ v : V, Finsupp.single (ULift.up (Q.idPath v)) (1 : k)

private theorem algMulLin_single (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    (p q : Q.AdmPath) (a b : k) :
    algMulLin Q k (Finsupp.single (ULift.up p) a) (Finsupp.single (ULift.up q) b) =
      (a * b) • basisMul Q k p q := by
  simp [algMulLin, mul_smul]

private theorem basisMul_pos (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    {p q : Q.AdmPath} (h : pathCanMul p q) :
    basisMul Q k p q = Finsupp.single (ULift.up (pathConcat p q h)) 1 := by
  unfold basisMul; exact dif_pos h

private theorem basisMul_neg (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    {p q : Q.AdmPath} (h : ¬ pathCanMul p q) :
    basisMul Q k p q = 0 := by
  unfold basisMul; exact dif_neg h

private theorem basisMul_assoc (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    (p q r : Q.AdmPath) :
    algMulLin Q k (basisMul Q k p q) (Finsupp.single (ULift.up r) 1) =
      algMulLin Q k (Finsupp.single (ULift.up p) 1) (basisMul Q k q r) := by
  by_cases hL : ∃ hpq : pathCanMul p q, pathCanMul (pathConcat p q hpq) r
  · obtain ⟨hqr, hp_qr⟩ := (pathCanMul_assoc p q r).mp hL
    obtain ⟨hpq, hpqr⟩ := hL
    have heq : pathConcat (pathConcat p q hpq) r hpqr =
        pathConcat p (pathConcat q r hqr) hp_qr :=
      AdmPath.ext rfl (List.append_assoc _ _ _)
    rw [basisMul_pos Q k hpq, basisMul_pos Q k hqr, algMulLin_single, algMulLin_single,
      one_mul, one_smul, one_smul, basisMul_pos Q k hpqr, basisMul_pos Q k hp_qr, heq]
  · have hR : ¬ ∃ hqr : pathCanMul q r, pathCanMul p (pathConcat q r hqr) :=
      fun h => hL ((pathCanMul_assoc p q r).mpr h)
    by_cases hpq : pathCanMul p q
    · have h1 : ¬ pathCanMul (pathConcat p q hpq) r := fun h => hL ⟨hpq, h⟩
      rw [basisMul_pos Q k hpq, algMulLin_single, one_mul, one_smul, basisMul_neg Q k h1]
      by_cases hqr : pathCanMul q r
      · have h2 : ¬ pathCanMul p (pathConcat q r hqr) := fun h => hR ⟨hqr, h⟩
        rw [basisMul_pos Q k hqr, algMulLin_single, one_mul, one_smul, basisMul_neg Q k h2]
      · rw [basisMul_neg Q k hqr, map_zero]
    · rw [basisMul_neg Q k hpq, map_zero, LinearMap.zero_apply]
      by_cases hqr : pathCanMul q r
      · have h2 : ¬ pathCanMul p (pathConcat q r hqr) := fun h => hR ⟨hqr, h⟩
        rw [basisMul_pos Q k hqr, algMulLin_single, one_mul, one_smul, basisMul_neg Q k h2]
      · rw [basisMul_neg Q k hqr, map_zero]

private theorem basisMul_idPath_left (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    [DecidableEq V] (v : V) (p : Q.AdmPath) :
    basisMul Q k (Q.idPath v) p =
      if v = p.target then Finsupp.single (ULift.up p) 1 else 0 := by
  by_cases hv : v = p.target
  · have hm : pathCanMul (Q.idPath v) p := ⟨hv, fun _ h => by simp [idPath] at h⟩
    have hc : pathConcat (Q.idPath v) p hm = p := AdmPath.ext rfl rfl
    rw [basisMul_pos Q k hm, hc, if_pos hv]
  · have hm : ¬ pathCanMul (Q.idPath v) p := fun h => hv h.1
    rw [basisMul_neg Q k hm, if_neg hv]

private theorem basisMul_idPath_right (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    [DecidableEq V] (p : Q.AdmPath) (v : V) :
    basisMul Q k p (Q.idPath v) =
      if p.start = v then Finsupp.single (ULift.up p) 1 else 0 := by
  by_cases hv : p.start = v
  · have hm : pathCanMul p (Q.idPath v) := ⟨hv, fun _ _ _ h => by simp [idPath] at h⟩
    have hc : pathConcat p (Q.idPath v) hm = p := AdmPath.ext hv.symm (List.append_nil _)
    rw [basisMul_pos Q k hm, hc, if_pos hv]
  · have hm : ¬ pathCanMul p (Q.idPath v) := fun h => hv h.1
    rw [basisMul_neg Q k hm, if_neg hv]

/-- Associativity of multiplication on `Q.Alg k`. -/
theorem algMulLin_assoc (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    (x y z : Q.Alg k) :
    algMulLin Q k (algMulLin Q k x y) z = algMulLin Q k x (algMulLin Q k y z) := by
  let lhs : Q.Alg k →ₗ[k] Q.Alg k →ₗ[k] Q.Alg k →ₗ[k] Q.Alg k :=
    { toFun := fun a =>
        { toFun := fun b =>
            { toFun := fun c => algMulLin Q k (algMulLin Q k a b) c
              map_add' := fun c₁ c₂ => map_add _ c₁ c₂
              map_smul' := fun r c => map_smul _ r c }
          map_add' := fun b₁ b₂ => LinearMap.ext fun c => by simp
          map_smul' := fun r b => LinearMap.ext fun c => by simp }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => LinearMap.ext fun c => by simp
      map_smul' := fun r a => LinearMap.ext fun b => LinearMap.ext fun c => by simp }
  let rhs : Q.Alg k →ₗ[k] Q.Alg k →ₗ[k] Q.Alg k →ₗ[k] Q.Alg k :=
    { toFun := fun a =>
        { toFun := fun b =>
            { toFun := fun c => algMulLin Q k a (algMulLin Q k b c)
              map_add' := fun c₁ c₂ => by simp
              map_smul' := fun r c => by simp }
          map_add' := fun b₁ b₂ => LinearMap.ext fun c => by simp
          map_smul' := fun r b => LinearMap.ext fun c => by simp }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => LinearMap.ext fun c => by simp
      map_smul' := fun r a => LinearMap.ext fun b => LinearMap.ext fun c => by simp }
  have heq : lhs = rhs := by
    apply Finsupp.lhom_ext'; intro ⟨p⟩; apply LinearMap.ext_ring
    apply Finsupp.lhom_ext'; intro ⟨q⟩; apply LinearMap.ext_ring
    apply Finsupp.lhom_ext'; intro ⟨r⟩; apply LinearMap.ext_ring
    ext ⟨w⟩
    exact congr_arg (fun z : Q.Alg k => z (ULift.up w)) (by
      simpa [lhs, rhs, algMulLin_single] using basisMul_assoc Q k p q r)
  exact congr_arg (fun F => F x y z) heq

/-- Left-identity law for `algOne Q k` on `Q.Alg k`. -/
theorem algMulLin_one_left (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] (x : Q.Alg k) :
    algMulLin Q k (algOne Q k) x = x := by
  classical
  let f : Q.Alg k →ₗ[k] Q.Alg k := algMulLin Q k (algOne Q k)
  have hf : f = LinearMap.id := by
    apply Finsupp.lhom_ext'; intro ⟨p⟩; apply LinearMap.ext_ring
    change algMulLin Q k (algOne Q k) (Finsupp.single (ULift.up p) 1) =
      Finsupp.single (ULift.up p) 1
    simp [algOne, map_sum, algMulLin_single, basisMul_idPath_left]
  exact congr_arg (fun g => g x) hf

/-- Right-identity law for `algOne Q k` on `Q.Alg k`. -/
theorem algMulLin_one_right (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] (x : Q.Alg k) :
    algMulLin Q k x (algOne Q k) = x := by
  classical
  let f : Q.Alg k →ₗ[k] Q.Alg k := (algMulLin Q k).flip (algOne Q k)
  have hf : f = LinearMap.id := by
    apply Finsupp.lhom_ext'; intro ⟨p⟩; apply LinearMap.ext_ring
    change algMulLin Q k (Finsupp.single (ULift.up p) 1) (algOne Q k) =
      Finsupp.single (ULift.up p) 1
    simp [algOne, map_sum, algMulLin_single, basisMul_idPath_right]
  exact congr_arg (fun g => g x) hf

/-- The ring structure on the quadratic-monomial bound-quiver algebra `Q.Alg k`. -/
noncomputable instance (priority := 2000) instRingAlg (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : Ring (Q.Alg k) :=
  { (inferInstance : AddCommGroup (Q.Alg k)) with
    mul := fun x y => algMulLin Q k x y
    one := algOne Q k
    zero_mul := fun y => LinearMap.congr_fun (map_zero (algMulLin Q k)) y
    mul_zero := fun x => map_zero (algMulLin Q k x)
    left_distrib := fun x y z => map_add (algMulLin Q k x) y z
    right_distrib := fun x y z => LinearMap.congr_fun (map_add (algMulLin Q k) x y) z
    mul_assoc := algMulLin_assoc Q k
    one_mul := algMulLin_one_left Q k
    mul_one := algMulLin_one_right Q k }

/-- High-priority semiring projection on `Q.Alg k` (overriding pointwise `Finsupp` instances). -/
noncomputable instance (priority := 2000) instSemiringAlg (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : Semiring (Q.Alg k) := (instRingAlg Q k).toSemiring

/-- High-priority non-unital ring projection on `Q.Alg k`. -/
noncomputable instance (priority := 2000) instNonUnitalRingAlg (Q : QuadMonomialQuiver V E)
    [Fintype V] (k : Type u) [Field k] : NonUnitalRing (Q.Alg k) :=
  (instRingAlg Q k).toNonUnitalRing

/-- High-priority non-unital non-associative ring projection on `Q.Alg k`. -/
noncomputable instance (priority := 2000) instNonUnitalNonAssocRingAlg
    (Q : QuadMonomialQuiver V E) [Fintype V] (k : Type u) [Field k] :
    NonUnitalNonAssocRing (Q.Alg k) := (instNonUnitalRingAlg Q k).toNonUnitalNonAssocRing

/-- High-priority non-unital semiring projection on `Q.Alg k`. -/
noncomputable instance (priority := 2000) instNonUnitalSemiringAlg (Q : QuadMonomialQuiver V E)
    [Fintype V] (k : Type u) [Field k] : NonUnitalSemiring (Q.Alg k) :=
  (instSemiringAlg Q k).toNonUnitalSemiring

/-- High-priority non-unital non-associative semiring projection on `Q.Alg k`. -/
noncomputable instance (priority := 2000) instNonUnitalNonAssocSemiringAlg
    (Q : QuadMonomialQuiver V E) [Fintype V] (k : Type u) [Field k] :
    NonUnitalNonAssocSemiring (Q.Alg k) :=
  (instNonUnitalSemiringAlg Q k).toNonUnitalNonAssocSemiring

/-- High-priority `Distrib` projection on `Q.Alg k`. -/
noncomputable instance (priority := 2000) instDistribAlg (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : Distrib (Q.Alg k) := (instRingAlg Q k).toDistrib

/-- High-priority `MulZeroClass` projection on `Q.Alg k`. -/
noncomputable instance (priority := 2000) instMulZeroClassAlg (Q : QuadMonomialQuiver V E)
    [Fintype V] (k : Type u) [Field k] : MulZeroClass (Q.Alg k) :=
  (instNonUnitalSemiringAlg Q k).toMulZeroClass

/-- High-priority `SemigroupWithZero` projection on `Q.Alg k`. -/
noncomputable instance (priority := 2000) instSemigroupWithZeroAlg (Q : QuadMonomialQuiver V E)
    [Fintype V] (k : Type u) [Field k] : SemigroupWithZero (Q.Alg k) :=
  (instNonUnitalSemiringAlg Q k).toSemigroupWithZero

/-- High-priority `Mul` projection on `Q.Alg k`. -/
noncomputable instance (priority := 2000) instMulAlg (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : Mul (Q.Alg k) := (instRingAlg Q k).toMul

/-- Left-scalar linearity of multiplication on `Q.Alg k`. -/
theorem algMulLin_smul_left (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    (r : k) (x y : Q.Alg k) :
    algMulLin Q k (r • x) y = r • algMulLin Q k x y := by
  exact LinearMap.congr_fun (map_smul (algMulLin Q k) r x) y

/-- Left scalar-identity law `(r • 1) * x = r • x` on `Q.Alg k`. -/
theorem algMul_smul_one_left (Q : QuadMonomialQuiver V E) [Fintype V] (k : Type u) [Field k]
    (r : k) (x : Q.Alg k) : (r • (1 : Q.Alg k)) * x = r • x := by
  change algMulLin Q k (r • algOne Q k) x = r • x
  rw [algMulLin_smul_left, algMulLin_one_left]

/-- Right scalar-identity law `x * (r • 1) = r • x` on `Q.Alg k`. -/
theorem algMul_smul_one_right (Q : QuadMonomialQuiver V E) [Fintype V] (k : Type u) [Field k]
    (r : k) (x : Q.Alg k) : x * (r • (1 : Q.Alg k)) = r • x := by
  change algMulLin Q k x (r • algOne Q k) = r • x
  rw [map_smul, algMulLin_one_right]

/-- The `k`-algebra structure on the quadratic-monomial bound-quiver algebra `Q.Alg k`. -/
noncomputable instance (priority := 2000) instAlgebraAlg (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : Algebra k (Q.Alg k) :=
  Algebra.ofModule' (algMul_smul_one_left Q k) (algMul_smul_one_right Q k)

/-- Canonical `k`-basis of `Q.Alg k` indexed by `ULift.{u} Q.AdmPath`. -/
noncomputable def algBasis (Q : QuadMonomialQuiver V E)
    (k : Type u) [Field k] : Module.Basis (ULift.{u} Q.AdmPath) k (Q.Alg k) :=
  Finsupp.basisSingleOne

/-- Finite-dimensionality of `Q.Alg k` whenever `Q.AdmPath` is finite. -/
instance instModuleFiniteAlg (Q : QuadMonomialQuiver V E) [Finite Q.AdmPath]
    (k : Type u) [Field k] : Module.Finite k (Q.Alg k) :=
  Module.Finite.of_basis (algBasis Q k)

private theorem isArtinianRing_of_finite_algebra (k A : Type u) [Field k] [Ring A]
    [Algebra k A] [Module.Finite k A] : IsArtinianRing A :=
  isArtinian_of_tower k inferInstance

/-- Exact vector-space dimension of `Q.Alg k`: `finrank_k (Q.Alg k) = Nat.card Q.AdmPath`. -/
theorem finrank_alg (Q : QuadMonomialQuiver V E) [Finite Q.AdmPath]
    (k : Type u) [Field k] :
    Module.finrank k (Q.Alg k) = Nat.card Q.AdmPath := by
  have _ : Fintype Q.AdmPath := Fintype.ofFinite Q.AdmPath
  rw [Module.finrank_eq_card_basis (algBasis Q k), Fintype.card_ulift, Nat.card_eq_fintype_card]

private theorem mul_single_eq (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] (p q : ULift.{u} Q.AdmPath) (a b : k) :
    (Finsupp.single p a : Q.Alg k) * Finsupp.single q b =
      (a * b) • basisMul Q k p.down q.down :=
  algMulLin_single Q k p.down q.down a b

/-- Reversal-induced `k`-algebra isomorphism `(Q.Alg k)ᵐᵒᵖ ≃ₐ[k] Q.opp.Alg k` (private proof
helper). -/
private noncomputable def oppAlgEquiv (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : (Q.Alg k)ᵐᵒᵖ ≃ₐ[k] Q.opp.Alg k :=
  let lin : Q.Alg k ≃ₗ[k] Q.opp.Alg k :=
    Finsupp.domLCongr (Equiv.ulift.trans ((AdmPath.revEquiv Q).trans Equiv.ulift.symm))
  let elin : (Q.Alg k)ᵐᵒᵖ ≃ₗ[k] Q.opp.Alg k :=
    (MulOpposite.opLinearEquiv k).symm.trans lin
  AlgEquiv.ofLinearEquiv elin
    (by
      change lin (algOne Q k) = algOne Q.opp k
      simp only [algOne, map_sum, lin, Finsupp.domLCongr_single]
      refine Finset.sum_congr rfl fun v _ => rfl)
    (fun x y => by
      have hmul : ∀ a b : Q.Alg k, lin (b * a) = lin a * lin b := by
        intro a b
        let L : Q.Alg k →ₗ[k] Q.Alg k →ₗ[k] Q.opp.Alg k :=
          { toFun := fun u =>
              { toFun := fun w => lin (w * u)
                map_add' := fun w₁ w₂ => by simp [add_mul]
                map_smul' := fun r w => by rw [smul_mul_assoc, map_smul]; rfl }
            map_add' := fun u₁ u₂ => LinearMap.ext fun w => by simp [mul_add]
            map_smul' := fun r u => LinearMap.ext fun w => by
              change lin (w * (r • u)) = r • lin (w * u)
              rw [mul_smul_comm, map_smul] }
        let R : Q.Alg k →ₗ[k] Q.Alg k →ₗ[k] Q.opp.Alg k :=
          { toFun := fun u =>
              { toFun := fun w => lin u * lin w
                map_add' := fun w₁ w₂ => by simp [mul_add]
                map_smul' := fun r w => by simp }
            map_add' := fun u₁ u₂ => LinearMap.ext fun w => by simp [add_mul]
            map_smul' := fun r u => LinearMap.ext fun w => by simp }
        have hLR : L = R := by
          classical
          apply Finsupp.lhom_ext'; intro ⟨p⟩; apply LinearMap.ext_ring
          apply Finsupp.lhom_ext'; intro ⟨q⟩; apply LinearMap.ext_ring
          have hiff : pathCanMul q p ↔ pathCanMul (Q := Q.opp) p.rev q.rev := by
            constructor
            · rintro ⟨hs, hbd⟩
              refine ⟨by rw [AdmPath.rev_target]; exact hs.symm, fun u hu w hw => ?_⟩
              change u ∈ p.arrows.reverse.getLast? at hu
              change w ∈ q.arrows.reverse.head? at hw
              rw [List.getLast?_reverse] at hu
              rw [List.head?_reverse] at hw
              exact hbd w hw u hu
            · rintro ⟨hs, hbd⟩
              rw [AdmPath.rev_target] at hs
              refine ⟨hs.symm, fun w hw u hu => ?_⟩
              refine hbd u ?_ w ?_
              · change u ∈ p.arrows.reverse.getLast?; rwa [List.getLast?_reverse]
              · change w ∈ q.arrows.reverse.head?; rwa [List.head?_reverse]
          by_cases hqp : pathCanMul q p
          · have hpr : pathCanMul (Q := Q.opp) p.rev q.rev := hiff.mp hqp
            have hcat : (pathConcat q p hqp).rev = pathConcat p.rev q.rev hpr :=
              AdmPath.ext (pathConcat_target q p hqp) List.reverse_append
            have hlin1 : ∀ r : Q.AdmPath,
                lin (Finsupp.single (ULift.up r) 1) = Finsupp.single (ULift.up r.rev) 1 :=
              fun _ => Finsupp.domLCongr_single _ _ _
            have hgoal : lin ((Finsupp.single (ULift.up q) 1 : Q.Alg k) *
                  Finsupp.single (ULift.up p) 1) =
                lin (Finsupp.single (ULift.up p) 1) * lin (Finsupp.single (ULift.up q) 1) := by
              rw [hlin1 p, hlin1 q, mul_single_eq, mul_single_eq, one_mul, one_smul, one_smul,
                basisMul_pos Q k hqp, basisMul_pos Q.opp k hpr, hlin1, hcat]
            exact hgoal
          · have hpr : ¬ pathCanMul (Q := Q.opp) p.rev q.rev := fun h => hqp (hiff.mpr h)
            have hlin1 : ∀ r : Q.AdmPath,
                lin (Finsupp.single (ULift.up r) 1) = Finsupp.single (ULift.up r.rev) 1 :=
              fun _ => Finsupp.domLCongr_single _ _ _
            have hgoal : lin ((Finsupp.single (ULift.up q) 1 : Q.Alg k) *
                  Finsupp.single (ULift.up p) 1) =
                lin (Finsupp.single (ULift.up p) 1) * lin (Finsupp.single (ULift.up q) 1) := by
              rw [hlin1 p, hlin1 q, mul_single_eq, mul_single_eq, one_mul, one_smul, one_smul,
                basisMul_neg Q k hqp, basisMul_neg Q.opp k hpr, map_zero]
            exact hgoal
        exact congr_arg (fun F => F a b) hLR
      exact hmul x.unop y.unop)

private noncomputable def moduleCatEquivOfRingEquiv {A B : Type u} [Ring A] [Ring B]
    (e : A ≃+* B) : ModuleCat.{u} A ≌ ModuleCat.{u} B :=
  let F : ModuleCat.{u} A ⥤ ModuleCat.{u} B := ModuleCat.restrictScalars e.symm.toRingHom
  let G : ModuleCat.{u} B ⥤ ModuleCat.{u} A := ModuleCat.restrictScalars e.toRingHom
  let hFG : F ⋙ G ≅ 𝟭 (ModuleCat.{u} A) :=
    (NatIso.ofComponents
      (fun M => ModuleCat.restrictScalarsComp'App e.toRingHom e.symm.toRingHom (RingHom.id A)
        (RingHom.ext fun x => (e.symm_apply_apply x).symm) M)
      (fun _ => rfl)).symm ≪≫ ModuleCat.restrictScalarsId' (RingHom.id A) rfl
  let hGF : G ⋙ F ≅ 𝟭 (ModuleCat.{u} B) :=
    (NatIso.ofComponents
      (fun N => ModuleCat.restrictScalarsComp'App e.symm.toRingHom e.toRingHom (RingHom.id B)
        (RingHom.ext fun x => (e.apply_symm_apply x).symm) N)
      (fun _ => rfl)).symm ≪≫ ModuleCat.restrictScalarsId' (RingHom.id B) rfl
  CategoryTheory.Equivalence.mk F G hFG.symm hGF

private theorem equivalence_hasPDLT_iff {A B : Type u} [Ring A] [Ring B]
    (eqv : ModuleCat.{u} A ≌ ModuleCat.{u} B) (M : ModuleCat.{u} A) :
    ∀ d : ℕ, HasProjectiveDimensionLT (eqv.functor.obj M) d ↔ HasProjectiveDimensionLT M d
  | 0 => by
    simp only [hasProjectiveDimensionLT_zero_iff_isZero]
    exact ⟨fun h => Limits.IsZero.of_iso (eqv.inverse.map_isZero h) (eqv.unitIso.app M),
      fun h => eqv.functor.map_isZero h⟩
  | 1 => by
    simp only [← projective_iff_hasProjectiveDimensionLT_one]
    exact ⟨fun h => Projective.of_iso (eqv.unitIso.app M).symm
        (eqv.inverse.projective_obj_of_projective h),
      fun h => eqv.functor.projective_obj_of_projective h⟩
  | d + 2 => by
    let P : Type u := M →₀ A
    let π : P →ₗ[A] M := Finsupp.linearCombination A id
    have hπ : Function.Surjective π := fun m =>
      ⟨Finsupp.single m 1, by rw [Finsupp.linearCombination_single, id_eq, one_smul]⟩
    let K : Type u := LinearMap.ker π
    let _ : AddCommGroup K := (LinearMap.ker π).toAddSubgroup.toAddCommGroup
    let _ : Module A K := Submodule.module (LinearMap.ker π)
    have hS := shortExact_of_linearMap (X := K) (Y := P) (LinearMap.ker π).subtype π
      Subtype.val_injective hπ (fun x => x.2) (fun y hy => ⟨⟨y, hy⟩, rfl⟩)
    have hP : Projective (ModuleCat.of A P) := (IsProjective.iff_projective _).mp inferInstance
    have hSF := hS.map_of_exact eqv.functor
    have hPF := eqv.functor.projective_obj_of_projective hP
    have h1 := hSF.hasProjectiveDimensionLT_X₃_iff d hPF
    have h2 := hS.hasProjectiveDimensionLT_X₃_iff d hP
    exact h1.trans ((equivalence_hasPDLT_iff eqv (ModuleCat.of A K) (d + 1)).trans h2.symm)

private theorem equivalence_simple {A B : Type u} [Ring A] [Ring B]
    (eqv : ModuleCat.{u} A ≌ ModuleCat.{u} B) (M : ModuleCat.{u} A) (hM : Simple M) :
    Simple (eqv.functor.obj M) :=
  { mono_isIso_iff_nonzero := fun {Y} f _ =>
      ⟨fun _ hf0 => Simple.not_isZero M (Limits.IsZero.of_iso
          (eqv.inverse.map_isZero ((Limits.IsZero.iff_id_eq_zero _).mpr
            (by have h1 := IsIso.inv_hom_id f; rw [← h1]; simp [hf0]))) (eqv.unitIso.app M)),
        fun hf0 => by
          let g : eqv.inverse.obj Y ⟶ M := eqv.inverse.map f ≫ (eqv.unitIso.app M).inv
          have hgne : g ≠ 0 := fun hg0 => hf0 (by
            have h1 : eqv.inverse.map f = 0 := by
              simpa [g] using hg0 =≫ (eqv.unitIso.app M).hom
            exact eqv.inverse.map_injective (h1.trans (eqv.inverse.map_zero _ _).symm))
          have _ : IsIso g := isIso_of_mono_of_nonzero hgne
          have _ : IsIso (eqv.inverse.map f) := by
            have heq : eqv.inverse.map f = g ≫ (eqv.unitIso.app M).hom := by simp [g]
            rw [heq]; infer_instance
          have _ : IsIso (eqv.functor.map (eqv.inverse.map f)) := inferInstance
          have hfeq : f = (eqv.counitIso.app Y).inv ≫
              eqv.functor.map (eqv.inverse.map f) ≫ (eqv.counitIso.app _).hom := by
            simp
          rw [hfeq]; infer_instance⟩ }

private theorem globalDimension_eq_of_ringEquiv {A B : Type u} [Ring A] [Ring B]
    (e : A ≃+* B) : globalDimension A = globalDimension B := by
  let eqv := moduleCatEquivOfRingEquiv e
  have hpd : ∀ M : ModuleCat.{u} A,
      projectiveDimension (eqv.functor.obj M) = projectiveDimension M := fun M => by
    simp only [projectiveDimension, equivalence_hasPDLT_iff eqv M]
  refine le_antisymm (iSup_le fun M => ?_) (iSup_le fun N => ?_)
  · rw [← hpd M]; exact projectiveDimension_le_globalDimension _
  · have hiso : projectiveDimension (eqv.functor.obj (eqv.inverse.obj N)) =
        projectiveDimension N := projectiveDimension_eq_of_iso (eqv.counitIso.app N)
    rw [← hiso, hpd (eqv.inverse.obj N)]
    exact projectiveDimension_le_globalDimension _

private theorem simple_family_of_ringEquiv {A B : Type u} [Ring A] [Ring B]
    (e : A ≃+* B) {t : ℕ} {S : Fin t → ModuleCat.{u} B} {p : Fin t → ℕ}
    (hS : IsCompleteSimpleFamily S) (hp : IsSimplePDTuple S p) :
    ∃ S' : Fin t → ModuleCat.{u} A, IsCompleteSimpleFamily S' ∧ IsSimplePDTuple S' p := by
  let eqv := (moduleCatEquivOfRingEquiv e).symm
  refine ⟨fun i => eqv.functor.obj (S i),
    ⟨fun i => equivalence_simple eqv (S i) (hS.1 i),
      fun i j hij => ⟨fun iso => (hS.2.1 i j hij).false
        ((eqv.unitIso.app (S i)) ≪≫ eqv.inverse.mapIso iso ≪≫ (eqv.unitIso.app (S j)).symm)⟩,
      fun M hM => by
        obtain ⟨i, ⟨iso⟩⟩ := hS.2.2 _ (equivalence_simple eqv.symm M hM)
        exact ⟨i, ⟨(eqv.counitIso.app M).symm ≪≫ eqv.functor.mapIso iso⟩⟩⟩,
    fun i => by
      rw [← hp i]
      simp only [projectiveDimension, equivalence_hasPDLT_iff eqv (S i)]⟩

/-! #### Semisimple quotient, split-basicness, connectedness, and simple modules of `Q.Alg k` -/

private noncomputable def augAlgHom (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : Q.Alg k →ₐ[k] (V → k) :=
  let lin : Q.Alg k →ₗ[k] (V → k) :=
    { toFun := fun x v => x (ULift.up (Q.idPath v))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  AlgHom.ofLinearMap lin
    (funext fun v => by
      classical
      change (algOne Q k) (ULift.up (Q.idPath v)) = 1
      rw [algOne, Finsupp.finsetSum_apply, Finset.sum_eq_single v]
      · simp
      · intro u _ huv
        simp only [Finsupp.single_apply, ULift.up.injEq]
        exact if_neg fun h => huv (congr_arg AdmPath.start h)
      · intro hv; exact absurd (Finset.mem_univ v) hv)
    (fun x y => by
      let L : Q.Alg k →ₗ[k] Q.Alg k →ₗ[k] (V → k) :=
        { toFun := fun a =>
            { toFun := fun b => lin (a * b)
              map_add' := fun _ _ => by simp [mul_add]
              map_smul' := fun r b => by
                change lin (a * (r • b)) = r • lin (a * b)
                rw [mul_smul_comm, map_smul] }
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_mul]
          map_smul' := fun r a => LinearMap.ext fun b => by
            change lin ((r • a) * b) = r • lin (a * b)
            rw [smul_mul_assoc, map_smul] }
      let R : Q.Alg k →ₗ[k] Q.Alg k →ₗ[k] (V → k) :=
        { toFun := fun a =>
            { toFun := fun b => lin a * lin b
              map_add' := fun _ _ => by simp [mul_add]
              map_smul' := fun r b => funext fun v => by simp [mul_left_comm] }
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_mul]
          map_smul' := fun r a => LinearMap.ext fun b => funext fun v => by
            change (r * lin a v) * lin b v = r * (lin a v * lin b v)
            ring }
      have hLR : L = R := by
        classical
        apply Finsupp.lhom_ext'; intro ⟨p⟩; apply LinearMap.ext_ring
        apply Finsupp.lhom_ext'; intro ⟨q⟩; apply LinearMap.ext_ring
        ext v
        let sp : Q.Alg k := Finsupp.single (ULift.up p) 1
        let sq : Q.Alg k := Finsupp.single (ULift.up q) 1
        let prod : Q.Alg k := sp * sq
        change prod (ULift.up (Q.idPath v)) =
          sp (ULift.up (Q.idPath v)) * sq (ULift.up (Q.idPath v))
        dsimp only [prod, sp, sq]
        simp only [mul_single_eq, one_mul, one_smul, Finsupp.single_apply, ULift.up.injEq]
        by_cases hpq : pathCanMul p q
        · simp only [basisMul, hpq, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
          by_cases hcat : pathConcat p q hpq = Q.idPath v
          · have hnil : p.arrows ++ q.arrows = [] := congr_arg AdmPath.arrows hcat
            have hpn : p.arrows = [] := (List.append_eq_nil_iff.mp hnil).1
            have hqn : q.arrows = [] := (List.append_eq_nil_iff.mp hnil).2
            have hqv : q.start = v := congr_arg AdmPath.start hcat
            have hpv : p.start = v := by
              have h1 := hpq.1
              simp only [AdmPath.target, hqn] at h1
              exact h1.trans hqv
            have hpe : p = Q.idPath v := AdmPath.ext hpv hpn
            have hqe : q = Q.idPath v := AdmPath.ext hqv hqn
            rw [if_pos hcat]; simp [hpe, hqe]
          · rw [if_neg hcat]
            by_cases hpe : p = Q.idPath v
            · by_cases hqe : q = Q.idPath v
              · exact absurd (AdmPath.ext (by simp [pathConcat, hqe, idPath])
                  (by simp [pathConcat, hpe, hqe, idPath])) hcat
              · simp [hpe, hqe]
            · simp [hpe]
        · simp only [basisMul, hpq, ↓reduceDIte, Finsupp.zero_apply]
          by_cases hpe : p = Q.idPath v
          · by_cases hqe : q = Q.idPath v
            · exact absurd ⟨by simp [hpe, hqe, idPath, AdmPath.target],
                fun _ h => by simp [hpe, idPath] at h⟩ hpq
            · simp [hpe, hqe]
          · simp [hpe]
      exact congr_arg (fun F => F x y) hLR)

private theorem augAlgHom_surjective (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] : Function.Surjective (augAlgHom Q k) := fun f => by
  let _ := Classical.decEq V
  refine ⟨∑ v : V, Finsupp.single (ULift.up (Q.idPath v)) (f v), funext fun v => ?_⟩
  change (∑ u : V, Finsupp.single (ULift.up (Q.idPath u)) (f u)) (ULift.up (Q.idPath v)) = f v
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single v]
  · simp
  · intro u _ huv
    exact Finsupp.single_eq_of_ne fun h => huv (congr_arg AdmPath.start (ULift.up.inj h)).symm
  · intro hv; exact absurd (Finset.mem_univ v) hv

private def arrowLengthGe (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] (m : ℕ) : Ideal (Q.Alg k) where
  carrier := {x : Q.Alg k | ∀ p : Q.AdmPath, p.arrows.length < m → x (ULift.up p) = 0}
  add_mem' {x y} hx hy p hp := by simp [hx p hp, hy p hp]
  zero_mem' _ _ := rfl
  smul_mem' a {x} hx p hp := by
    classical
    change (a * x) (ULift.up p) = 0
    have hmul : a * x = x.sum fun r d => a.sum fun q c =>
        (c * d) • basisMul Q k q.down r.down := by
      conv_lhs => rw [← Finsupp.sum_single a, ← Finsupp.sum_single x]
      simp [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, mul_single_eq]
    rw [hmul]
    simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hqr : pathCanMul q.down r.down
    · simp only [basisMul, hqr, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
      by_cases heq : pathConcat q.down r.down hqr = p
      · have hlen : r.down.arrows.length < m := by
          have : q.down.arrows.length + r.down.arrows.length = p.arrows.length := by
            rw [← List.length_append]
            exact congr_arg (fun z : Q.AdmPath => z.arrows.length) heq
          omega
        simp [hx r.down hlen]
      · simp [heq]
    · simp [basisMul, hqr]

private theorem radIdeal_pow_le_arrowLengthGe (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] :
    ∀ m : ℕ, ((TwoSidedIdeal.ker (augAlgHom Q k)).asIdeal ^ m : Ideal (Q.Alg k)) ≤
      arrowLengthGe Q k m
  | 0 => fun _ _ _ hp => absurd hp (Nat.not_lt_zero _)
  | m + 1 => by
    have hpow_eq : ((TwoSidedIdeal.ker (augAlgHom Q k)).asIdeal ^ (m + 1) : Ideal (Q.Alg k)) =
        (TwoSidedIdeal.ker (augAlgHom Q k)).asIdeal *
          ((TwoSidedIdeal.ker (augAlgHom Q k)).asIdeal ^ m) := by
      by_cases hm0 : m = 0
      · subst hm0; rw [Submodule.pow_one, Submodule.pow_zero, Ideal.one_eq_top]
        refine le_antisymm (fun x hx => ?_)
          (Submodule.mul_le.mpr fun a ha b _ =>
            (TwoSidedIdeal.ker (augAlgHom Q k)).mul_mem_right a b ha)
        rw [← mul_one x]; exact Submodule.mul_mem_mul hx (Submodule.mem_top (x := (1 : Q.Alg k)))
      · exact Submodule.pow_succ' _ hm0
    rw [hpow_eq]
    refine Submodule.mul_le.mpr fun a ha b hb p hp => ?_
    have ha1 : ∀ q : Q.AdmPath, q.arrows.length < 1 → a (ULift.up q) = 0 := fun q hq => by
      have hnil : q.arrows = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hqe : q = Q.idPath q.start := AdmPath.ext rfl hnil
      rw [hqe]
      have h0 : augAlgHom Q k a = 0 := ha
      exact congr_fun h0 q.start
    have hbm := radIdeal_pow_le_arrowLengthGe Q k m hb
    classical
    have hmul : a * b = b.sum fun r d => a.sum fun q c =>
        (c * d) • basisMul Q k q.down r.down := by
      conv_lhs => rw [← Finsupp.sum_single a, ← Finsupp.sum_single b]
      simp [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, mul_single_eq]
    rw [hmul]
    simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hqr : pathCanMul q.down r.down
    · simp only [basisMul, hqr, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
      by_cases heq : pathConcat q.down r.down hqr = p
      · have hsum : q.down.arrows.length + r.down.arrows.length = p.arrows.length := by
          rw [← List.length_append]
          exact congr_arg (fun z : Q.AdmPath => z.arrows.length) heq
        by_cases hq0 : q.down.arrows.length < 1
        · simp [ha1 q.down hq0]
        · simp [hbm r.down (by omega)]
      · simp [heq]
    · simp [basisMul, hqr]

private theorem radIdeal_pow_eq_zero (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] {B : ℕ} (hB : Q.HasPathBound B)
    (x : Q.Alg k)
    (hx : x ∈ ((TwoSidedIdeal.ker (augAlgHom Q k)).asIdeal ^ (B + 1) : Ideal (Q.Alg k))) :
    x = 0 := by
  ext ⟨p⟩
  exact radIdeal_pow_le_arrowLengthGe Q k (B + 1) hx p (Nat.lt_succ_of_le (hB p))

/-- Every finite-dimensional quadratic-monomial algebra `Q.Alg k` on `Fin t` is split-basic. -/
theorem isSplitBasicAlgebra_alg {t : ℕ} {E : Type} (Q : QuadMonomialQuiver (Fin t) E)
    [Finite Q.AdmPath] (k : Type u) [Field k] :
    IsSplitBasicAlgebra k (Q.Alg k) t := by
  obtain ⟨B, hB⟩ := hasPathBound_of_finite (Q := Q)
  exact ⟨TwoSidedIdeal.ker (augAlgHom Q k), ⟨B + 1, radIdeal_pow_eq_zero Q k hB⟩,
    augAlgHom Q k, augAlgHom_surjective Q k,
    fun _ => Iff.symm (TwoSidedIdeal.mem_ker (augAlgHom Q k))⟩

/-- Every weakly connected finite-dimensional quadratic-monomial algebra `Q.Alg k` is connected
(has no nontrivial central idempotents). -/
theorem isConnectedRing_alg (Q : QuadMonomialQuiver V E) [Fintype V] [Finite Q.AdmPath]
    (hconn : Q.IsWeaklyConnected) (k : Type u) [Field k] :
    IsConnectedRing (Q.Alg k) := by
  obtain ⟨⟨v₀⟩, hpath⟩ := hconn
  obtain ⟨B, hB⟩ := hasPathBound_of_finite (Q := Q)
  have hnt : Nontrivial (Q.Alg k) :=
    ⟨0, 1, fun h01 => (one_ne_zero (α := k)) (by
      have := congr_fun (congr_arg (augAlgHom Q k) h01) v₀
      simpa using this.symm)⟩
  refine ⟨hnt, fun e hidem hcent => ?_⟩
  let c : V → k := augAlgHom Q k e
  have hcidem : ∀ v, c v * c v = c v := fun v => by
    have := congr_fun (map_mul (augAlgHom Q k) e e) v
    rw [hidem.eq] at this
    exact this.symm
  have hc01 : ∀ v, c v = 0 ∨ c v = 1 := fun v =>
    (mul_eq_zero.mp (show c v * (c v - 1) = 0 by
      rw [mul_sub, mul_one, hcidem v, sub_self])).imp_right sub_eq_zero.mp
  have hcedge : ∀ a : E, c (Q.src a) = c (Q.tgt a) := fun a => by
    classical
    let pa : Q.AdmPath := ⟨Q.src a, [a], .single a⟩
    let xa : Q.Alg k := Finsupp.single (ULift.up pa) 1
    have hcoeff : ∀ z : Q.Alg k,
        (z * xa) (ULift.up pa) = z (ULift.up (Q.idPath (Q.tgt a))) ∧
        (xa * z) (ULift.up pa) = z (ULift.up (Q.idPath (Q.src a))) := fun z => by
      have hL : (z * xa) (ULift.up pa) = z (ULift.up (Q.idPath (Q.tgt a))) := by
        conv_lhs => rw [← Finsupp.sum_single z]
        simp only [Finsupp.sum, Finset.sum_mul, xa, mul_single_eq, mul_one,
          Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
        by_cases hmem : ULift.up (Q.idPath (Q.tgt a)) ∈ z.support
        · rw [Finset.sum_eq_single (ULift.up (Q.idPath (Q.tgt a)))]
          · simp [basisMul_idPath_left, pa, AdmPath.target]
          · intro q _ hq
            by_cases hqm : pathCanMul q.down pa
            · simp only [basisMul, hqm, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
              rw [if_neg]
              · simp
              · intro heq
                have hlen : q.down.arrows.length = 0 := by
                  simpa [pathConcat, pa] using
                    congr_arg (fun w : Q.AdmPath => w.arrows.length) heq
                have hqn : q.down.arrows = [] := List.eq_nil_of_length_eq_zero hlen
                exact hq (congr_arg ULift.up (AdmPath.ext hqm.1 hqn))
            · simp [basisMul, hqm]
          · intro hn; exact absurd hmem hn
        · rw [Finsupp.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun q hq => ?_
          have hqne : q ≠ ULift.up (Q.idPath (Q.tgt a)) := fun h => hmem (h ▸ hq)
          by_cases hqm : pathCanMul q.down pa
          · simp only [basisMul, hqm, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
            rw [if_neg]
            · simp
            · intro heq
              have hlen : q.down.arrows.length = 0 := by
                simpa [pathConcat, pa] using
                  congr_arg (fun w : Q.AdmPath => w.arrows.length) heq
              exact hqne (congr_arg ULift.up
                (AdmPath.ext hqm.1 (List.eq_nil_of_length_eq_zero hlen)))
          · simp [basisMul, hqm]
      have hR : (xa * z) (ULift.up pa) = z (ULift.up (Q.idPath (Q.src a))) := by
        conv_lhs => rw [← Finsupp.sum_single z]
        simp only [Finsupp.sum, Finset.mul_sum, xa, mul_single_eq, one_mul,
          Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
        by_cases hmem : ULift.up (Q.idPath (Q.src a)) ∈ z.support
        · rw [Finset.sum_eq_single (ULift.up (Q.idPath (Q.src a)))]
          · simp [basisMul_idPath_right, pa]
          · intro q _ hq
            by_cases hqm : pathCanMul pa q.down
            · simp only [basisMul, hqm, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
              rw [if_neg]
              · simp
              · intro heq
                have hlen : q.down.arrows.length = 0 := by
                  simpa [pathConcat, pa] using
                    congr_arg (fun w : Q.AdmPath => w.arrows.length) heq
                have hqn : q.down.arrows = [] := List.eq_nil_of_length_eq_zero hlen
                have hqs : q.down.start = Q.src a := by
                  have h1 := hqm.1
                  simp [pa, AdmPath.target, hqn] at h1
                  exact h1.symm
                exact hq (congr_arg ULift.up (AdmPath.ext hqs hqn))
            · simp [basisMul, hqm]
          · intro hn; exact absurd hmem hn
        · rw [Finsupp.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun q hq => ?_
          have hqne : q ≠ ULift.up (Q.idPath (Q.src a)) := fun h => hmem (h ▸ hq)
          by_cases hqm : pathCanMul pa q.down
          · simp only [basisMul, hqm, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
            rw [if_neg]
            · simp
            · intro heq
              have hlen : q.down.arrows.length = 0 := by
                simpa [pathConcat, pa] using
                  congr_arg (fun w : Q.AdmPath => w.arrows.length) heq
              have hqn : q.down.arrows = [] := List.eq_nil_of_length_eq_zero hlen
              have hqs : q.down.start = Q.src a := by
                have h1 := hqm.1
                simp [pa, AdmPath.target, hqn] at h1
                exact h1.symm
              exact hqne (congr_arg ULift.up (AdmPath.ext hqs hqn))
          · simp [basisMul, hqm]
      exact ⟨hL, hR⟩
    have heq := congr_arg (fun w : Q.Alg k => w (ULift.up pa)) (hcent xa)
    rw [(hcoeff e).1, (hcoeff e).2] at heq
    exact heq.symm
  have hcconst : ∀ v, c v = c v₀ := fun v => by
    refine Relation.ReflTransGen.head_induction_on (hpath v v₀) rfl ?_
    rintro x y ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ _ ih
    · exact (hcedge a).trans ih
    · exact (hcedge a).symm.trans ih
  have hidem_pow : ∀ {r : Q.Alg k}, IsIdempotentElem r → ∀ m : ℕ, 1 ≤ m → r ^ m = r := by
    intro r hr m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ k => rw [pow_succ, ih (by omega), hr.eq]
  rcases hc01 v₀ with hc0 | hc1
  · left
    have hker : e ∈ TwoSidedIdeal.ker (augAlgHom Q k) :=
      (TwoSidedIdeal.mem_ker (augAlgHom Q k)).mpr (funext fun v => (hcconst v).trans hc0)
    have hpow : e ^ (B + 1) ∈ ((TwoSidedIdeal.ker (augAlgHom Q k)).asIdeal ^ (B + 1) : Ideal _) :=
      Ideal.pow_mem_pow hker (B + 1)
    rw [hidem_pow hidem (B + 1) (by omega)] at hpow
    exact radIdeal_pow_eq_zero Q k hB e hpow
  · right
    have h1e : IsIdempotentElem (1 - e) := hidem.one_sub
    have hker : 1 - e ∈ TwoSidedIdeal.ker (augAlgHom Q k) :=
      (TwoSidedIdeal.mem_ker (augAlgHom Q k)).mpr (funext fun v => by
        rw [map_sub, map_one, Pi.sub_apply, Pi.one_apply]
        change (1 : k) - c v = 0
        rw [hcconst v, hc1, sub_self])
    have hpow : (1 - e) ^ (B + 1) ∈
        ((TwoSidedIdeal.ker (augAlgHom Q k)).asIdeal ^ (B + 1) : Ideal _) :=
      Ideal.pow_mem_pow hker (B + 1)
    rw [hidem_pow h1e (B + 1) (by omega)] at hpow
    exact (sub_eq_zero.mp (radIdeal_pow_eq_zero Q k hB (1 - e) hpow)).symm

private structure VSimple (Q : QuadMonomialQuiver V E) (k : Type u) [Field k] (v : V) : Type u where
  val : k
private theorem VSimple.ext {Q : QuadMonomialQuiver V E} {k : Type u} [Field k] {v : V}
    {x y : VSimple Q k v} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

private instance instAddCommGroupVSimple (Q : QuadMonomialQuiver V E) (k : Type u) [Field k]
    (v : V) : AddCommGroup (VSimple Q k v) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := VSimple.ext (add_assoc _ _ _)
  zero_add _ := VSimple.ext (zero_add _)
  add_zero _ := VSimple.ext (add_zero _)
  neg_add_cancel _ := VSimple.ext (neg_add_cancel _)
  add_comm _ _ := VSimple.ext (add_comm _ _)
  sub_eq_add_neg _ _ := VSimple.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := VSimple.ext (zero_nsmul _)
  nsmul_succ _ _ := VSimple.ext (succ_nsmul _ _)
  zsmul_zero' _ := VSimple.ext (zero_zsmul _)
  zsmul_succ' _ _ := VSimple.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := VSimple.ext (SubNegMonoid.zsmul_neg' _ _)

private noncomputable instance instModuleVSimple (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] (v : V) : Module (Q.Alg k) (VSimple Q k v) where
  smul a x := ⟨augAlgHom Q k a v * x.val⟩
  one_smul x := VSimple.ext (by
    change augAlgHom Q k 1 v * x.val = x.val
    rw [map_one, Pi.one_apply, one_mul])
  mul_smul a b x := VSimple.ext (by
    change augAlgHom Q k (a * b) v * x.val = augAlgHom Q k a v * (augAlgHom Q k b v * x.val)
    rw [map_mul, Pi.mul_apply, mul_assoc])
  smul_zero a := VSimple.ext (mul_zero _)
  smul_add a x y := VSimple.ext (mul_add _ _ _)
  add_smul a b x := VSimple.ext (by
    change augAlgHom Q k (a + b) v * x.val =
      augAlgHom Q k a v * x.val + augAlgHom Q k b v * x.val
    rw [map_add, Pi.add_apply, add_mul])
  zero_smul x := VSimple.ext (by
    change augAlgHom Q k 0 v * x.val = 0
    rw [map_zero, Pi.zero_apply, zero_mul])

/-- The one-dimensional vertex simple left `Q.Alg k`-module `S_v` at vertex `v : V`. -/
private noncomputable abbrev vertexSimple (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] (v : V) : ModuleCat.{u} (Q.Alg k) :=
  ModuleCat.of (Q.Alg k) (VSimple Q k v)

/-- The canonical vertex simple family `v ↦ S_v` for a quadratic-monomial algebra `Q.Alg k` is a
complete irredundant list of simple left `Q.Alg k`-modules. -/
private theorem isCompleteSimpleFamily_vertexSimple (Q : QuadMonomialQuiver V E)
    [Fintype V] [Finite Q.AdmPath] (k : Type u) [Field k] :
    (∀ v : V, Simple (vertexSimple Q k v)) ∧
      (∀ u v : V, u ≠ v → IsEmpty (vertexSimple Q k u ≅ vertexSimple Q k v)) ∧
      (∀ M : ModuleCat.{u} (Q.Alg k), Simple M → ∃ v : V, Nonempty (M ≅ vertexSimple Q k v)) := by
  classical
  obtain ⟨B, hB⟩ := hasPathBound_of_finite (Q := Q)
  let ev : V → Q.Alg k := fun v => Finsupp.single (ULift.up (Q.idPath v)) 1
  have hev_aug : ∀ u v : V, augAlgHom Q k (ev u) v = if u = v then 1 else 0 := fun u v => by
    change (Finsupp.single (ULift.up (Q.idPath u)) (1 : k)) (ULift.up (Q.idPath v)) = _
    simp only [Finsupp.single_apply, ULift.up.injEq]
    by_cases huv : u = v
    · simp [huv]
    · rw [if_neg huv, if_neg fun h => huv (congr_arg AdmPath.start h)]
  refine ⟨fun v => ?_, fun u v huv => ⟨fun iso => ?_⟩, fun M hM => ?_⟩
  · rw [simple_iff_isSimpleModule]
    have hnt : Nontrivial (VSimple Q k v) :=
      ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congr_arg VSimple.val h)⟩
    refine mk_isSimpleModule hnt fun N => ?_
    by_cases hN : ∀ x : VSimple Q k v, x ∈ N → x = 0
    · left; exact (Submodule.eq_bot_iff N).mpr hN
    · right
      rw [eq_top_iff]
      intro y _
      have hex : ∃ x : VSimple Q k v, x ∈ N ∧ x ≠ 0 := by
        by_contra hall
        exact hN fun x hx => by_contra fun hne => hall ⟨x, hx, hne⟩
      obtain ⟨x, hxN, hx0⟩ := hex
      have hx0' : x.val ≠ 0 := fun h => hx0 (VSimple.ext h)
      obtain ⟨a, ha⟩ := augAlgHom_surjective Q k (fun w => if w = v then y.val * x.val⁻¹ else 0)
      have hax : a • x = y := VSimple.ext (by
        change augAlgHom Q k a v * x.val = y.val
        rw [congr_fun ha v, if_pos rfl, inv_mul_cancel_right₀ hx0'])
      exact hax ▸ N.smul_mem a hxN
  · let f := iso.hom.hom
    let oneU : VSimple Q k u := ⟨1⟩
    have h1 : f oneU = f (ev u • oneU) := by
      congr 1; exact VSimple.ext (by change (1 : k) = augAlgHom Q k (ev u) u * 1; simp [hev_aug])
    rw [map_smul] at h1
    have h2 : ev u • f oneU = 0 :=
      VSimple.ext (by change augAlgHom Q k (ev u) v * (f oneU).val = 0; simp [hev_aug, huv])
    rw [h2] at h1
    have hinj : Function.Injective f := (ModuleCat.mono_iff_injective iso.hom).mp inferInstance
    exact one_ne_zero (congr_arg VSimple.val (hinj (h1.trans (map_zero f).symm)))
  · have hMs : IsSimpleModule (Q.Alg k) M := (simple_iff_isSimpleModule' M).mp hM
    have _ : Nontrivial M := hMs.nontrivial
    let I : Ideal (Q.Alg k) := (TwoSidedIdeal.ker (augAlgHom Q k)).asIdeal
    have hIM : ∀ a ∈ I, ∀ m : M, a • m = 0 := by
      intro a ha m
      let N : Submodule (Q.Alg k) M := I • (⊤ : Submodule (Q.Alg k) M)
      have hNne : N ≠ ⊤ := fun htop => by
        have hpow : ∀ r : ℕ, (I ^ r : Ideal (Q.Alg k)) • (⊤ : Submodule (Q.Alg k) M) = ⊤ :=
          fun r => by
            induction r with
            | zero =>
              rw [Submodule.pow_zero, Ideal.one_eq_top]
              exact top_unique fun x _ => by
                rw [← one_smul (Q.Alg k) x]; exact Submodule.smul_mem_smul trivial trivial
            | succ r ih =>
              rw [Submodule.pow_succ, Submodule.mul_smul]
              change (I ^ r) • N = ⊤; rw [htop, ih]
        have hB1 := hpow (B + 1)
        have hbot : (I ^ (B + 1) : Ideal (Q.Alg k)) • (⊤ : Submodule (Q.Alg k) M) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro z hz
          refine Submodule.smul_induction_on hz
            (fun r hr y _ => by rw [radIdeal_pow_eq_zero Q k hB r hr, zero_smul])
            (fun _ _ h1 h2 => by simp [h1, h2])
        rw [hbot] at hB1
        obtain ⟨y, hy⟩ := exists_ne (0 : M)
        exact hy ((Submodule.mem_bot _).mp (hB1.symm ▸ Submodule.mem_top))
      have hNbot : N = ⊥ := (hMs.eq_bot_or_eq_top N).resolve_right hNne
      have : a • m ∈ N := Submodule.smul_mem_smul ha Submodule.mem_top
      rwa [hNbot, Submodule.mem_bot] at this
    obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
    have hexv : ∃ v : V, ev v • m₀ ≠ 0 := by
      by_contra hall
      have hsum : (∑ v : V, ev v) • m₀ = 0 := by
        rw [Finset.sum_smul]
        exact Finset.sum_eq_zero fun v _ => by_contra fun h => hall ⟨v, h⟩
      have hone : (∑ v : V, ev v) = (1 : Q.Alg k) := rfl
      rw [hone, one_smul] at hsum
      exact hm₀ hsum
    obtain ⟨v, hv⟩ := hexv
    let x₀ : M := ev v • m₀
    have hact_x₀ : ∀ a : Q.Alg k, a • x₀ = algebraMap k (Q.Alg k) (augAlgHom Q k a v) • x₀ := by
      intro a
      have hmem : (a - algebraMap k (Q.Alg k) (augAlgHom Q k a v)) * ev v ∈ I := by
        change augAlgHom Q k ((a - algebraMap k (Q.Alg k) (augAlgHom Q k a v)) * ev v) = 0
        ext w
        rw [map_mul, map_sub, AlgHom.commutes, Pi.mul_apply, Pi.sub_apply, Pi.zero_apply,
          Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
          hev_aug]
        by_cases hvw : v = w
        · subst hvw; simp
        · simp [hvw]
      have h0 : ((a - algebraMap k (Q.Alg k) (augAlgHom Q k a v)) * ev v) • m₀ = 0 :=
        hIM _ hmem m₀
      rw [mul_smul, sub_smul] at h0
      exact sub_eq_zero.mp h0
    let g : VSimple Q k v →ₗ[Q.Alg k] M :=
      { toFun := fun c => algebraMap k (Q.Alg k) c.val • x₀
        map_add' := fun c₁ c₂ => by
          change algebraMap k (Q.Alg k) (c₁.val + c₂.val) • x₀ = _
          rw [map_add, add_smul]
        map_smul' := fun a c => by
          change algebraMap k (Q.Alg k) (augAlgHom Q k a v * c.val) • x₀ =
            a • (algebraMap k (Q.Alg k) c.val • x₀)
          symm
          rw [← mul_smul, ← Algebra.commutes c.val a, mul_smul, hact_x₀, ← mul_smul,
            ← map_mul, mul_comm] }
    have hgne : g ⟨1⟩ ≠ 0 := by simpa [g, map_one, one_smul] using hv
    have hginj : Function.Injective g := fun c₁ c₂ hc => by
      by_contra hne
      have hd : c₁.val - c₂.val ≠ 0 := sub_ne_zero.mpr fun h => hne (VSimple.ext h)
      have h0 : g (c₁ - c₂) = 0 := by rw [map_sub, hc, sub_self]
      have h1 : algebraMap k (Q.Alg k) (c₁.val - c₂.val)⁻¹ • g (c₁ - c₂) = 0 := by
        rw [h0, smul_zero]
      change algebraMap k (Q.Alg k) (c₁.val - c₂.val)⁻¹ •
        (algebraMap k (Q.Alg k) (c₁.val - c₂.val) • x₀) = 0 at h1
      rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hd, map_one, one_smul] at h1
      exact hv h1
    have hgsurj : Function.Surjective g := by
      have hrange : LinearMap.range g = ⊤ :=
        (hMs.eq_bot_or_eq_top _).resolve_left fun hb => hgne (by
          have hm : g ⟨1⟩ ∈ LinearMap.range g := ⟨⟨1⟩, rfl⟩
          rw [hb, Submodule.mem_bot] at hm; exact hm)
      exact LinearMap.range_eq_top.mp hrange
    exact ⟨v, ⟨(LinearEquiv.ofBijective g ⟨hginj, hgsurj⟩).symm.toModuleIso⟩⟩

/-! #### Projective and arrow modules and the master quadratic-monomial PD theorem -/

private def projSubmodule (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] (v : V) : Submodule (Q.Alg k) (Q.Alg k) where
  carrier := {x : Q.Alg k | ∀ p : Q.AdmPath, p.start ≠ v → x (ULift.up p) = 0}
  add_mem' {x y} hx hy p hp := by simp [hx p hp, hy p hp]
  zero_mem' _ _ := rfl
  smul_mem' a {x} hx p hp := by
    classical
    change (a * x) (ULift.up p) = 0
    conv_lhs => rw [← Finsupp.sum_single a, ← Finsupp.sum_single x]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, mul_single_eq,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hqr : pathCanMul q.down r.down
    · simp only [basisMul, hqr, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
      by_cases heq : pathConcat q.down r.down hqr = p
      · have hrs : r.down.start ≠ v := fun hs => hp (heq ▸ hs)
        simp [hx r.down hrs]
      · simp [heq]
    · simp [basisMul, hqr]

private theorem projective_projSubmodule (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] (v : V) :
    Projective (ModuleCat.of (Q.Alg k) (projSubmodule Q k v)) := by
  classical
  let ev : Q.Alg k := Finsupp.single (ULift.up (Q.idPath v)) 1
  have hmem : ∀ x : Q.Alg k, x * ev ∈ projSubmodule Q k v := fun x p hp => by
    conv_lhs => rw [← Finsupp.sum_single x]
    simp only [Finsupp.sum, Finset.sum_mul, ev, mul_single_eq, mul_one,
      basisMul_idPath_right, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hqv : q.down.start = v
    · simp only [hqv, ↓reduceIte, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      exact if_neg fun h => hp (by cases ULift.up.inj h; exact hqv)
    · simp [hqv]
  have hid : ∀ x : projSubmodule Q k v, (x : Q.Alg k) * ev = x := fun ⟨x, hx⟩ => by
    change x * ev = x
    conv_lhs => rw [← Finsupp.sum_single x]
    conv_rhs => rw [← Finsupp.sum_single x]
    simp only [Finsupp.sum, Finset.sum_mul, ev, mul_single_eq, mul_one, basisMul_idPath_right]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqv : q.down.start = v :=
      by_contra fun hne => Finsupp.mem_support_iff.mp hq (hx q.down hne)
    simp [hqv]
  let rMap : Q.Alg k →ₗ[Q.Alg k] projSubmodule Q k v :=
    { toFun := fun x => ⟨x * ev, hmem x⟩
      map_add' := fun x y => Subtype.ext (add_mul x y ev)
      map_smul' := fun a x => Subtype.ext (mul_assoc a x ev) }
  have hproj : Module.Projective (Q.Alg k) (projSubmodule Q k v) :=
    Module.Projective.of_split (projSubmodule Q k v).subtype rMap
      (LinearMap.ext fun x => Subtype.ext (hid x))
  exact (IsProjective.iff_projective _).mp hproj

private def arrowSubmodule (Q : QuadMonomialQuiver V E) [Fintype V]
    (k : Type u) [Field k] (a : E) : Submodule (Q.Alg k) (Q.Alg k) where
  carrier := {x : Q.Alg k | ∀ p : Q.AdmPath, p.arrows.getLast? ≠ some a → x (ULift.up p) = 0}
  add_mem' {x y} hx hy p hp := by simp [hx p hp, hy p hp]
  zero_mem' _ _ := rfl
  smul_mem' r {x} hx p hp := by
    classical
    change (r * x) (ULift.up p) = 0
    conv_lhs => rw [← Finsupp.sum_single r, ← Finsupp.sum_single x]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, mul_single_eq,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hqw : pathCanMul q.down w.down
    · simp only [basisMul, hqw, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
      by_cases heq : pathConcat q.down w.down hqw = p
      · have hwl : w.down.arrows.getLast? ≠ some a := fun ha => hp (by
          rw [← heq]
          change (q.down.arrows ++ w.down.arrows).getLast? = some a
          have hwne : w.down.arrows ≠ [] := fun hn => by simp [hn] at ha
          rw [List.getLast?_append_of_ne_nil _ hwne]
          exact ha)
        simp [hx w.down hwl]
      · simp [heq]
    · simp [basisMul, hqw]

private theorem shortExact_vertex (Q : QuadMonomialQuiver V E) [Fintype V] [Finite E]
    (k : Type u) [Field k] (v : V) :
    ∃ (ι : (∀ a : {e : E // Q.src e = v}, arrowSubmodule Q k a.1) →ₗ[Q.Alg k]
          projSubmodule Q k v)
      (π : projSubmodule Q k v →ₗ[Q.Alg k] vertexSimple Q k v)
      (hcomp : ModuleCat.ofHom ι ≫ ModuleCat.ofHom π = 0),
      (ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom π) hcomp).ShortExact := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  have hsub : ∀ (a : {e : E // Q.src e = v}),
      arrowSubmodule Q k a.1 ≤ projSubmodule Q k v := fun a x hx p hp =>
    hx p fun hlast => hp ((isAdm_start_eq_last_src p.adm hlast).trans a.2)
  let ι : (∀ a : {e : E // Q.src e = v}, arrowSubmodule Q k a.1) →ₗ[Q.Alg k]
      projSubmodule Q k v :=
    { toFun := fun f => ⟨∑ a : {e : E // Q.src e = v}, (f a : Q.Alg k),
        Submodule.sum_mem _ fun a _ => hsub a (f a).2⟩
      map_add' := fun f g => Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' := fun r f => Subtype.ext (by simp [Finset.mul_sum]) }
  let π : projSubmodule Q k v →ₗ[Q.Alg k] VSimple Q k v :=
    { toFun := fun x => ⟨augAlgHom Q k (x : Q.Alg k) v⟩
      map_add' := fun x y => VSimple.ext (by
        change augAlgHom Q k (x.1 + y.1) v = augAlgHom Q k x.1 v + augAlgHom Q k y.1 v
        rw [map_add, Pi.add_apply])
      map_smul' := fun r x => VSimple.ext (by
        change augAlgHom Q k (r * x.1) v = augAlgHom Q k r v * augAlgHom Q k x.1 v
        rw [map_mul, Pi.mul_apply]) }
  have hι : Function.Injective ι := fun f g hfg => by
    ext a ⟨p⟩
    by_cases hpa : p.arrows.getLast? = some a.1
    · have hval := congr_arg (fun z : projSubmodule Q k v => z.1 (ULift.up p)) hfg
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply] at hval
      rw [Finset.sum_eq_single a, Finset.sum_eq_single a] at hval
      · exact hval
      · intro b _ hba
        exact (g b).2 p fun h => hba (Subtype.ext (Option.some.inj (h.symm.trans hpa)))
      · intro h; exact absurd (Finset.mem_univ a) h
      · intro b _ hba
        exact (f b).2 p fun h => hba (Subtype.ext (Option.some.inj (h.symm.trans hpa)))
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [(f a).2 p hpa, (g a).2 p hpa]
  have hπ : Function.Surjective π := fun c =>
    ⟨⟨Finsupp.single (ULift.up (Q.idPath v)) c.val, fun p hp => by
      simp only [Finsupp.single_apply, ULift.up.injEq]
      exact if_neg fun h => hp (by rw [← h]; rfl)⟩, VSimple.ext (by
      change (Finsupp.single (ULift.up (Q.idPath v)) c.val) (ULift.up (Q.idPath v)) = c.val
      simp)⟩
  have hfg : ∀ f, π (ι f) = 0 := fun f => VSimple.ext (by
    change (∑ a : {e : E // Q.src e = v}, (f a).1) (ULift.up (Q.idPath v)) = 0
    simp only [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun a _ => (f a).2 (Q.idPath v) (by simp [idPath]))
  have hex : ∀ y : projSubmodule Q k v, π y = 0 → ∃ f, ι f = y := fun ⟨y, hy⟩ hy0 => by
    let proj : ∀ a : {e : E // Q.src e = v}, Q.Alg k := fun a =>
      y.sum fun q c => if q.down.arrows.getLast? = some a.1 then Finsupp.single q c else 0
    have hpmem : ∀ a, proj a ∈ arrowSubmodule Q k a.1 := fun a p hp => by
      simp only [proj, Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      split_ifs with hq
      · simp only [Finsupp.single_apply]
        exact if_neg fun heq => hp (by cases ULift.up.inj heq; exact hq)
      · rfl
    refine ⟨fun a => ⟨proj a, hpmem a⟩, Subtype.ext ?_⟩
    ext ⟨p⟩
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply]
    by_cases hps : p.start = v
    · cases hlast : p.arrows.getLast? with
      | none =>
        have hpn : p.arrows = [] := List.getLast?_eq_none_iff.mp hlast
        have hpe : p = Q.idPath v := AdmPath.ext hps hpn
        subst hpe
        have hy0' : y (ULift.up (Q.idPath v)) = 0 := congr_arg VSimple.val hy0
        rw [hy0']
        refine Finset.sum_eq_zero fun a _ => hpmem a (Q.idPath v) (by simp [idPath])
      | some e =>
        have hev : Q.src e = v := (isAdm_start_eq_last_src p.adm hlast).symm.trans hps
        let a : {e : E // Q.src e = v} := ⟨e, hev⟩
        rw [Finset.sum_eq_single a]
        · simp only [proj, Finsupp.sum, Finsupp.finsetSum_apply]
          by_cases hmem : ULift.up p ∈ y.support
          · rw [Finset.sum_eq_single (ULift.up p)]
            · simp [hlast, a]
            · intro q _ hqp; split_ifs <;> simp [Ne.symm hqp]
            · intro h; exact absurd hmem h
          · rw [Finsupp.notMem_support_iff.mp hmem]
            refine Finset.sum_eq_zero fun q hq => ?_
            have hne : ULift.up p ≠ q := fun h => hmem (h ▸ hq)
            split_ifs <;> simp [hne]
        · intro b _ hba
          exact hpmem b p (by rw [hlast]; intro h; exact hba (Subtype.ext (Option.some.inj h).symm))
        · intro h; exact absurd (Finset.mem_univ a) h
    · rw [hy p hps]
      exact Finset.sum_eq_zero fun a _ => hsub a (hpmem a) p hps
  exact ⟨ι, π, ModuleCat.hom_ext (LinearMap.ext hfg), shortExact_of_linearMap ι π hι hπ hfg hex⟩

private def arrowPath (Q : QuadMonomialQuiver V E) (a : E) : Q.AdmPath :=
  ⟨Q.src a, [a], .single a⟩

private theorem shortExact_arrow (Q : QuadMonomialQuiver V E) [Fintype V] [Finite E]
    (k : Type u) [Field k] (a : E) :
    ∃ (ι : (∀ b : {e : E // Q.zeroRel e a}, arrowSubmodule Q k b.1) →ₗ[Q.Alg k]
          projSubmodule Q k (Q.tgt a))
      (π : projSubmodule Q k (Q.tgt a) →ₗ[Q.Alg k] arrowSubmodule Q k a)
      (hcomp : ModuleCat.ofHom ι ≫ ModuleCat.ofHom π = 0),
      (ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom π) hcomp).ShortExact ∧
      (∀ w, (π w).1 = w.1 * Finsupp.single (ULift.up (Q.arrowPath a)) 1) := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  have hsub : ∀ b : {e : E // Q.zeroRel e a},
      arrowSubmodule Q k b.1 ≤ projSubmodule Q k (Q.tgt a) := fun b x hx p hp =>
    hx p fun hlast =>
      hp ((isAdm_start_eq_last_src p.adm hlast).trans (Q.zeroRel_composable b.2))
  let ι : (∀ b : {e : E // Q.zeroRel e a}, arrowSubmodule Q k b.1) →ₗ[Q.Alg k]
      projSubmodule Q k (Q.tgt a) :=
    { toFun := fun f => ⟨∑ b : {e : E // Q.zeroRel e a}, (f b : Q.Alg k),
        Submodule.sum_mem _ fun b _ => hsub b (f b).2⟩
      map_add' := fun _ _ => Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' := fun _ _ => Subtype.ext (by simp [Finset.mul_sum]) }
  let xa : Q.Alg k := Finsupp.single (ULift.up (Q.arrowPath a)) 1
  have hrmul : ∀ y : Q.Alg k, y * xa ∈ arrowSubmodule Q k a := fun y p hp => by
    conv_lhs => rw [← Finsupp.sum_single y]
    simp only [Finsupp.sum, Finset.sum_mul, xa, mul_single_eq, mul_one,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hqm : pathCanMul q.down (Q.arrowPath a)
    · simp only [basisMul, hqm, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
      rw [if_neg fun heq => hp (by
        rw [← heq]
        change (q.down.arrows ++ [a]).getLast? = some a
        simp), mul_zero]
    · simp [basisMul, hqm]
  let π : projSubmodule Q k (Q.tgt a) →ₗ[Q.Alg k] arrowSubmodule Q k a :=
    { toFun := fun y => ⟨y.1 * xa, hrmul y.1⟩
      map_add' := fun y₁ y₂ => Subtype.ext (add_mul y₁.1 y₂.1 xa)
      map_smul' := fun r y => Subtype.ext (mul_assoc r y.1 xa) }
  have hdrop : ∀ p : Q.AdmPath, p.arrows.getLast? = some a →
      ∃ q : Q.AdmPath, q.start = Q.tgt a ∧
        ∃ hq : pathCanMul q (Q.arrowPath a), pathConcat q (Q.arrowPath a) hq = p := fun p hp => by
    have hne : p.arrows ≠ [] := fun hn => by simp [hn] at hp
    have hsplit : p.arrows = p.arrows.dropLast ++ [a] := by
      have h1 := (List.dropLast_append_getLast hne).symm
      have h2 : p.arrows.getLast hne = a :=
        Option.some.inj (by rwa [← List.getLast?_eq_some_getLast hne])
      exact h2 ▸ h1
    have hadm' : Q.IsAdm p.start (p.arrows.dropLast ++ [a]) := hsplit ▸ p.adm
    obtain ⟨m, hm1, _, hmeq, hbd⟩ := isAdm_prefix_suffix p.arrows.dropLast [a] hadm'
    let q : Q.AdmPath := ⟨m, p.arrows.dropLast, hm1⟩
    have hqm : pathCanMul q (Q.arrowPath a) := ⟨hmeq, hbd⟩
    refine ⟨q, hmeq, hqm, AdmPath.ext ?_ hsplit.symm⟩
    exact (isAdm_start_eq_last_src p.adm hp).symm
  have hmul_coeff : ∀ (y : projSubmodule Q k (Q.tgt a)) (q : Q.AdmPath)
      (hqm : pathCanMul q (Q.arrowPath a)),
      (y.1 * xa) (ULift.up (pathConcat q (Q.arrowPath a) hqm)) = y.1 (ULift.up q) := by
    intro ⟨y, hy⟩ q hqm
    change (y * xa) (ULift.up (pathConcat q (Q.arrowPath a) hqm)) = y (ULift.up q)
    conv_lhs => rw [← Finsupp.sum_single y]
    simp only [Finsupp.sum, Finset.sum_mul, xa, mul_single_eq, mul_one,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    have hinj : ∀ r : Q.AdmPath, ∀ hrm : pathCanMul r (Q.arrowPath a),
        pathConcat r (Q.arrowPath a) hrm = pathConcat q (Q.arrowPath a) hqm → r = q := by
      intro r hrm heq
      have harr : r.arrows = q.arrows :=
        List.append_cancel_right (congr_arg AdmPath.arrows heq)
      exact AdmPath.ext (hrm.1.trans hqm.1.symm) harr
    by_cases hmem : ULift.up q ∈ y.support
    · rw [Finset.sum_eq_single (ULift.up q)]
      · simp [basisMul, hqm]
      · intro r _ hrq
        by_cases hrm : pathCanMul r.down (Q.arrowPath a)
        · simp only [basisMul, hrm, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
          rw [if_neg fun h => hrq (congr_arg ULift.up (hinj r.down hrm h)), mul_zero]
        · simp [basisMul, hrm]
      · intro h; exact absurd hmem h
    · rw [Finsupp.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrq : r ≠ ULift.up q := fun h => hmem (h ▸ hr)
      by_cases hrm : pathCanMul r.down (Q.arrowPath a)
      · simp only [basisMul, hrm, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
        rw [if_neg fun h => hrq (congr_arg ULift.up (hinj r.down hrm h)), mul_zero]
      · simp [basisMul, hrm]
  have hι : Function.Injective ι := fun f g hfg => by
    ext b ⟨p⟩
    by_cases hpb : p.arrows.getLast? = some b.1
    · have hval := congr_arg (fun z : projSubmodule Q k (Q.tgt a) => z.1 (ULift.up p)) hfg
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply] at hval
      rw [Finset.sum_eq_single b, Finset.sum_eq_single b] at hval
      · exact hval
      · intro c _ hcb
        exact (g c).2 p fun h => hcb (Subtype.ext (Option.some.inj (h.symm.trans hpb)))
      · intro h; exact absurd (Finset.mem_univ b) h
      · intro c _ hcb
        exact (f c).2 p fun h => hcb (Subtype.ext (Option.some.inj (h.symm.trans hpb)))
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [(f b).2 p hpb, (g b).2 p hpb]
  have hπ : Function.Surjective π := fun ⟨z, hz⟩ => by
    let lift : Q.Alg k := z.sum fun p c =>
      if hp : p.down.arrows.getLast? = some a then
        Finsupp.single (ULift.up (hdrop p.down hp).choose) c
      else 0
    have hlmem : lift ∈ projSubmodule Q k (Q.tgt a) := fun q hq => by
      simp only [lift, Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs with hp
      · simp only [Finsupp.single_apply, ULift.up.injEq]
        exact if_neg fun heq => hq (by rw [← heq]; exact (hdrop p.down hp).choose_spec.1)
      · rfl
    refine ⟨⟨lift, hlmem⟩, Subtype.ext ?_⟩
    ext ⟨p⟩
    by_cases hpa : p.arrows.getLast? = some a
    · obtain ⟨q, hqs, hqm, hqeq⟩ := hdrop p hpa
      have hmc : (lift * xa) (ULift.up (pathConcat q (Q.arrowPath a) hqm)) = lift (ULift.up q) :=
        hmul_coeff ⟨lift, hlmem⟩ q hqm
      change (lift * xa) (ULift.up p) = z (ULift.up p)
      rw [← hqeq, hmc]
      simp only [lift, Finsupp.sum, Finsupp.finsetSum_apply]
      have huniq : ∀ (r : Q.AdmPath) (hr : r.arrows.getLast? = some a),
          (hdrop r hr).choose = q ↔ r = p := fun r hr => by
        obtain ⟨h1, hrm, hreq⟩ := (hdrop r hr).choose_spec
        constructor
        · intro heq
          rw [← hreq, ← hqeq]
          exact AdmPath.ext rfl (congr_arg (· ++ [a]) (congr_arg AdmPath.arrows heq))
        · intro heq
          subst heq
          have : pathConcat (hdrop r hr).choose (Q.arrowPath a) hrm =
              pathConcat q (Q.arrowPath a) hqm := hreq.trans hqeq.symm
          exact AdmPath.ext (h1.trans hqs.symm)
            (List.append_cancel_right (congr_arg AdmPath.arrows this))
      by_cases hmem : ULift.up p ∈ z.support
      · rw [Finset.sum_eq_single (ULift.up p)]
        · rw [dif_pos hpa, Finsupp.single_apply,
            if_pos (congr_arg ULift.up ((huniq p hpa).mpr rfl))]
          exact congr_arg (fun r => z (ULift.up r)) hqeq.symm
        · intro r _ hrp
          split_ifs with hr
          · rw [Finsupp.single_apply,
              if_neg fun h => hrp (congr_arg ULift.up ((huniq r.down hr).mp (ULift.up.inj h)))]
          · rfl
        · intro h; exact absurd hmem h
      · have hzp : z (ULift.up (pathConcat q (Q.arrowPath a) hqm)) = 0 :=
          hqeq ▸ Finsupp.notMem_support_iff.mp hmem
        rw [hzp]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrp : r ≠ ULift.up p := fun h => hmem (h ▸ hr)
        split_ifs with hra
        · rw [Finsupp.single_apply,
            if_neg fun h => hrp (congr_arg ULift.up ((huniq r.down hra).mp (ULift.up.inj h)))]
        · rfl
    · change (lift * xa) (ULift.up p) = z (ULift.up p)
      rw [hrmul lift p hpa, hz p hpa]
  have hfg : ∀ f, π (ι f) = 0 := fun f => Subtype.ext (by
    change (∑ b : {e : E // Q.zeroRel e a}, (f b).1) * xa = 0
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    conv_lhs => rw [← Finsupp.sum_single (f b).1]
    simp only [Finsupp.sum, Finset.sum_mul, xa, mul_single_eq, mul_one]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqb : q.down.arrows.getLast? = some b.1 :=
      by_contra fun h => Finsupp.mem_support_iff.mp hq ((f b).2 q.down h)
    have hnot : ¬ pathCanMul q.down (Q.arrowPath a) := fun hm =>
      hm.2 b.1 hqb a rfl b.2
    simp [basisMul, hnot])
  have hex : ∀ y : projSubmodule Q k (Q.tgt a), π y = 0 → ∃ f, ι f = y := fun ⟨y, hy⟩ hy0 => by
    have hy_kill : ∀ q : Q.AdmPath, y (ULift.up q) ≠ 0 →
        ∃ e : E, q.arrows.getLast? = some e ∧ Q.zeroRel e a := fun q hqne => by
      have hqs : q.start = Q.tgt a := by_contra fun h => hqne (hy q h)
      have hnot : ¬ pathCanMul q (Q.arrowPath a) := fun hqm => hqne (by
        rw [← hmul_coeff ⟨y, hy⟩ q hqm]
        exact congr_arg (fun z : arrowSubmodule Q k a =>
          z.1 (ULift.up (pathConcat q (Q.arrowPath a) hqm))) hy0)
      cases hlast : q.arrows.getLast? with
      | none =>
        exact absurd ⟨hqs, fun _ h => by rw [hlast] at h; cases h⟩ hnot
      | some e =>
        refine ⟨e, rfl, by_contra fun hnr => hnot ⟨hqs, fun x hx w hw => ?_⟩⟩
        rw [hlast, Option.mem_def, Option.some.injEq] at hx
        simp only [arrowPath, List.head?_singleton, Option.mem_def, Option.some.injEq] at hw
        exact hx ▸ hw ▸ hnr
    let proj : ∀ b : {e : E // Q.zeroRel e a}, Q.Alg k := fun b =>
      y.sum fun q c => if q.down.arrows.getLast? = some b.1 then Finsupp.single q c else 0
    have hpmem : ∀ b, proj b ∈ arrowSubmodule Q k b.1 := fun b p hp => by
      simp only [proj, Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      split_ifs with hq
      · simp only [Finsupp.single_apply]
        exact if_neg fun h => hp (by cases ULift.up.inj h; exact hq)
      · rfl
    refine ⟨fun b => ⟨proj b, hpmem b⟩, Subtype.ext ?_⟩
    ext ⟨p⟩
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply]
    by_cases hpne : y (ULift.up p) = 0
    · rw [hpne]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [proj, Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp : ULift.up p ≠ q := fun h => Finsupp.mem_support_iff.mp hq (h ▸ hpne)
      split_ifs <;> simp [hqp]
    · obtain ⟨e, hpe, hrel⟩ := hy_kill p hpne
      let b : {e : E // Q.zeroRel e a} := ⟨e, hrel⟩
      rw [Finset.sum_eq_single b]
      · simp only [proj, Finsupp.sum, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single (ULift.up p)]
        · simp [hpe, b]
        · intro q _ hqp; split_ifs <;> simp [Ne.symm hqp]
        · intro h; exact absurd (Finsupp.mem_support_iff.mpr hpne) h
      · intro c _ hcb
        exact hpmem c p (by rw [hpe]; intro h; exact hcb (Subtype.ext (Option.some.inj h).symm))
      · intro h; exact absurd (Finset.mem_univ b) h
  exact ⟨ι, π, ModuleCat.hom_ext (LinearMap.ext hfg),
    shortExact_of_linearMap ι π hι hπ hfg hex, fun _ => rfl⟩

private theorem not_projective_vertex_of_arrow (Q : QuadMonomialQuiver V E) [Fintype V] [Finite E]
    (k : Type u) [Field k] (v : V) (a : E) (ha : Q.src a = v) :
    ¬ Projective (vertexSimple Q k v) := by
  classical
  intro hproj
  let π : projSubmodule Q k v →ₗ[Q.Alg k] VSimple Q k v :=
    { toFun := fun x => ⟨augAlgHom Q k x.1 v⟩
      map_add' := fun x₁ x₂ => VSimple.ext (by
        change augAlgHom Q k (x₁.1 + x₂.1) v =
          augAlgHom Q k x₁.1 v + augAlgHom Q k x₂.1 v
        rw [map_add, Pi.add_apply])
      map_smul' := fun r x => VSimple.ext (by
        change augAlgHom Q k (r * x.1) v = augAlgHom Q k r v * augAlgHom Q k x.1 v
        rw [map_mul, Pi.mul_apply]) }
  have hsurj : Function.Surjective π := fun ⟨c⟩ =>
    ⟨⟨Finsupp.single (ULift.up (Q.idPath v)) c, fun p hp => by
        simp only [Finsupp.single_apply, ULift.up.injEq]
        exact if_neg fun h => hp (by rw [← h]; rfl)⟩,
      VSimple.ext (by change Finsupp.single (ULift.up (Q.idPath v)) c _ = c; simp)⟩
  have _ : Module.Projective (Q.Alg k) (VSimple Q k v) :=
    (IsProjective.iff_projective _).mpr hproj
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hsurj
  let y : Q.Alg k := (s ⟨1⟩).1
  have hy1 : y (ULift.up (Q.idPath v)) = 1 :=
    congr_arg VSimple.val (congr_arg (fun f => f ⟨1⟩) hs)
  let xa : Q.Alg k := Finsupp.single (ULift.up (Q.arrowPath a)) 1
  have hzero : xa • s ⟨1⟩ = 0 := by
    rw [← map_smul]
    have hsm : xa • (⟨1⟩ : VSimple Q k v) = 0 := VSimple.ext (by
      change augAlgHom Q k xa v * 1 = 0
      have h0 : xa (ULift.up (Q.idPath v)) = 0 := by
        simp only [xa, Finsupp.single_apply, ULift.up.injEq]
        exact if_neg fun h => by
          simpa [arrowPath, idPath] using congr_arg (fun w : Q.AdmPath => w.arrows.length) h
      change xa (ULift.up (Q.idPath v)) * 1 = 0
      rw [h0, zero_mul])
    rw [hsm, map_zero]
  have hcoeff : (xa * y) (ULift.up (Q.arrowPath a)) = 1 := by
    conv_lhs => rw [← Finsupp.sum_single y]
    simp only [Finsupp.sum, Finset.mul_sum, xa, mul_single_eq, one_mul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (ULift.up (Q.idPath v))]
    · simp [basisMul_idPath_right, arrowPath, ha, hy1]
    · intro q _ hqv
      by_cases hqm : pathCanMul (Q.arrowPath a) q.down
      · simp only [basisMul, hqm, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
        rw [if_neg fun heq => hqv (congr_arg ULift.up (by
          have hlen : q.down.arrows.length = 0 := by
            simpa [pathConcat, arrowPath] using
              congr_arg (fun w : Q.AdmPath => w.arrows.length) heq
          have hqn : q.down.arrows = [] := List.eq_nil_of_length_eq_zero hlen
          have hqs : q.down.start = v := by
            have h1 := hqm.1
            simp [arrowPath, AdmPath.target, hqn, ha] at h1
            exact h1.symm
          exact AdmPath.ext hqs hqn)), mul_zero]
      · simp [basisMul, hqm]
    · intro hn
      exact absurd hy1 (by rw [Finsupp.notMem_support_iff.mp hn]; exact zero_ne_one)
  have hcoeff0 : (xa * y) (ULift.up (Q.arrowPath a)) = 0 :=
    congr_arg (fun z : projSubmodule Q k v => z.1 (ULift.up (Q.arrowPath a))) hzero
  exact one_ne_zero (hcoeff.symm.trans hcoeff0)

private theorem not_projective_arrow_of_zeroRel (Q : QuadMonomialQuiver V E)
    [Fintype V] [Finite E] (k : Type u) [Field k] (a b : E) (hba : Q.zeroRel b a) :
    ¬ Projective (ModuleCat.of (Q.Alg k) (arrowSubmodule Q k a)) := by
  classical
  intro hproj
  let xa : Q.Alg k := Finsupp.single (ULift.up (Q.arrowPath a)) 1
  let xb : Q.Alg k := Finsupp.single (ULift.up (Q.arrowPath b)) 1
  have hxa_mem : xa ∈ arrowSubmodule Q k a := fun p hp => by
    simp only [xa, Finsupp.single_apply, ULift.up.injEq]
    exact if_neg fun h => hp (by simp [← h, arrowPath])
  obtain ⟨_, π, _, hS, hπ_eq⟩ := shortExact_arrow Q k a
  have hsurj : Function.Surjective π := (ModuleCat.epi_iff_surjective _).mp hS.epi_g
  have _ : Module.Projective (Q.Alg k) (arrowSubmodule Q k a) :=
    (IsProjective.iff_projective _).mpr hproj
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hsurj
  let y : Q.Alg k := (s ⟨xa, hxa_mem⟩).1
  have hy1 : y (ULift.up (Q.idPath (Q.tgt a))) = 1 := by
    have heq : (y * xa) (ULift.up (Q.arrowPath a)) = 1 := by
      have h1 : y * xa = xa := (hπ_eq (s ⟨xa, hxa_mem⟩)).symm.trans
        (congr_arg Subtype.val (congr_arg (fun f => f ⟨xa, hxa_mem⟩) hs))
      have h2 := congr_arg (fun z : Q.Alg k => z (ULift.up (Q.arrowPath a))) h1
      simpa [xa] using h2
    have hlhs : (y * xa) (ULift.up (Q.arrowPath a)) = y (ULift.up (Q.idPath (Q.tgt a))) := by
      conv_lhs => rw [← Finsupp.sum_single y]
      simp only [Finsupp.sum, Finset.sum_mul, xa, mul_single_eq, mul_one,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hmem : ULift.up (Q.idPath (Q.tgt a)) ∈ y.support
      · rw [Finset.sum_eq_single (ULift.up (Q.idPath (Q.tgt a)))]
        · simp [basisMul_idPath_left, arrowPath, AdmPath.target]
        · intro q _ hq
          by_cases hqm : pathCanMul q.down (Q.arrowPath a)
          · simp only [basisMul, hqm, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
            rw [if_neg fun h => hq (congr_arg ULift.up (by
              have hlen : q.down.arrows.length = 0 := by
                simpa [pathConcat, arrowPath] using
                  congr_arg (fun w : Q.AdmPath => w.arrows.length) h
              exact AdmPath.ext hqm.1 (List.eq_nil_of_length_eq_zero hlen))), mul_zero]
          · simp [basisMul, hqm]
        · intro h; exact absurd hmem h
      · rw [Finsupp.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hqne : q ≠ ULift.up (Q.idPath (Q.tgt a)) := fun h => hmem (h ▸ hq)
        by_cases hqm : pathCanMul q.down (Q.arrowPath a)
        · simp only [basisMul, hqm, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
          rw [if_neg fun h => hqne (congr_arg ULift.up (by
            have hlen : q.down.arrows.length = 0 := by
              simpa [pathConcat, arrowPath] using
                congr_arg (fun w : Q.AdmPath => w.arrows.length) h
            exact AdmPath.ext hqm.1 (List.eq_nil_of_length_eq_zero hlen))), mul_zero]
        · simp [basisMul, hqm]
    exact hlhs.symm.trans heq
  have hbxa : xb • (⟨xa, hxa_mem⟩ : arrowSubmodule Q k a) = 0 := Subtype.ext (by
    have hnot : ¬ pathCanMul (Q.arrowPath b) (Q.arrowPath a) := fun hm =>
      hm.2 b rfl a rfl hba
    simp [xb, xa, mul_single_eq, basisMul, hnot])
  have hby0 : (xb * y) (ULift.up (Q.arrowPath b)) = 0 := by
    have h1 : xb • s ⟨xa, hxa_mem⟩ = 0 := by rw [← map_smul, hbxa, map_zero]
    exact congr_arg (fun z : projSubmodule Q k (Q.tgt a) =>
      z.1 (ULift.up (Q.arrowPath b))) h1
  have hby1 : (xb * y) (ULift.up (Q.arrowPath b)) = 1 := by
    have hsrc : Q.src b = Q.tgt a := Q.zeroRel_composable hba
    conv_lhs => rw [← Finsupp.sum_single y]
    simp only [Finsupp.sum, Finset.mul_sum, xb, mul_single_eq, one_mul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (ULift.up (Q.idPath (Q.tgt a)))]
    · simp [basisMul_idPath_right, arrowPath, hsrc, hy1]
    · intro q _ hq
      by_cases hqm : pathCanMul (Q.arrowPath b) q.down
      · simp only [basisMul, hqm, ↓reduceDIte, Finsupp.single_apply, ULift.up.injEq]
        rw [if_neg fun h => hq (congr_arg ULift.up (by
          have hqn : q.down.arrows = [] := by
            have := congr_arg (fun w : Q.AdmPath => w.arrows.length) h
            simpa [pathConcat, arrowPath] using this
          have hqs : q.down.start = Q.tgt a := by
            have h1 := hqm.1
            simp [arrowPath, AdmPath.target, hqn, hsrc] at h1
            exact h1.symm
          exact AdmPath.ext hqs hqn)), mul_zero]
      · simp [basisMul, hqm]
    · intro hn
      exact absurd hy1 (by rw [Finsupp.notMem_support_iff.mp hn]; exact zero_ne_one)
  exact one_ne_zero (hby1.symm.trans hby0)

private theorem arrow_hasPDLT_succ_iff (Q : QuadMonomialQuiver V E) [Fintype V] [Finite E]
    (k : Type u) [Field k] (a : E) (d : ℕ) :
    HasProjectiveDimensionLT (ModuleCat.of (Q.Alg k) (arrowSubmodule Q k a)) (d + 1) ↔
      ∀ b : E, Q.zeroRel b a →
        HasProjectiveDimensionLT (ModuleCat.of (Q.Alg k) (arrowSubmodule Q k b)) d := by
  obtain ⟨ι, π, hcomp, hS, _⟩ := shortExact_arrow Q k a
  cases d with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLT_one]
    constructor
    · intro hp b hba
      exact absurd hp (not_projective_arrow_of_zeroRel Q k a b hba)
    · intro hno
      have hemp : IsEmpty {e : E // Q.zeroRel e a} := ⟨fun ⟨b, hba⟩ => by
        have hz : Limits.IsZero (ModuleCat.of (Q.Alg k) (arrowSubmodule Q k b)) :=
          (hasProjectiveDimensionLT_zero_iff_isZero _).mp (hno b hba)
        have hsub : Subsingleton (arrowSubmodule Q k b) :=
          (ModuleCat.isZero_iff_subsingleton
            (M := ModuleCat.of (Q.Alg k) (arrowSubmodule Q k b))).mp hz
        let xb : Q.Alg k := Finsupp.single (ULift.up (Q.arrowPath b)) 1
        have hxb : xb ∈ arrowSubmodule Q k b := fun p hp => by
          classical
          simp only [xb, Finsupp.single_apply, ULift.up.injEq]
          exact if_neg fun h => hp (by simp [← h, arrowPath])
        have h0 : xb = 0 := congr_arg Subtype.val (hsub.elim ⟨xb, hxb⟩ 0)
        exact (one_ne_zero (α := k)) (by
          simpa [xb] using congr_arg (fun z : Q.Alg k => z (ULift.up (Q.arrowPath b))) h0)⟩
      have hbij : Function.Bijective π :=
        ⟨fun y₁ y₂ hy => by
          have h0 : π (y₁ - y₂) = 0 := by rw [map_sub, hy, sub_self]
          obtain ⟨f, hf⟩ := (ShortComplex.moduleCat_exact_iff _).mp hS.exact (y₁ - y₂) h0
          have hf0 : f = 0 := Subsingleton.elim f 0
          rw [hf0, map_zero] at hf
          exact sub_eq_zero.mp hf.symm,
          (ModuleCat.epi_iff_surjective _).mp hS.epi_g⟩
      exact Projective.of_iso (LinearEquiv.ofBijective π hbij).toModuleIso
        (projective_projSubmodule Q k (Q.tgt a))
  | succ d =>
    rw [hS.hasProjectiveDimensionLT_X₃_iff d (projective_projSubmodule Q k (Q.tgt a))]
    constructor
    · intro hsum b hba
      classical
      let idx : {e : E // Q.zeroRel e a} := ⟨b, hba⟩
      let iMap : arrowSubmodule Q k b →ₗ[Q.Alg k]
          ∀ c : {e : E // Q.zeroRel e a}, arrowSubmodule Q k c.1 :=
        { toFun := fun x c => if h : c = idx then h ▸ x else 0
          map_add' := fun x y => funext fun c => by
            by_cases hc : c = idx
            · subst hc; simp
            · simp [hc]
          map_smul' := fun r x => funext fun c => by
            by_cases hc : c = idx
            · subst hc; simp
            · simp [hc] }
      let rMap : (∀ c : {e : E // Q.zeroRel e a}, arrowSubmodule Q k c.1) →ₗ[Q.Alg k]
          arrowSubmodule Q k b :=
        { toFun := fun f => f idx
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hret : Retract (ModuleCat.of (Q.Alg k) (arrowSubmodule Q k b))
          (ModuleCat.of (Q.Alg k) (∀ c : {e : E // Q.zeroRel e a}, arrowSubmodule Q k c.1)) :=
        { i := ModuleCat.ofHom iMap
          r := ModuleCat.ofHom rMap
          retract := by ext x; simp [iMap, rMap] }
      exact hret.hasProjectiveDimensionLT (d + 1)
    · intro hall
      exact hasProjectiveDimensionLT_pi_finite inferInstance
        (fun c : {e : E // Q.zeroRel e a} => (arrowSubmodule Q k c.1 : Type u)) (d + 1)
        fun c => hall c.1 c.2

private theorem vertex_hasPDLT_succ_iff (Q : QuadMonomialQuiver V E) [Fintype V] [Finite E]
    (k : Type u) [Field k] (v : V) (d : ℕ) :
    HasProjectiveDimensionLT (vertexSimple Q k v) (d + 1) ↔
      ∀ a : E, Q.src a = v →
        HasProjectiveDimensionLT (ModuleCat.of (Q.Alg k) (arrowSubmodule Q k a)) d := by
  obtain ⟨ι, π, hcomp, hS⟩ := shortExact_vertex Q k v
  cases d with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLT_one]
    constructor
    · intro hp a ha
      exact absurd hp (not_projective_vertex_of_arrow Q k v a ha)
    · intro hno
      have hemp : IsEmpty {e : E // Q.src e = v} := ⟨fun ⟨a, ha⟩ => by
        have hz : Limits.IsZero (ModuleCat.of (Q.Alg k) (arrowSubmodule Q k a)) :=
          (hasProjectiveDimensionLT_zero_iff_isZero _).mp (hno a ha)
        have hsub : Subsingleton (arrowSubmodule Q k a) :=
          (ModuleCat.isZero_iff_subsingleton
            (M := ModuleCat.of (Q.Alg k) (arrowSubmodule Q k a))).mp hz
        let xa : Q.Alg k := Finsupp.single (ULift.up (Q.arrowPath a)) 1
        have hxa : xa ∈ arrowSubmodule Q k a := fun p hp => by
          classical
          simp only [xa, Finsupp.single_apply, ULift.up.injEq]
          exact if_neg fun h => hp (by simp [← h, arrowPath])
        have h0 : xa = 0 := congr_arg Subtype.val (hsub.elim ⟨xa, hxa⟩ 0)
        exact (one_ne_zero (α := k)) (by
          simpa [xa] using congr_arg (fun z : Q.Alg k => z (ULift.up (Q.arrowPath a))) h0)⟩
      have hbij : Function.Bijective π :=
        ⟨fun y₁ y₂ hy => by
          have h0 : π (y₁ - y₂) = 0 := by rw [map_sub, hy, sub_self]
          obtain ⟨f, hf⟩ := (ShortComplex.moduleCat_exact_iff _).mp hS.exact (y₁ - y₂) h0
          have hf0 : f = 0 := Subsingleton.elim f 0
          rw [hf0, map_zero] at hf
          exact sub_eq_zero.mp hf.symm,
          (ModuleCat.epi_iff_surjective _).mp hS.epi_g⟩
      exact Projective.of_iso (LinearEquiv.ofBijective π hbij).toModuleIso
        (projective_projSubmodule Q k v)
  | succ d =>
    rw [hS.hasProjectiveDimensionLT_X₃_iff d (projective_projSubmodule Q k v)]
    constructor
    · intro hsum a ha
      classical
      let idx : {e : E // Q.src e = v} := ⟨a, ha⟩
      let iMap : arrowSubmodule Q k a →ₗ[Q.Alg k]
          ∀ c : {e : E // Q.src e = v}, arrowSubmodule Q k c.1 :=
        { toFun := fun x c => if h : c = idx then h ▸ x else 0
          map_add' := fun _ _ => funext fun c => by
            by_cases hc : c = idx <;> [subst hc; skip] <;> simp [*]
          map_smul' := fun _ _ => funext fun c => by
            by_cases hc : c = idx <;> [subst hc; skip] <;> simp [*] }
      let rMap : (∀ c : {e : E // Q.src e = v}, arrowSubmodule Q k c.1) →ₗ[Q.Alg k]
          arrowSubmodule Q k a :=
        { toFun := fun f => f idx, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hret : Retract (ModuleCat.of (Q.Alg k) (arrowSubmodule Q k a))
          (ModuleCat.of (Q.Alg k) (∀ c : {e : E // Q.src e = v}, arrowSubmodule Q k c.1)) :=
        { i := ModuleCat.ofHom iMap, r := ModuleCat.ofHom rMap,
          retract := by ext x; simp [iMap, rMap] }
      exact hret.hasProjectiveDimensionLT (d + 1)
    · intro hall
      exact hasProjectiveDimensionLT_pi_finite inferInstance
        (fun c : {e : E // Q.src e = v} => (arrowSubmodule Q k c.1 : Type u)) (d + 1)
        fun c => hall c.1 c.2

/-- **Master quadratic-monomial projective-dimension theorem**: given arrow weights `dp : E → ℕ` and
vertex weights `p : Fin t → ℕ` satisfying the exact syzygy recursion
`dp a = sup_{zeroRel b a} (dp b + 1)` and `p v = sup_{src a = v} (dp a + 1)`, the canonical simple
modules of `Q.Alg k` form a complete irredundant family with projective dimensions `p`, and (when
`1 ≤ t`) `globalDimension (Q.Alg k) = sup_v (p v)`. -/
private theorem master_pd_and_globalDimension {t : ℕ} {E : Type}
    (Q : QuadMonomialQuiver (Fin t) E) [Finite E] [Finite Q.AdmPath]
    (k : Type u) [Field k] (dp : E → ℕ) (p : Fin t → ℕ)
    (hdp_le : ∀ a b : E, Q.zeroRel b a → dp b < dp a)
    (hdp_eq : ∀ a : E, dp a = 0 ∨ ∃ b : E, Q.zeroRel b a ∧ dp a = dp b + 1)
    (hp_le : ∀ a : E, dp a + 1 ≤ p (Q.src a))
    (hp_eq : ∀ v : Fin t, p v = 0 ∨ ∃ a : E, Q.src a = v ∧ p v = dp a + 1) :
    IsCompleteSimpleFamily (vertexSimple Q k) ∧
      IsSimplePDTuple (vertexSimple Q k) p ∧
      (∀ n : ℕ, (∀ v, p v ≤ n) → (∃ v, p v = n) → globalDimension (Q.Alg k) = n) := by
  have harrow : ∀ m : ℕ, ∀ a : E, dp a = m →
      HasProjectiveDimensionLE (ModuleCat.of (Q.Alg k) (arrowSubmodule Q k a)) m ∧
        (m = 0 ∨ ¬ HasProjectiveDimensionLT (ModuleCat.of (Q.Alg k) (arrowSubmodule Q k a)) m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a ha
      refine ⟨?_, ?_⟩
      · rw [HasProjectiveDimensionLE, arrow_hasPDLT_succ_iff]
        intro b hba
        have hlt : dp b < m := ha ▸ hdp_le a b hba
        have hb := (ih (dp b) hlt b rfl).1
        exact hasProjectiveDimensionLT_of_ge _ (dp b + 1) m hlt
      · rcases hdp_eq a with h0 | ⟨b, hba, hbeq⟩
        · exact Or.inl (ha.symm.trans h0)
        · right
          have hm : m = dp b + 1 := ha.symm.trans hbeq
          rw [hm, arrow_hasPDLT_succ_iff]
          intro hall
          have hbd := hall b hba
          rcases (ih (dp b) (by omega) b rfl).2 with hb0 | hbnot
          · rw [hb0] at hbd
            have hz : Limits.IsZero (ModuleCat.of (Q.Alg k) (arrowSubmodule Q k b)) :=
              (hasProjectiveDimensionLT_zero_iff_isZero _).mp hbd
            have hsub : Subsingleton (arrowSubmodule Q k b) :=
              (ModuleCat.isZero_iff_subsingleton
                (M := ModuleCat.of (Q.Alg k) (arrowSubmodule Q k b))).mp hz
            let xb : Q.Alg k := Finsupp.single (ULift.up (Q.arrowPath b)) 1
            have hxb : xb ∈ arrowSubmodule Q k b := fun q hq => by
              classical
              simp only [xb, Finsupp.single_apply, ULift.up.injEq]
              exact if_neg fun h => hq (by simp [← h, arrowPath])
            exact (one_ne_zero (α := k)) (by
              simpa [xb] using congr_arg (fun z : Q.Alg k => z (ULift.up (Q.arrowPath b)))
                (congr_arg Subtype.val (hsub.elim ⟨xb, hxb⟩ 0)))
          · exact hbnot hbd
  have hfam : IsCompleteSimpleFamily (vertexSimple Q k) :=
    isCompleteSimpleFamily_vertexSimple Q k
  have htuple : IsSimplePDTuple (vertexSimple Q k) p := fun v => by
    have _ : Simple (vertexSimple Q k v) := hfam.1 v
    rw [projectiveDimension_eq_nat_iff _ (Simple.not_isZero (vertexSimple Q k v))]
    refine ⟨?_, ?_⟩
    · rw [HasProjectiveDimensionLE, vertex_hasPDLT_succ_iff]
      intro a ha
      have hle : dp a + 1 ≤ p v := ha ▸ hp_le a
      have _ := (harrow (dp a) a rfl).1
      exact hasProjectiveDimensionLT_of_ge _ (dp a + 1) (p v) hle
    · rcases hp_eq v with h0 | ⟨a, ha, haeq⟩
      · exact Or.inl h0
      · right
        rw [haeq, vertex_hasPDLT_succ_iff]
        intro hall
        have had := hall a ha
        rcases (harrow (dp a) a rfl).2 with ha0 | hanot
        · rw [ha0] at had
          have hz := (hasProjectiveDimensionLT_zero_iff_isZero _).mp had
          have hsub : Subsingleton (arrowSubmodule Q k a) :=
            (ModuleCat.isZero_iff_subsingleton
              (M := ModuleCat.of (Q.Alg k) (arrowSubmodule Q k a))).mp hz
          let xa : Q.Alg k := Finsupp.single (ULift.up (Q.arrowPath a)) 1
          have hxa : xa ∈ arrowSubmodule Q k a := fun q hq => by
            classical
            simp only [xa, Finsupp.single_apply, ULift.up.injEq]
            exact if_neg fun h => hq (by simp [← h, arrowPath])
          exact (one_ne_zero (α := k)) (by
            simpa [xa] using congr_arg (fun z : Q.Alg k => z (ULift.up (Q.arrowPath a)))
              (congr_arg Subtype.val (hsub.elim ⟨xa, hxa⟩ 0)))
        · exact hanot had
  refine ⟨hfam, htuple, fun n hle ⟨v₀, hv₀⟩ => ?_⟩
  have _ : IsArtinianRing (Q.Alg k) := isArtinianRing_of_finite_algebra k (Q.Alg k)
  have _ : Nontrivial (Q.Alg k) := ⟨0, 1, fun h =>
    (one_ne_zero (α := k)) (by simpa using (congr_fun (congr_arg (augAlgHom Q k) h) v₀).symm)⟩
  rw [artinian_globalDimension_eq_sup hfam htuple]
  refine le_antisymm (Finset.sup_le fun v _ => by exact_mod_cast hle v) ?_
  rw [← hv₀]
  exact Finset.le_sup (f := fun v : Fin t => (p v : WithBot ℕ∞)) (Finset.mem_univ v₀)

end PathAlgebra

end QuadMonomialQuiver

/-! ### Section 3. The Fibonacci two-vertex core and quadratic-monomial minimum dimension -/

/-- Parity identity ensuring composability of opposite-parity arrows in `fibonacciQuiver n`. -/
theorem opp_parity_composable {i j : ℕ} (h : j % 2 ≠ i % 2) :
    (j + 1) % 2 = (i + 2) % 2 := by omega

/-- The two-vertex Fibonacci quadratic-monomial quiver `fibonacciQuiver n` (Happel 1991, following
Green): vertices `Fin 2`, arrows `m : Fin n` with source `(m + 1) mod 2` and target `(m + 2) mod 2`,
and zero relations `j * i = 0` whenever `i < j` and `i, j` have opposite parity. -/
def fibonacciQuiver (n : ℕ) : QuadMonomialQuiver (Fin 2) (Fin n) where
  src m := ⟨(m.1 + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩
  tgt m := ⟨(m.1 + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩
  zeroRel j i := i.1 < j.1 ∧ j.1 % 2 ≠ i.1 % 2
  zeroRel_composable {_ _} h := Fin.ext (opp_parity_composable h.2)

private theorem fib_isAdm_chain {n : ℕ} {s : Fin 2} :
    ∀ {l : List (Fin n)}, (fibonacciQuiver n).IsAdm s l →
      l.IsChain (fun a b : Fin n => a.1 < b.1 ∧ a.1 % 2 ≠ b.1 % 2)
  | [], .nil _ => .nil
  | [_], .single _ => .singleton _
  | a :: b :: rest, .cons hsc hnr hrest => by
    have hsc' : (a.1 + 1) % 2 = (b.1 + 2) % 2 := congr_arg Fin.val hsc
    have hpar : a.1 % 2 ≠ b.1 % 2 := by omega
    have hlt : a.1 < b.1 := by
      have : ¬ b.1 < a.1 := fun h => hnr ⟨h, hpar⟩
      omega
    exact .cons_cons ⟨hlt, hpar⟩ (fib_isAdm_chain hrest)

private theorem chain_lt_length_le (n : ℕ) :
    ∀ (l : List (Fin n)), l.IsChain (fun a b : Fin n => a.1 < b.1 ∧ a.1 % 2 ≠ b.1 % 2) →
      (∀ a ∈ l.head?, l.length + a.1 ≤ n)
  | [], _, _, ha => by simp at ha
  | [a], _, x, hx => by
    simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hx
    subst hx; have := a.2; simp; omega
  | a :: b :: rest, h, x, hx => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    obtain ⟨⟨hab, _⟩, htl⟩ := List.isChain_cons_cons.mp h
    have hih := chain_lt_length_le n (b :: rest) htl b rfl
    simp only [List.length_cons] at hih ⊢
    omega

/-- Every admissible path in `fibonacciQuiver n` has arrow length at most `n`. -/
theorem fibonacciQuiver_hasPathBound (n : ℕ) :
    (fibonacciQuiver n).HasPathBound n := by
  intro p
  cases hl : p.arrows with
  | nil => exact Nat.zero_le n
  | cons a rest =>
    have hc := fib_isAdm_chain (hl ▸ p.adm)
    have hle := chain_lt_length_le n (a :: rest) hc a rfl
    omega

/-- Finiteness of admissible paths in `fibonacciQuiver n`. -/
instance instFiniteFibonacciAdmPath (n : ℕ) : Finite (fibonacciQuiver n).AdmPath :=
  QuadMonomialQuiver.finite_admPath_of_bound (fibonacciQuiver_hasPathBound n)

private theorem fibonacciQuiver_weaklyConnected {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciQuiver n).IsWeaklyConnected := by
  refine ⟨⟨0⟩, fun u v => ?_⟩
  let a0 : Fin n := ⟨0, hn⟩
  have h10 : (fibonacciQuiver n).src a0 = 1 ∧ (fibonacciQuiver n).tgt a0 = 0 :=
    ⟨Fin.ext (by simp [fibonacciQuiver, a0]), Fin.ext (by simp [fibonacciQuiver, a0])⟩
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single ⟨a0, Or.inr h10⟩
  · exact .single ⟨a0, Or.inl h10⟩
  · exact .refl

/-- Exact inductive step for admissible paths of `fibonacciQuiver (n + 1)`: a path in
`fibonacciQuiver (n + 1)` is either lifted from `fibonacciQuiver n`, the single new arrow `n`, or
a path of `fibonacciQuiver n` starting at `(n + 2) mod 2` with the new arrow `n` appended on the
right. -/
private noncomputable def fibPathStepEquiv (n : ℕ) :
    (fibonacciQuiver (n + 1)).AdmPath ≃
      (fibonacciQuiver n).AdmPath ⊕
        {p : (fibonacciQuiver n).AdmPath // p.start = ⟨(n + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩} := by
  let lastArr : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have liftAdm : ∀ {s : Fin 2} {l : List (Fin n)},
      (fibonacciQuiver n).IsAdm s l → (fibonacciQuiver (n + 1)).IsAdm s (l.map Fin.castSucc) := by
    intro s l h
    induction h with
    | nil v => exact .nil v
    | single a => exact .single a.castSucc
    | cons hsc hnr _ ih => exact .cons hsc hnr ih
  have unliftAdm : ∀ {s : Fin 2} (l : List (Fin (n + 1))),
      (fibonacciQuiver (n + 1)).IsAdm s l → (∀ x ∈ l, x.1 < n) →
      ∃ l' : List (Fin n), l'.map Fin.castSucc = l ∧ (fibonacciQuiver n).IsAdm s l' := by
    intro s l h hlt
    induction h with
    | nil v => exact ⟨[], rfl, .nil v⟩
    | single a =>
      have ha : a.1 < n := hlt a (List.mem_singleton_self a)
      exact ⟨[(⟨a.1, ha⟩ : Fin n)], by simp, .single (⟨a.1, ha⟩ : Fin n)⟩
    | @cons s a b rest hsc hnr hrest ih =>
      obtain ⟨r', hr'eq, hr'adm⟩ := ih fun x hx => hlt x (List.mem_cons_of_mem a hx)
      cases r' with
      | nil => simp at hr'eq
      | cons b' rs' =>
        simp only [List.map_cons, List.cons.injEq] at hr'eq
        obtain ⟨hb', hrs'⟩ := hr'eq
        have ha : a.1 < n := hlt a (List.mem_cons_self)
        let a' : Fin n := ⟨a.1, ha⟩
        have hsc' : (fibonacciQuiver n).src a' = (fibonacciQuiver n).tgt b' := by
          rw [← hb'] at hsc; exact hsc
        have hnr' : ¬ (fibonacciQuiver n).zeroRel a' b' := fun hz =>
          hnr (hb' ▸ hz)
        exact ⟨a' :: b' :: rs', by simp [a', hb', hrs'], .cons hsc' hnr' hr'adm⟩
  have appendLast : ∀ (p : (fibonacciQuiver n).AdmPath),
      p.start = ⟨(n + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ →
      (fibonacciQuiver (n + 1)).IsAdm (⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩)
        (p.arrows.map Fin.castSucc ++ [lastArr]) := fun p hps =>
    QuadMonomialQuiver.isAdm_append (liftAdm p.adm) (.single lastArr) hps fun a ha b hb => by
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
      subst hb
      have hmem : a ∈ p.arrows.map Fin.castSucc := List.mem_of_getLast? ha
      obtain ⟨a', _, rfl⟩ := List.mem_map.mp hmem
      intro hz
      exact absurd hz.1 (Nat.not_lt_of_ge (le_of_lt a'.2))
  have chainAllLt : ∀ (l : List (Fin (n + 1))),
      l.IsChain (fun a b : Fin (n + 1) => a.1 < b.1 ∧ a.1 % 2 ≠ b.1 % 2) →
      (∀ x ∈ l.dropLast, x.1 < n) := by
    intro l hc
    induction l with
    | nil => simp
    | cons a rs ih =>
      cases rs with
      | nil => simp
      | cons b rs' =>
        obtain ⟨⟨hab, _⟩, htl⟩ := List.isChain_cons_cons.mp hc
        intro x hx
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rs'), List.mem_cons] at hx
        rcases hx with rfl | hx'
        · have := b.2; omega
        · exact ih htl x hx'
  let fwd : (fibonacciQuiver (n + 1)).AdmPath →
      (fibonacciQuiver n).AdmPath ⊕
        {p : (fibonacciQuiver n).AdmPath // p.start = ⟨(n + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩} :=
    fun p =>
      if h : p.arrows.getLast? = some lastArr then
        let dl := p.arrows.dropLast
        have hne : p.arrows ≠ [] := fun hn => by simp [hn] at h
        have hsp : p.arrows = dl ++ [lastArr] := by
          have h1 := (List.dropLast_append_getLast hne).symm
          have h2 : p.arrows.getLast hne = lastArr :=
            Option.some.inj (by rwa [← List.getLast?_eq_some_getLast hne])
          exact h2 ▸ h1
        have hps := QuadMonomialQuiver.isAdm_prefix_suffix dl [lastArr] (hsp ▸ p.adm)
        have hlt : ∀ x ∈ dl, x.1 < n := chainAllLt p.arrows (fib_isAdm_chain p.adm)
        let m := hps.choose
        let hul := unliftAdm dl hps.choose_spec.1 hlt
        Sum.inr ⟨⟨m, hul.choose, hul.choose_spec.2⟩, hps.choose_spec.2.2.1⟩
      else
        have hlt : ∀ x ∈ p.arrows, x.1 < n := fun x hx => by
          have hne : p.arrows ≠ [] := List.ne_nil_of_mem hx
          have hsp := (List.dropLast_append_getLast hne).symm
          rw [hsp, List.mem_append, List.mem_singleton] at hx
          rcases hx with hdl | rfl
          · exact chainAllLt p.arrows (fib_isAdm_chain p.adm) x hdl
          · have hne' : p.arrows.getLast hne ≠ lastArr := fun he =>
              h (by rw [List.getLast?_eq_some_getLast hne, he])
            have h1 := (p.arrows.getLast hne).2
            have h2 : (p.arrows.getLast hne).1 ≠ n := fun hv => hne' (Fin.ext hv)
            omega
        let hul := unliftAdm p.arrows p.adm hlt
        Sum.inl ⟨p.start, hul.choose, hul.choose_spec.2⟩
  let bwd : (fibonacciQuiver n).AdmPath ⊕
        {p : (fibonacciQuiver n).AdmPath // p.start = ⟨(n + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩} →
      (fibonacciQuiver (n + 1)).AdmPath
    | Sum.inl p => ⟨p.start, p.arrows.map Fin.castSucc, liftAdm p.adm⟩
    | Sum.inr ⟨p, hps⟩ =>
      ⟨⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩,
        p.arrows.map Fin.castSucc ++ [lastArr], appendLast p hps⟩
  have mapInj : Function.Injective (List.map (Fin.castSucc (n := n))) :=
    List.map_injective_iff.mpr (Fin.castSucc_injective n)
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun p => by
        by_cases h : p.arrows.getLast? = some lastArr
        · have hne : p.arrows ≠ [] := fun hn => by simp [hn] at h
          have hsp : p.arrows = p.arrows.dropLast ++ [lastArr] := by
            have h1 := (List.dropLast_append_getLast hne).symm
            have h2 : p.arrows.getLast hne = lastArr :=
              Option.some.inj (by rwa [← List.getLast?_eq_some_getLast hne])
            exact h2 ▸ h1
          have hs : p.start = ⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ :=
            QuadMonomialQuiver.isAdm_start_eq_last_src p.adm h
          have hps :=
            QuadMonomialQuiver.isAdm_prefix_suffix p.arrows.dropLast [lastArr] (hsp ▸ p.adm)
          have hlt : ∀ x ∈ p.arrows.dropLast, x.1 < n :=
            chainAllLt p.arrows (fib_isAdm_chain p.adm)
          have hul := (unliftAdm p.arrows.dropLast hps.choose_spec.1 hlt).choose_spec.1
          refine QuadMonomialQuiver.AdmPath.ext ?_ ?_
          · simp [fwd, bwd, h, hs]
          · dsimp only [fwd, bwd]; rw [dif_pos h]
            exact (congr_arg (fun l => l ++ [lastArr]) hul).trans hsp.symm
        · have hlt : ∀ x ∈ p.arrows, x.1 < n := fun x hx => by
            have hne : p.arrows ≠ [] := List.ne_nil_of_mem hx
            have hsp := (List.dropLast_append_getLast hne).symm
            rw [hsp, List.mem_append, List.mem_singleton] at hx
            rcases hx with hdl | rfl
            · exact chainAllLt p.arrows (fib_isAdm_chain p.adm) x hdl
            · have hne' : p.arrows.getLast hne ≠ lastArr := fun he =>
                h (by rw [List.getLast?_eq_some_getLast hne, he])
              have h1 := (p.arrows.getLast hne).2
              have h2 : (p.arrows.getLast hne).1 ≠ n := fun hv => hne' (Fin.ext hv)
              omega
          refine QuadMonomialQuiver.AdmPath.ext ?_ ?_
          · simp [fwd, bwd, h]
          · dsimp only [fwd, bwd]; rw [dif_neg h]
            exact (unliftAdm p.arrows p.adm hlt).choose_spec.1
      right_inv := fun s => by
        rcases s with p | ⟨p, hps⟩
        · let q : (fibonacciQuiver (n + 1)).AdmPath :=
            ⟨p.start, p.arrows.map Fin.castSucc, liftAdm p.adm⟩
          have hnot : q.arrows.getLast? ≠ some lastArr := fun h => by
            obtain ⟨a, _, ha⟩ := List.mem_map.mp (List.mem_of_getLast? h)
            exact absurd (congr_arg Fin.val ha) (ne_of_lt a.2)
          change fwd q = Sum.inl p
          dsimp only [fwd]; rw [dif_neg hnot]; congr 1
          have hltq : ∀ x ∈ q.arrows, x.1 < n := fun x hx => by
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact a.2
          exact QuadMonomialQuiver.AdmPath.ext rfl
            (mapInj (unliftAdm q.arrows q.adm hltq).choose_spec.1)
        · let q : (fibonacciQuiver (n + 1)).AdmPath :=
            ⟨⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩,
              p.arrows.map Fin.castSucc ++ [lastArr], appendLast p hps⟩
          have hlast : q.arrows.getLast? = some lastArr := by simp [q]
          have hdl : q.arrows.dropLast = p.arrows.map Fin.castSucc := by simp [q]
          change fwd q = Sum.inr ⟨p, hps⟩
          dsimp only [fwd]; rw [dif_pos hlast]; congr 1; apply Subtype.ext
          have hne : q.arrows ≠ [] := fun hn => by simp [hn] at hlast
          have hsp : q.arrows = q.arrows.dropLast ++ [lastArr] := by
            have h1 := (List.dropLast_append_getLast hne).symm
            have h2 : q.arrows.getLast hne = lastArr :=
              Option.some.inj (by rwa [← List.getLast?_eq_some_getLast hne])
            exact h2 ▸ h1
          have hps' :=
            QuadMonomialQuiver.isAdm_prefix_suffix q.arrows.dropLast [lastArr] (hsp ▸ q.adm)
          have hlt' : ∀ x ∈ q.arrows.dropLast, x.1 < n :=
            chainAllLt q.arrows (fib_isAdm_chain q.adm)
          exact QuadMonomialQuiver.AdmPath.ext
            (hps'.choose_spec.2.2.1.trans hps.symm)
            (mapInj ((unliftAdm q.arrows.dropLast hps'.choose_spec.1 hlt').choose_spec.1.trans
              hdl)) }

private theorem fib_cartan_step (n : ℕ) (u v : Fin 2) :
    (fibonacciQuiver (n + 1)).cartanMatrix u v =
      (fibonacciQuiver n).cartanMatrix u v +
        if v = ⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ then
          (fibonacciQuiver n).cartanMatrix u ⟨(n + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩
        else 0 := by
  let v1 : Fin 2 := ⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩
  let v2 : Fin 2 := ⟨(n + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩
  let S := (fibonacciQuiver n).AdmPath ⊕ {p : (fibonacciQuiver n).AdmPath // p.start = v2}
  let g : S → (fibonacciQuiver (n + 1)).AdmPath := (fibPathStepEquiv n).symm
  have hg_start_inl : ∀ p, (g (Sum.inl p)).start = p.start := fun _ => rfl
  have hg_start_inr : ∀ p h, (g (Sum.inr ⟨p, h⟩)).start = v1 := fun _ _ => rfl
  have hg_tgt_inl : ∀ p, (g (Sum.inl p)).target = p.target := fun ⟨s, l, h⟩ => by
    cases l with
    | nil => rfl
    | cons a rs =>
      change (fibonacciQuiver (n + 1)).tgt a.castSucc = (fibonacciQuiver n).tgt a
      rfl
  have hg_tgt_inr : ∀ p h, (g (Sum.inr ⟨p, h⟩)).target = p.target := fun ⟨s, l, hadm⟩ h => by
    cases l with
    | nil =>
      change (fibonacciQuiver (n + 1)).tgt ⟨n, Nat.lt_succ_self n⟩ = s
      exact h.symm
    | cons a rs =>
      change (fibonacciQuiver (n + 1)).tgt a.castSucc = (fibonacciQuiver n).tgt a
      rfl
  have _ := Fintype.ofFinite (fibonacciQuiver n).AdmPath
  have _ := Fintype.ofFinite (fibonacciQuiver (n + 1)).AdmPath
  by_cases hv : v = v1
  · subst hv
    rw [if_pos rfl]
    simp only [QuadMonomialQuiver.cartanMatrix, ← Nat.cast_add]
    congr 1
    let mapFn : {p : (fibonacciQuiver n).AdmPath // p.start = v1 ∧ p.target = u} ⊕
          {p : (fibonacciQuiver n).AdmPath // p.start = v2 ∧ p.target = u} →
        {q : (fibonacciQuiver (n + 1)).AdmPath // q.start = v1 ∧ q.target = u}
      | Sum.inl ⟨p, hs, ht⟩ => ⟨g (Sum.inl p), (hg_start_inl p).trans hs, (hg_tgt_inl p).trans ht⟩
      | Sum.inr ⟨p, hs, ht⟩ =>
        ⟨g (Sum.inr ⟨p, hs⟩), hg_start_inr p hs, (hg_tgt_inr p hs).trans ht⟩
    have hbij : Function.Bijective mapFn :=
      ⟨fun x y hxy => by
        rcases x with ⟨p, _, _⟩ | ⟨p, hp, _⟩ <;> rcases y with ⟨q, _, _⟩ | ⟨q, hq, _⟩
        · cases Sum.inl.inj ((fibPathStepEquiv n).symm.injective (congr_arg Subtype.val hxy)); rfl
        · cases (fibPathStepEquiv n).symm.injective (congr_arg Subtype.val hxy)
        · cases (fibPathStepEquiv n).symm.injective (congr_arg Subtype.val hxy)
        · have hinj := Subtype.ext_iff.mp
            (Sum.inr.inj ((fibPathStepEquiv n).symm.injective (congr_arg Subtype.val hxy)))
          dsimp only at hinj; subst hinj; rfl,
      fun ⟨q, hqs, hqt⟩ => by
        obtain ⟨x, rfl⟩ := (fibPathStepEquiv n).symm.surjective q
        rcases x with p | ⟨p, hps⟩
        · exact ⟨Sum.inl ⟨p, (hg_start_inl p).symm.trans hqs, (hg_tgt_inl p).symm.trans hqt⟩, rfl⟩
        · exact ⟨Sum.inr ⟨p, hps, (hg_tgt_inr p hps).symm.trans hqt⟩, rfl⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective mapFn hbij), Nat.card_sum]
  · rw [if_neg hv, add_zero]
    simp only [QuadMonomialQuiver.cartanMatrix]
    congr 1
    let mapFn : {p : (fibonacciQuiver n).AdmPath // p.start = v ∧ p.target = u} →
        {q : (fibonacciQuiver (n + 1)).AdmPath // q.start = v ∧ q.target = u} :=
      fun ⟨p, hs, ht⟩ => ⟨g (Sum.inl p), (hg_start_inl p).trans hs, (hg_tgt_inl p).trans ht⟩
    have hbij : Function.Bijective mapFn :=
      ⟨fun ⟨p, _, _⟩ ⟨q, _, _⟩ hxy => by
        cases Sum.inl.inj ((fibPathStepEquiv n).symm.injective (congr_arg Subtype.val hxy)); rfl,
      fun ⟨q, hqs, hqt⟩ => by
        obtain ⟨x, rfl⟩ := (fibPathStepEquiv n).symm.surjective q
        rcases x with p | ⟨p, hps⟩
        · exact ⟨⟨p, (hg_start_inl p).symm.trans hqs, (hg_tgt_inl p).symm.trans hqt⟩, rfl⟩
        · exact absurd (hqs.symm.trans (hg_start_inr p hps)) hv⟩
    rw [← Nat.card_congr (Equiv.ofBijective mapFn hbij)]

private theorem fib_start_card (n : ℕ) (v : Fin 2) :
    Nat.card {p : (fibonacciQuiver n).AdmPath // p.start = v} =
      if v = ⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ then Nat.fib (n + 1) else Nat.fib (n + 2) := by
  induction n generalizing v with
  | zero =>
    let e0 : {p : (fibonacciQuiver 0).AdmPath // p.start = v} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨v, [], .nil v⟩, rfl⟩
        left_inv := fun ⟨⟨s, l, h⟩, hs⟩ => Subtype.ext (by
          cases l with
          | nil => exact QuadMonomialQuiver.AdmPath.ext hs.symm rfl
          | cons a _ => exact Fin.elim0 a)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e0, Nat.card_unique]
    fin_cases v <;> rfl
  | succ n ih =>
    let v1 : Fin 2 := ⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩
    let v2 : Fin 2 := ⟨(n + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩
    have hv12 : v1 ≠ v2 := fun h => by
      have : (n + 1) % 2 = (n + 2) % 2 := congr_arg Fin.val h
      omega
    have _ := Fintype.ofFinite (fibonacciQuiver n).AdmPath
    have _ := Fintype.ofFinite (fibonacciQuiver (n + 1)).AdmPath
    have hcart : ∀ (m : ℕ) (w : Fin 2),
        (Nat.card {p : (fibonacciQuiver m).AdmPath // p.start = w} : ℤ) =
          (fibonacciQuiver m).cartanMatrix 0 w + (fibonacciQuiver m).cartanMatrix 1 w := by
      intro m w
      have _ := Fintype.ofFinite (fibonacciQuiver m).AdmPath
      simp only [QuadMonomialQuiver.cartanMatrix, ← Nat.cast_add]
      congr 1
      let es : {p : (fibonacciQuiver m).AdmPath // p.start = w} ≃
          {p : (fibonacciQuiver m).AdmPath // p.start = w ∧ p.target = 0} ⊕
            {p : (fibonacciQuiver m).AdmPath // p.start = w ∧ p.target = 1} :=
        { toFun := fun ⟨p, hp⟩ =>
            if ht : p.target = 0 then Sum.inl ⟨p, hp, ht⟩
            else Sum.inr ⟨p, hp, by have := p.target.2; exact Fin.ext (by
              have : p.target.1 ≠ 0 := fun h => ht (Fin.ext h); omega)⟩
          invFun := fun s => match s with
            | Sum.inl ⟨p, hp, _⟩ => ⟨p, hp⟩
            | Sum.inr ⟨p, hp, _⟩ => ⟨p, hp⟩
          left_inv := fun ⟨p, hp⟩ => by dsimp only; split_ifs <;> rfl
          right_inv := fun s => by
            rcases s with ⟨p, hp, ht⟩ | ⟨p, hp, ht⟩
            · simp [ht]
            · have : p.target ≠ 0 := fun h =>
                absurd (congr_arg Fin.val (ht.symm.trans h)) (by omega)
              simp [this] }
      rw [Nat.card_congr es, Nat.card_sum]
    have hstep_int : (Nat.card {p : (fibonacciQuiver (n + 1)).AdmPath // p.start = v} : ℤ) =
        (Nat.card {p : (fibonacciQuiver n).AdmPath // p.start = v} : ℤ) +
          if v = v1 then
            (Nat.card {p : (fibonacciQuiver n).AdmPath // p.start = v2} : ℤ) else 0 := by
      rw [hcart (n + 1) v, fib_cartan_step n 0 v, fib_cartan_step n 1 v, hcart n v]
      by_cases hv : v = v1
      · simp only [v1, v2] at hv ⊢
        rw [if_pos hv, if_pos hv, if_pos hv, hcart n v2]
        ring
      · simp only [v1, v2] at hv ⊢
        rw [if_neg hv, if_neg hv, if_neg hv]
        ring
    by_cases hv : v = v2
    · rw [hv, if_pos rfl]
      have hne : v2 ≠ v1 := hv12.symm
      rw [hv, if_neg hne, add_zero] at hstep_int
      have hnat : Nat.card {p : (fibonacciQuiver (n + 1)).AdmPath // p.start = v2} =
          Nat.card {p : (fibonacciQuiver n).AdmPath // p.start = v2} := by exact_mod_cast hstep_int
      rw [hnat, ih v2, if_neg hne]
    · rw [if_neg hv]
      have hvv1 : v = v1 := by fin_cases v <;> simp only [v1, v2, Fin.ext_iff] at hv ⊢ <;> omega
      rw [hvv1, if_pos rfl] at hstep_int
      have hnat : Nat.card {p : (fibonacciQuiver (n + 1)).AdmPath // p.start = v1} =
          Nat.card {p : (fibonacciQuiver n).AdmPath // p.start = v1} +
            Nat.card {p : (fibonacciQuiver n).AdmPath // p.start = v2} := by
        exact_mod_cast hstep_int
      rw [hvv1, hnat, ih v1, ih v2, if_pos rfl, if_neg hv12.symm, ← Nat.fib_add_two]

private theorem fib_admPath_card (n : ℕ) :
    Nat.card (fibonacciQuiver n).AdmPath = Nat.fib (n + 3) := by
  have _ := Fintype.ofFinite (fibonacciQuiver n).AdmPath
  let e : (fibonacciQuiver n).AdmPath ≃
      {p : (fibonacciQuiver n).AdmPath // p.start = 0} ⊕
        {p : (fibonacciQuiver n).AdmPath // p.start = 1} :=
    { toFun := fun p =>
        if hs : p.start = 0 then Sum.inl ⟨p, hs⟩
        else Sum.inr ⟨p, Fin.ext (by
          have h1 := p.start.2
          have h2 : p.start.1 ≠ 0 := fun h => hs (Fin.ext h)
          omega)⟩
      invFun := fun s => match s with | Sum.inl p => p.1 | Sum.inr p => p.1
      left_inv := fun p => by dsimp only; split_ifs <;> rfl
      right_inv := fun s => by
        rcases s with ⟨p, hs⟩ | ⟨p, hs⟩
        · simp [hs]
        · have : p.start ≠ 0 := fun h =>
                absurd (congr_arg Fin.val (hs.symm.trans h)) (by omega)
          simp [this] }
  rw [Nat.card_congr e, Nat.card_sum, fib_start_card n 0, fib_start_card n 1]
  by_cases h0 : (0 : Fin 2) = ⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩
  · have h1 : (1 : Fin 2) ≠ ⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ := by
      intro h; exact absurd (congr_arg Fin.val (h0.trans h.symm)) (by omega)
    rw [if_pos h0, if_neg h1, ← Nat.fib_add_two]
  · have h1 : (1 : Fin 2) = ⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ :=
      Fin.ext (by simp only [Fin.ext_iff, Fin.val_zero] at h0; simp; omega)
    rw [if_neg h0, if_pos h1, add_comm, ← Nat.fib_add_two]

private theorem fib_target_one_card (n : ℕ) :
    Nat.card {p : (fibonacciQuiver n).AdmPath // p.target = 1} = Nat.fib (n + 1) := by
  induction n with
  | zero =>
    let e0 : {p : (fibonacciQuiver 0).AdmPath // p.target = 1} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨1, [], .nil 1⟩, rfl⟩
        left_inv := fun ⟨⟨s, l, h⟩, ht⟩ => Subtype.ext (by
          cases l with
          | nil => exact QuadMonomialQuiver.AdmPath.ext ht.symm rfl
          | cons a _ => exact Fin.elim0 a)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e0, Nat.card_unique]; simp
  | succ n ih =>
    have _ := Fintype.ofFinite (fibonacciQuiver n).AdmPath
    have _ := Fintype.ofFinite (fibonacciQuiver (n + 1)).AdmPath
    have hrow : ∀ m : ℕ,
        (Nat.card {p : (fibonacciQuiver m).AdmPath // p.target = 1} : ℤ) =
          (fibonacciQuiver m).cartanMatrix 1 0 + (fibonacciQuiver m).cartanMatrix 1 1 := fun m => by
      have _ := Fintype.ofFinite (fibonacciQuiver m).AdmPath
      simp only [QuadMonomialQuiver.cartanMatrix, ← Nat.cast_add]
      congr 1
      let es : {p : (fibonacciQuiver m).AdmPath // p.target = 1} ≃
          {p : (fibonacciQuiver m).AdmPath // p.start = 0 ∧ p.target = 1} ⊕
            {p : (fibonacciQuiver m).AdmPath // p.start = 1 ∧ p.target = 1} :=
        { toFun := fun ⟨p, ht⟩ =>
            if hs : p.start = 0 then Sum.inl ⟨p, hs, ht⟩
            else Sum.inr ⟨p, Fin.ext (by
              have := p.start.2; have : p.start.1 ≠ 0 := fun h => hs (Fin.ext h); omega), ht⟩
          invFun := fun s => match s with
            | Sum.inl ⟨p, _, ht⟩ => ⟨p, ht⟩
            | Sum.inr ⟨p, _, ht⟩ => ⟨p, ht⟩
          left_inv := fun ⟨p, _⟩ => by dsimp only; split_ifs <;> rfl
          right_inv := fun s => by
            rcases s with ⟨p, hs, _⟩ | ⟨p, hs, _⟩
            · simp [hs]
            · have : p.start ≠ 0 := fun h =>
                absurd (congr_arg Fin.val (hs.symm.trans h)) (by omega)
              simp [this] }
      rw [Nat.card_congr es, Nat.card_sum]
    have hmat' : ∀ m : ℕ,
        (fibonacciQuiver m).cartanMatrix 1 0 =
          (if m % 2 = 0 then (if m = 0 then 0 else Nat.fib m) else Nat.fib (m - 1) : ℕ) ∧
        (fibonacciQuiver m).cartanMatrix 1 1 =
          (if m % 2 = 0 then (if m = 0 then 1 else Nat.fib (m - 1)) else Nat.fib m : ℕ) := by
      intro m
      induction m with
      | zero =>
        refine ⟨?_, ?_⟩
        · change (Nat.card {p : (fibonacciQuiver 0).AdmPath // p.start = 0 ∧ p.target = 1} : ℤ) = 0
          have _ : IsEmpty {p : (fibonacciQuiver 0).AdmPath // p.start = 0 ∧ p.target = 1} :=
            ⟨fun ⟨⟨_, l, _⟩, hs, ht⟩ => by
              cases l with
              | nil => cases hs.symm.trans ht
              | cons a _ => exact Fin.elim0 a⟩
          simp
        · change (Nat.card {p : (fibonacciQuiver 0).AdmPath // p.start = 1 ∧ p.target = 1} : ℤ) = 1
          let eu : {p : (fibonacciQuiver 0).AdmPath // p.start = 1 ∧ p.target = 1} ≃ Unit :=
            { toFun := fun _ => ()
              invFun := fun _ => ⟨⟨1, [], .nil 1⟩, rfl, rfl⟩
              left_inv := fun ⟨⟨_, l, _⟩, hs, _⟩ => Subtype.ext (by
                cases l with
                | nil => exact QuadMonomialQuiver.AdmPath.ext hs.symm rfl
                | cons a _ => exact Fin.elim0 a)
              right_inv := fun _ => rfl }
          rw [Nat.card_congr eu, Nat.card_unique]; simp
      | succ m ihm =>
        rw [fib_cartan_step m 1 0, fib_cartan_step m 1 1]
        by_cases hpar : m % 2 = 0
        · have hv0 : (0 : Fin 2) ≠ ⟨(m + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega
          have hv1 : (1 : Fin 2) = ⟨(m + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ :=
            Fin.ext (by dsimp; omega)
          have hv2 : (⟨(m + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ : Fin 2) = 0 :=
            Fin.ext (by dsimp; omega)
          have hpar1 : (m + 1) % 2 ≠ 0 := by omega
          rw [if_neg hv0, if_pos hv1, hv2, add_zero, ihm.1, ihm.2,
            if_pos hpar, if_pos hpar, if_neg hpar1, if_neg hpar1]
          cases m with
          | zero => simp
          | succ k =>
            have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
            have hk2 : k ≠ 0 := by omega
            cases k with
            | zero => omega
            | succ r =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← Nat.cast_add]
              refine ⟨trivial, ?_⟩
              norm_cast; exact (Nat.fib_add_two (n := r + 1)).symm
        · have hv0 : (0 : Fin 2) = ⟨(m + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ :=
            Fin.ext (by dsimp; omega)
          have hv1 : (1 : Fin 2) ≠ ⟨(m + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega
          have hv2 : (⟨(m + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ : Fin 2) = 1 :=
            Fin.ext (by dsimp; omega)
          have hpar1 : (m + 1) % 2 = 0 := by omega
          rw [if_pos hv0, if_neg hv1, hv2, add_zero, ihm.1, ihm.2,
            if_neg hpar, if_neg hpar, if_pos hpar1, if_pos hpar1]
          cases m with
          | zero => omega
          | succ k =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← Nat.cast_add]
            exact ⟨by norm_cast; rw [← Nat.fib_add_two], trivial⟩
    have hm := hmat' (n + 1)
    have hsum : (Nat.card {p : (fibonacciQuiver (n + 1)).AdmPath // p.target = 1} : ℤ) =
        (Nat.fib (n + 2) : ℤ) := by
      rw [hrow (n + 1), hm.1, hm.2]
      by_cases hp : (n + 1) % 2 = 0
      · simp only [hp, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, ← Nat.cast_add]
        rw [add_comm, ← Nat.fib_add_two]
      · simp only [hp, ↓reduceIte, Nat.add_sub_cancel, ← Nat.cast_add, ← Nat.fib_add_two]
    exact_mod_cast hsum

/-- Unit Cartan determinant for every Fibonacci quiver `fibonacciQuiver n`. -/
theorem fibonacciQuiver_cartan_det (n : ℕ) :
    (fibonacciQuiver n).cartanMatrix.det = 1 := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_two]
    have hdiag : ∀ v : Fin 2, (fibonacciQuiver 0).cartanMatrix v v = 1 := fun v => by
      dsimp [QuadMonomialQuiver.cartanMatrix]
      let eu : {p : (fibonacciQuiver 0).AdmPath // p.start = v ∧ p.target = v} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨⟨v, [], .nil v⟩, rfl, rfl⟩
          left_inv := fun ⟨⟨_, l, _⟩, hs, _⟩ => Subtype.ext (by
            cases l with
            | nil => exact QuadMonomialQuiver.AdmPath.ext hs.symm rfl
            | cons a _ => exact Fin.elim0 a)
          right_inv := fun _ => rfl }
      rw [Nat.card_congr eu, Nat.card_unique]; simp
    have hoff : ∀ u v : Fin 2, u ≠ v → (fibonacciQuiver 0).cartanMatrix u v = 0 :=
      fun u v huv => by
        dsimp [QuadMonomialQuiver.cartanMatrix]
        have _ : IsEmpty {p : (fibonacciQuiver 0).AdmPath // p.start = v ∧ p.target = u} :=
          ⟨fun ⟨⟨_, l, _⟩, hs, ht⟩ => by
            cases l with
            | nil => exact huv (ht.symm.trans hs)
            | cons a _ => exact Fin.elim0 a⟩
        simp
    rw [hdiag 0, hdiag 1, hoff 0 1 (by intro h; cases h), hoff 1 0 (by intro h; cases h)]
    ring
  | succ n ih =>
    rw [Matrix.det_fin_two] at ih ⊢
    rw [fib_cartan_step n 0 0, fib_cartan_step n 0 1,
      fib_cartan_step n 1 0, fib_cartan_step n 1 1]
    by_cases h0 : (0 : Fin 2) = ⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩
    · have h1 : (1 : Fin 2) ≠ ⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ := by
        intro h; exact absurd (congr_arg Fin.val (h0.trans h.symm)) (by omega)
      have hv2 : (⟨(n + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ : Fin 2) = 1 :=
        Fin.ext (by have := congr_arg Fin.val h0; dsimp at this ⊢; omega)
      rw [if_pos h0, if_pos h0, if_neg h1, if_neg h1, hv2, ← ih]
      ring
    · have h1 : (1 : Fin 2) = ⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ :=
        Fin.ext (by have : 0 ≠ (n + 1) % 2 := fun h => h0 (Fin.ext h); dsimp; omega)
      have hv2 : (⟨(n + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ : Fin 2) = 0 :=
        Fin.ext (by have := congr_arg Fin.val h1; dsimp at this ⊢; omega)
      rw [if_neg h0, if_neg h0, if_pos h1, if_pos h1, hv2, ← ih]
      ring

/-- Homological and structural package for the Fibonacci two-vertex algebra
`(fibonacciQuiver n).Alg k`: connected, split-basic, `finrank = F_{n + 3}` (with `F_0 = 0`,
`F_1 = 1`), `det C = 1`, `globalDimension A = globalDimension Aᵐᵒᵖ = n`, left simple projective
dimensions `(n - 1, n)`, and both left and right simple projective-dimension sums equal to
`2 * n - 1`. -/
theorem fibonacciAlg_properties (k : Type u) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    IsConnectedRing ((fibonacciQuiver n).Alg k) ∧
      IsSplitBasicAlgebra k ((fibonacciQuiver n).Alg k) 2 ∧
      Module.finrank k ((fibonacciQuiver n).Alg k) = Nat.fib (n + 3) ∧
      (fibonacciQuiver n).cartanMatrix.det = 1 ∧
      globalDimension ((fibonacciQuiver n).Alg k) = n ∧
      globalDimension ((fibonacciQuiver n).Alg k)ᵐᵒᵖ = n ∧
      (∃ S : Fin 2 → ModuleCat.{u} ((fibonacciQuiver n).Alg k),
        IsCompleteSimpleFamily S ∧
          IsSimplePDTuple S (fun i => if i = 0 then n - 1 else n) ∧
          ∑ i : Fin 2, (if i = 0 then n - 1 else n) = 2 * n - 1) ∧
      (∃ S' : Fin 2 → ModuleCat.{u} ((fibonacciQuiver n).Alg k)ᵐᵒᵖ,
        IsCompleteSimpleFamily S' ∧
          ∃ p' : Fin 2 → ℕ, IsSimplePDTuple S' p' ∧ ∑ i : Fin 2, p' i = 2 * n - 1) := by
  have hL := QuadMonomialQuiver.master_pd_and_globalDimension (fibonacciQuiver n) k
    (fun m => n - 1 - m.1) (fun i => if i = 0 then n - 1 else n)
    (fun a b hba => by have := b.2; have := hba.1; omega)
    (fun a => by
      by_cases ha : a.1 + 1 < n
      · exact Or.inr ⟨⟨a.1 + 1, ha⟩, ⟨Nat.lt_succ_self a.1, by dsimp; omega⟩, by dsimp; omega⟩
      · exact Or.inl (by have := a.2; omega))
    (fun a => by
      split_ifs with h
      · have h0 : (a.1 + 1) % 2 = 0 := congr_arg Fin.val h
        have ha2 : a.1 < n := a.2; omega
      · have ha2 : a.1 < n := a.2; omega)
    (fun v => by
      fin_cases v
      · dsimp
        by_cases hn2 : 2 ≤ n
        · exact Or.inr ⟨⟨1, hn2⟩, Fin.ext (by simp [fibonacciQuiver]), by dsimp; omega⟩
        · exact Or.inl (by omega)
      · exact Or.inr ⟨⟨0, hn⟩, Fin.ext (by simp [fibonacciQuiver]), by dsimp; omega⟩)
  let pR : Fin 2 → ℕ := fun i =>
    if i = ⟨n % 2, Nat.mod_lt _ Nat.two_pos⟩ then n - 1 else n
  have _ : Finite (fibonacciQuiver n).opp.AdmPath :=
    Finite.of_equiv _ (QuadMonomialQuiver.AdmPath.revEquiv (fibonacciQuiver n))
  have hR := QuadMonomialQuiver.master_pd_and_globalDimension (fibonacciQuiver n).opp k
    (fun m => m.1) pR
    (fun a b hba => hba.1)
    (fun a => by
      cases ha : a.1 with
      | zero => exact Or.inl rfl
      | succ r =>
        have hr : r < n := by have := a.2; omega
        exact Or.inr ⟨⟨r, hr⟩,
          ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩)
    (fun a => by
      dsimp [pR, QuadMonomialQuiver.opp, fibonacciQuiver]
      split_ifs with h
      · have hv : (a.1 + 2) % 2 = n % 2 := congr_arg Fin.val h
        have ha2 := a.2
        omega
      · exact a.2)
    (fun v => by
      dsimp [pR]
      split_ifs with hv
      · by_cases hn2 : 2 ≤ n
        · refine Or.inr ⟨⟨n - 2, by omega⟩, Fin.ext ?_, by dsimp; omega⟩
          have hvv : v.1 = n % 2 := congr_arg Fin.val hv
          dsimp [QuadMonomialQuiver.opp, fibonacciQuiver]; omega
        · exact Or.inl (by omega)
      · refine Or.inr ⟨⟨n - 1, by omega⟩, Fin.ext ?_, by dsimp; omega⟩
        have hvv : v.1 ≠ n % 2 := fun h => hv (Fin.ext h)
        have hv2 := v.2
        dsimp [QuadMonomialQuiver.opp, fibonacciQuiver]; omega)
  have hglL : globalDimension ((fibonacciQuiver n).Alg k) = n :=
    hL.2.2 n (fun v => by split_ifs <;> omega) ⟨1, by simp⟩
  have hvR1 : ∃ v : Fin 2, pR v = n :=
    ⟨⟨(n + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩, if_neg fun h => by
      have := congr_arg Fin.val h; dsimp at this; omega⟩
  have hglR_opp : globalDimension ((fibonacciQuiver n).opp.Alg k) = n :=
    hR.2.2 n (fun v => by dsimp [pR]; split_ifs <;> omega) hvR1
  have hglR : globalDimension ((fibonacciQuiver n).Alg k)ᵐᵒᵖ = n :=
    (QuadMonomialQuiver.globalDimension_eq_of_ringEquiv
      (QuadMonomialQuiver.oppAlgEquiv (fibonacciQuiver n) k).toRingEquiv).trans hglR_opp
  obtain ⟨S', hS', hp'⟩ := QuadMonomialQuiver.simple_family_of_ringEquiv
    (QuadMonomialQuiver.oppAlgEquiv (fibonacciQuiver n) k).toRingEquiv hR.1 hR.2.1
  have hsumR : ∑ i : Fin 2, pR i = 2 * n - 1 := by
    rw [Fin.sum_univ_two]
    dsimp [pR]
    by_cases h0 : (0 : Fin 2) = ⟨n % 2, Nat.mod_lt _ Nat.two_pos⟩
    · have h1 : (1 : Fin 2) ≠ ⟨n % 2, Nat.mod_lt _ Nat.two_pos⟩ := fun h => by
        exact absurd (congr_arg Fin.val (h0.trans h.symm)) (by omega)
      rw [if_pos h0, if_neg h1]; omega
    · have h1 : (1 : Fin 2) = ⟨n % 2, Nat.mod_lt _ Nat.two_pos⟩ :=
        Fin.ext (by have : 0 ≠ n % 2 := fun h => h0 (Fin.ext h); dsimp; omega)
      rw [if_neg h0, if_pos h1]; omega
  exact ⟨QuadMonomialQuiver.isConnectedRing_alg _ (fibonacciQuiver_weaklyConnected hn) k,
    QuadMonomialQuiver.isSplitBasicAlgebra_alg _ k,
    (QuadMonomialQuiver.finrank_alg _ k).trans (fib_admPath_card n),
    fibonacciQuiver_cartan_det n, hglL, hglR,
    ⟨_, hL.1, hL.2.1, by rw [Fin.sum_univ_two]; simp; omega⟩,
    ⟨S', hS', pR, hp', hsumR⟩⟩

/-- **Sharp Fibonacci minimum-dimension and rigidity theorem for two-vertex quadratic-monomial
algebras**: for every field `k : Type u`, every `n ≥ 1`, every finite arrow type `E`, and every
two-vertex quadratic-monomial quiver `Q : QuadMonomialQuiver (Fin 2) E` with finitely many
admissible paths (equivalently finite-dimensional `Q.Alg k`) and `globalDimension (Q.Alg k) = n`,
we have `Nat.fib (n + 3) ≤ Module.finrank k (Q.Alg k)`, with equality if and only if `Q` is
quiver-relation isomorphic to `fibonacciQuiver n`. -/
theorem fibonacci_min_finrank_and_rigidity (k : Type u) [Field k] {n : ℕ} (hn : 1 ≤ n)
    {E : Type} [Finite E] (Q : QuadMonomialQuiver (Fin 2) E) [Finite Q.AdmPath]
    (hgl : globalDimension (Q.Alg k) = n) :
    Nat.fib (n + 3) ≤ Module.finrank k (Q.Alg k) ∧
      (Module.finrank k (Q.Alg k) = Nat.fib (n + 3) ↔
        Nonempty (QuadMonomialQuiver.Iso (fibonacciQuiver n) Q)) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hle_all := (globalDimension_le_nat_iff n).mp (le_of_eq hgl)
  have harrow_ne : ∀ a : E,
      ¬ Limits.IsZero (ModuleCat.of (Q.Alg k) (QuadMonomialQuiver.arrowSubmodule Q k a)) :=
    fun a hz => by
      have hsub : Subsingleton (QuadMonomialQuiver.arrowSubmodule Q k a) :=
        (ModuleCat.isZero_iff_subsingleton
          (M := ModuleCat.of (Q.Alg k) (QuadMonomialQuiver.arrowSubmodule Q k a))).mp hz
      let xa : Q.Alg k := Finsupp.single (ULift.up (Q.arrowPath a)) 1
      have hxa : xa ∈ QuadMonomialQuiver.arrowSubmodule Q k a := fun p hp => by
        simp only [xa, Finsupp.single_apply, ULift.up.injEq]
        exact if_neg fun h => hp (by simp [← h, QuadMonomialQuiver.arrowPath])
      exact (one_ne_zero (α := k)) (by
        simpa [xa] using congr_arg (fun z : Q.Alg k => z (ULift.up (Q.arrowPath a)))
          (congr_arg Subtype.val (hsub.elim ⟨xa, hxa⟩ 0)))
  have hdp_ex : ∀ a : E, ∃ d : ℕ, d < n ∧
      projectiveDimension (ModuleCat.of (Q.Alg k) (QuadMonomialQuiver.arrowSubmodule Q k a)) = d :=
    fun a => by
      have hv : HasProjectiveDimensionLT (QuadMonomialQuiver.vertexSimple Q k (Q.src a)) (n + 1) :=
        hle_all _
      have ha : HasProjectiveDimensionLT
          (ModuleCat.of (Q.Alg k) (QuadMonomialQuiver.arrowSubmodule Q k a)) n :=
        (QuadMonomialQuiver.vertex_hasPDLT_succ_iff Q k (Q.src a) n).mp hv a rfl
      have hle' : HasProjectiveDimensionLE
          (ModuleCat.of (Q.Alg k) (QuadMonomialQuiver.arrowSubmodule Q k a)) (n - 1) :=
        (show (n - 1) + 1 = n by omega) ▸ ha
      obtain ⟨d, hd, hdeq⟩ := projectiveDimension_eq_nat_of_bounds _ (harrow_ne a) (n - 1) hle'
      exact ⟨d, by omega, hdeq⟩
  let dp : E → ℕ := fun a => (hdp_ex a).choose
  have hdp_lt : ∀ a, dp a < n := fun a => (hdp_ex a).choose_spec.1
  have hdp_pd : ∀ a,
      projectiveDimension (ModuleCat.of (Q.Alg k) (QuadMonomialQuiver.arrowSubmodule Q k a)) =
        dp a := fun a => (hdp_ex a).choose_spec.2
  have hdp_rel : ∀ a b : E, Q.zeroRel b a → dp b < dp a := fun a b hba => by
    have ha : HasProjectiveDimensionLT
        (ModuleCat.of (Q.Alg k) (QuadMonomialQuiver.arrowSubmodule Q k a)) (dp a + 1) :=
      (projectiveDimension_le_iff _ (dp a)).mp (le_of_eq (hdp_pd a))
    have hb := (QuadMonomialQuiver.arrow_hasPDLT_succ_iff Q k a (dp a)).mp ha b hba
    have hlt : (dp b : WithBot ℕ∞) < (dp a : ℕ) := by
      rw [← hdp_pd b]; exact projectiveDimension_lt_iff.mpr hb
    exact_mod_cast hlt
  have hdp_step : ∀ a : E, ∀ d : ℕ, dp a = d + 1 → ∃ b : E, Q.zeroRel b a ∧ dp b = d := by
    intro a d had
    by_contra hno
    have hall : ∀ b : E, Q.zeroRel b a →
        HasProjectiveDimensionLT
          (ModuleCat.of (Q.Alg k) (QuadMonomialQuiver.arrowSubmodule Q k b)) d := fun b hba => by
      have h1 : dp b < d + 1 := had ▸ hdp_rel a b hba
      have h2 : dp b ≠ d := fun h => hno ⟨b, hba, h⟩
      rw [← projectiveDimension_lt_iff, hdp_pd b]
      exact_mod_cast (show dp b < d by omega)
    have ha : HasProjectiveDimensionLT
        (ModuleCat.of (Q.Alg k) (QuadMonomialQuiver.arrowSubmodule Q k a)) (d + 1) :=
      (QuadMonomialQuiver.arrow_hasPDLT_succ_iff Q k a d).mpr hall
    have hlt : (dp a : WithBot ℕ∞) < (d + 1 : ℕ) := by
      rw [← hdp_pd a]; exact projectiveDimension_lt_iff.mpr ha
    have : dp a < d + 1 := by exact_mod_cast hlt
    omega
  have htop : ∃ a : E, dp a = n - 1 := by
    by_contra hno
    have hfam : IsCompleteSimpleFamily (QuadMonomialQuiver.vertexSimple Q k) :=
      QuadMonomialQuiver.isCompleteSimpleFamily_vertexSimple Q k
    obtain ⟨p, hp, _⟩ := exists_simple_pd_tuple_of_globalDimension hgl hfam
    have _ : IsArtinianRing (Q.Alg k) :=
      QuadMonomialQuiver.isArtinianRing_of_finite_algebra k (Q.Alg k)
    obtain ⟨_, _, ⟨v, hv⟩, _⟩ := artinian_no_top_gap hn hgl hfam hp
    have hvlt : HasProjectiveDimensionLT (QuadMonomialQuiver.vertexSimple Q k v) n := by
      rw [show n = (n - 1) + 1 by omega, QuadMonomialQuiver.vertex_hasPDLT_succ_iff]
      intro a _
      have h1 := hdp_lt a
      have h2 : dp a ≠ n - 1 := fun h => hno ⟨a, h⟩
      rw [← projectiveDimension_lt_iff, hdp_pd a]
      exact_mod_cast (show dp a < n - 1 by omega)
    have hlt : (p v : WithBot ℕ∞) < (n : ℕ) := by
      rw [← hp v]; exact projectiveDimension_lt_iff.mpr hvlt
    have : p v < n := by exact_mod_cast hlt
    omega
  have hno_loop : ∀ a : E, Q.src a ≠ Q.tgt a := fun a hloop => by
    have hnr : ¬ Q.zeroRel a a := fun h => lt_irrefl (dp a) (hdp_rel a a h)
    obtain ⟨B, hB⟩ := QuadMonomialQuiver.hasPathBound_of_finite (Q := Q)
    have hpow : ∀ r : ℕ, Q.IsAdm (Q.src a) (List.replicate (r + 1) a) := fun r => by
      induction r with
      | zero => exact .single a
      | succ r ih => exact .cons hloop hnr ih
    have hle := hB ⟨Q.src a, List.replicate (B + 1) a, hpow B⟩
    simp at hle
  have hchain : ∃ f : Fin n → E,
      (∀ m : Fin n, dp (f m) = n - 1 - m.1) ∧
      (∀ m : ℕ, (hm : m + 1 < n) → Q.zeroRel (f ⟨m + 1, hm⟩) (f ⟨m, by omega⟩)) := by
    obtain ⟨a₀, ha₀⟩ := htop
    have hseq : ∀ r : ℕ, r < n →
        ∃ g : Fin (r + 1) → E,
          (∀ i : Fin (r + 1), dp (g i) = n - 1 - i.1) ∧
          (∀ i : ℕ, (hi : i + 1 < r + 1) → Q.zeroRel (g ⟨i + 1, hi⟩) (g ⟨i, by omega⟩)) := by
      intro r
      induction r with
      | zero =>
        intro _
        exact ⟨fun _ => a₀, fun i => by simp [Fin.eq_zero i, ha₀], fun _ hi => by omega⟩
      | succ r ih =>
        intro hr
        obtain ⟨g, hgdp, hgrel⟩ := ih (by omega)
        have hlast : dp (g ⟨r, Nat.lt_succ_self r⟩) = (n - 1 - (r + 1)) + 1 := by
          rw [hgdp]; dsimp; omega
        obtain ⟨b, hbg, hbdp⟩ := hdp_step _ _ hlast
        let g' : Fin (r + 2) → E := fun i =>
          if hi : i.1 < r + 1 then g ⟨i.1, hi⟩ else b
        refine ⟨g', fun i => ?_, fun i hi => ?_⟩
        · dsimp [g']
          split_ifs with hlt
          · exact hgdp ⟨i.1, hlt⟩
          · have : i.1 = r + 1 := by omega
            rw [this, hbdp]
        · dsimp [g']
          by_cases h1 : i + 1 < r + 1
          · rw [dif_pos h1, dif_pos (by omega)]
            exact hgrel i h1
          · have hir : i = r := by omega
            subst hir
            rw [dif_neg (Nat.lt_irrefl _), dif_pos (Nat.lt_succ_self _)]
            exact hbg
    obtain ⟨g, hgdp, hgrel⟩ := hseq (n - 1) (by omega)
    have hnk : n - 1 + 1 = n := by omega
    exact ⟨fun m => g ⟨m.1, by omega⟩, fun m => hgdp ⟨m.1, by omega⟩,
      fun m hm => hgrel m (by omega)⟩
  obtain ⟨f, hfdp, hfrel⟩ := hchain
  have hfinj : Function.Injective f := fun i j hij => Fin.ext (by
    have h1 := hfdp i; have h2 := hfdp j
    rw [hij] at h1
    have := i.2; have := j.2; omega)
  let σ : Fin 2 ≃ Fin 2 :=
    if Q.src (f ⟨0, hn⟩) = 1 then Equiv.refl (Fin 2) else Equiv.swap 0 1
  have hσ0 : σ 1 = Q.src (f ⟨0, hn⟩) := by
    dsimp [σ]
    split_ifs with h
    · exact h.symm
    · have hv := (Q.src (f ⟨0, hn⟩)).2
      have hne : (Q.src (f ⟨0, hn⟩)).1 ≠ 1 := fun he => h (Fin.ext he)
      exact Fin.ext (by change (0 : ℕ) = _; omega)
  have hf_st : ∀ m : Fin n,
      Q.src (f m) = σ ((fibonacciQuiver n).src m) ∧
      Q.tgt (f m) = σ ((fibonacciQuiver n).tgt m) := by
    have hfin2_other : ∀ x y : Fin 2, x ≠ y → ∀ z : Fin 2, z ≠ y → x = z :=
      fun x y hxy z hzy => by
        fin_cases x <;> fin_cases y <;> fin_cases z <;>
          first | rfl | exact absurd rfl hxy | exact absurd rfl hzy
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      have hs : Q.src (f ⟨0, hm⟩) = σ 1 := hσ0.symm
      refine ⟨hs, hfin2_other _ (Q.src (f ⟨0, hm⟩)) (hno_loop _).symm _ ?_⟩
      rw [hs]; exact σ.injective.ne fun h => by
        have h' : ((fibonacciQuiver n).tgt ⟨0, hm⟩).1 = 1 := congr_arg Fin.val h
        dsimp [fibonacciQuiver] at h'; omega
    | succ m ih =>
      obtain ⟨ihs, iht⟩ := ih (by omega)
      have hs : Q.src (f ⟨m + 1, hm⟩) = σ ((fibonacciQuiver n).src ⟨m + 1, hm⟩) :=
        (Q.zeroRel_composable (hfrel m hm)).trans iht
      refine ⟨hs, hfin2_other _ (Q.src (f ⟨m + 1, hm⟩)) (hno_loop _).symm _ ?_⟩
      rw [hs]
      exact σ.injective.ne fun h => by
        have h' : ((fibonacciQuiver n).tgt ⟨m + 1, hm⟩).1 =
            ((fibonacciQuiver n).src ⟨m + 1, hm⟩).1 := congr_arg Fin.val h
        dsimp [fibonacciQuiver] at h'; omega
  have hf_not_rel : ∀ i j : Fin n,
      (fibonacciQuiver n).src i = (fibonacciQuiver n).tgt j →
      ¬ (fibonacciQuiver n).zeroRel i j → ¬ Q.zeroRel (f i) (f j) := fun i j hsc hnr hq => by
    have hsc' : (i.1 + 1) % 2 = (j.1 + 2) % 2 := congr_arg Fin.val hsc
    have hpar : i.1 % 2 ≠ j.1 % 2 := by omega
    have hij : i.1 < j.1 := by
      have : ¬ j.1 < i.1 := fun h => hnr ⟨h, hpar⟩
      omega
    have hdp := hdp_rel (f j) (f i) hq
    rw [hfdp i, hfdp j] at hdp
    have := i.2; have := j.2; omega
  have mapAdm : ∀ {s : Fin 2} {l : List (Fin n)},
      (fibonacciQuiver n).IsAdm s l → Q.IsAdm (σ s) (l.map f) := by
    intro s l h
    induction h with
    | nil v => exact .nil (σ v)
    | single a => exact (hf_st a).1 ▸ .single (f a)
    | @cons s a b rest hsc hnr _ ih =>
      have hscQ : Q.src (f a) = Q.tgt (f b) := by
        rw [(hf_st a).1, (hf_st b).2, hsc]
      exact .cons hscQ (hf_not_rel a b hsc hnr) ih
  let emb : (fibonacciQuiver n).AdmPath → Q.AdmPath := fun p =>
    ⟨σ p.start, p.arrows.map f, mapAdm p.adm⟩
  have hemb_inj : Function.Injective emb := fun p q hpq =>
    QuadMonomialQuiver.AdmPath.ext
      (σ.injective (congr_arg QuadMonomialQuiver.AdmPath.start hpq))
      (List.map_injective_iff.mpr hfinj (congr_arg QuadMonomialQuiver.AdmPath.arrows hpq))
  have _ : Fintype (fibonacciQuiver n).AdmPath := Fintype.ofFinite _
  have _ : Fintype Q.AdmPath := Fintype.ofFinite _
  have hfr_eq : Module.finrank k (Q.Alg k) = Nat.card Q.AdmPath :=
    QuadMonomialQuiver.finrank_alg Q k
  have hfib_eq : Nat.fib (n + 3) = Nat.card (fibonacciQuiver n).AdmPath :=
    (fib_admPath_card n).symm
  have hbound : Nat.fib (n + 3) ≤ Module.finrank k (Q.Alg k) := by
    rw [hfib_eq, hfr_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective emb hemb_inj
  refine ⟨hbound, ?_⟩
  constructor
  · intro heq
    have hcard : Fintype.card (fibonacciQuiver n).AdmPath = Fintype.card Q.AdmPath := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hfib_eq, ← hfr_eq, heq]
    have hemb_bij : Function.Bijective emb :=
      (Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, hcard⟩
    have hfsurj : Function.Surjective f := fun e => by
      obtain ⟨p, hp⟩ := hemb_bij.2 (Q.arrowPath e)
      have harr : p.arrows.map f = [e] := congr_arg QuadMonomialQuiver.AdmPath.arrows hp
      cases hl : p.arrows with
      | nil => simp [hl] at harr
      | cons a rs =>
        rw [hl, List.map_cons, List.cons.injEq] at harr
        exact ⟨a, harr.1⟩
    let fe : Fin n ≃ E := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
    refine ⟨{
      vertEquiv := σ
      arrowEquiv := fe
      map_src := fun m => (hf_st m).1
      map_tgt := fun m => (hf_st m).2
      map_zeroRel := fun a b => by
        constructor
        · intro hq
          have hscQ : Q.src (f a) = Q.tgt (f b) := Q.zeroRel_composable hq
          have hsc : (fibonacciQuiver n).src a = (fibonacciQuiver n).tgt b := by
            apply σ.injective
            rw [← (hf_st a).1, ← (hf_st b).2, hscQ]
          by_contra hnr
          exact hf_not_rel a b hsc hnr hq
        · intro hfib
          by_contra hnrQ
          have hsc : (fibonacciQuiver n).src a = (fibonacciQuiver n).tgt b :=
            (fibonacciQuiver n).zeroRel_composable hfib
          have hscQ : Q.src (f a) = Q.tgt (f b) := by
            rw [(hf_st a).1, (hf_st b).2, hsc]
          let q2 : Q.AdmPath := ⟨Q.src (f b), [f a, f b], .cons hscQ hnrQ (.single (f b))⟩
          obtain ⟨p, hp⟩ := hemb_bij.2 q2
          have harr : p.arrows.map f = [f a, f b] := congr_arg QuadMonomialQuiver.AdmPath.arrows hp
          rcases p with ⟨sp, lp, hpadm⟩
          cases lp with
          | nil => simp at harr
          | cons x xs =>
            cases xs with
            | nil => simp at harr
            | cons y ys =>
              cases ys with
              | nil =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at harr
                have hxa : x = a := hfinj harr.1
                have hyb : y = b := hfinj harr.2
                subst hxa; subst hyb
                cases hpadm with
                | cons _ hnrF _ => exact hnrF hfib
              | cons _ _ => simp at harr }⟩
  · rintro ⟨iso⟩
    have mapA : ∀ {s : Fin 2} {l : List (Fin n)},
        (fibonacciQuiver n).IsAdm s l →
          Q.IsAdm (iso.vertEquiv s) (l.map iso.arrowEquiv) := by
      intro s l h
      induction h with
      | nil v => exact .nil _
      | single a => exact (iso.map_src a) ▸ .single _
      | cons hsc hnr _ ih =>
        exact .cons (by rw [iso.map_src, iso.map_tgt, hsc])
          (fun h => hnr ((iso.map_zeroRel _ _).mp h)) ih
    have unmapA : ∀ {s : Fin 2} {l : List E},
        Q.IsAdm s l →
          (fibonacciQuiver n).IsAdm (iso.vertEquiv.symm s) (l.map iso.arrowEquiv.symm) := by
      intro s l h
      induction h with
      | nil v => exact .nil _
      | single a =>
        have hs : (fibonacciQuiver n).src (iso.arrowEquiv.symm a) =
            iso.vertEquiv.symm (Q.src a) :=
          iso.vertEquiv.injective (by simp [← iso.map_src])
        exact hs ▸ .single _
      | @cons s a b rest hsc hnr _ ih =>
        have hsc' : (fibonacciQuiver n).src (iso.arrowEquiv.symm a) =
            (fibonacciQuiver n).tgt (iso.arrowEquiv.symm b) :=
          iso.vertEquiv.injective (by simp [← iso.map_src, ← iso.map_tgt, hsc])
        have hnr' : ¬ (fibonacciQuiver n).zeroRel (iso.arrowEquiv.symm a)
            (iso.arrowEquiv.symm b) := fun h =>
          hnr (by simpa using (iso.map_zeroRel _ _).mpr h)
        exact .cons hsc' hnr' ih
    let pe : (fibonacciQuiver n).AdmPath ≃ Q.AdmPath :=
      { toFun := fun p => ⟨iso.vertEquiv p.start, p.arrows.map iso.arrowEquiv, mapA p.adm⟩
        invFun := fun q =>
          ⟨iso.vertEquiv.symm q.start, q.arrows.map iso.arrowEquiv.symm, unmapA q.adm⟩
        left_inv := fun p => QuadMonomialQuiver.AdmPath.ext (by simp)
          (by simp [List.map_map, Function.comp_def])
        right_inv := fun q => QuadMonomialQuiver.AdmPath.ext (by simp)
          (by simp [List.map_map, Function.comp_def]) }
    rw [hfr_eq, hfib_eq, Nat.card_congr pe]

/-! ### Section 4. Complete classification of the simple projective-dimension tuple spectrum -/

/-- Arrow type of the spectrum-realising quiver `spectrumQuiver n p i₁ i₀`: the `n` core Fibonacci
arrows between `i₀` (pd `n - 1`) and `i₁` (pd `n`), one source arrow `pos v` out of each remaining
vertex with `1 ≤ p v ≤ n`, and one unkilled sink arrow `sink v` from `i₁` into each remaining
vertex with `p v = 0`. -/
inductive SpectrumArrow (n t : ℕ) (p : Fin t → ℕ) (i₁ i₀ : Fin t) : Type
  /-- Core Fibonacci arrow indexed by `m : Fin n`. -/
  | core (m : Fin n)
  /-- Source arrow attached at a non-core vertex `v` with `1 ≤ p v ≤ n`. -/
  | pos (v : Fin t) (hv : v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v ∧ p v ≤ n)
  /-- Unkilled sink arrow from `i₁` to a non-core vertex `v` with `p v = 0`. -/
  | sink (v : Fin t) (hv : v ≠ i₁ ∧ v ≠ i₀ ∧ p v = 0)

/-- The connected quadratic-monomial quiver `spectrumQuiver n p i₁ i₀` on `Fin t` realising an
arbitrary admissible tuple `p : Fin t → ℕ` (with `p i₁ = n`, `p i₀ = n - 1`, `i₁ ≠ i₀`). -/
def spectrumQuiver (n : ℕ) {t : ℕ} (p : Fin t → ℕ) (i₁ i₀ : Fin t) :
    QuadMonomialQuiver (Fin t) (SpectrumArrow n t p i₁ i₀) where
  src
    | .core m => if (m.1 + 1) % 2 = 0 then i₀ else i₁
    | .pos v _ => v
    | .sink _ _ => i₁
  tgt
    | .core m => if (m.1 + 2) % 2 = 0 then i₀ else i₁
    | .pos v _ => if (n - p v + 2) % 2 = 0 then i₀ else i₁
    | .sink v _ => v
  zeroRel
    | .core j, .core i => i.1 < j.1 ∧ j.1 % 2 ≠ i.1 % 2
    | .core j, .pos v _ => n - p v < j.1 ∧ j.1 % 2 ≠ (n - p v) % 2
    | _, _ => False
  zeroRel_composable {a b} h :=
    match a, b, h with
    | .core _, .core _, ⟨_, hpar⟩ =>
      congr_arg (fun r => if r = 0 then i₀ else i₁) (opp_parity_composable hpar)
    | .core _, .pos _ _, ⟨_, hpar⟩ =>
      congr_arg (fun r => if r = 0 then i₀ else i₁) (opp_parity_composable hpar)

/-- Finite enumeration of `SpectrumArrow n t p i₁ i₀`. -/
private noncomputable instance instFintypeSpectrumArrow (n t : ℕ) (p : Fin t → ℕ) (i₁ i₀ : Fin t) :
    Fintype (SpectrumArrow n t p i₁ i₀) := by
  classical
  let e : Fin n ⊕ {v : Fin t // v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v ∧ p v ≤ n} ⊕
      {v : Fin t // v ≠ i₁ ∧ v ≠ i₀ ∧ p v = 0} ≃ SpectrumArrow n t p i₁ i₀ :=
    { toFun := fun s => match s with
        | Sum.inl m => .core m
        | Sum.inr (Sum.inl ⟨v, hv⟩) => .pos v hv
        | Sum.inr (Sum.inr ⟨v, hv⟩) => .sink v hv
      invFun := fun a => match a with
        | .core m => Sum.inl m
        | .pos v hv => Sum.inr (Sum.inl ⟨v, hv⟩)
        | .sink v hv => Sum.inr (Sum.inr ⟨v, hv⟩)
      left_inv := fun s => by rcases s with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun a => by cases a <;> rfl }
  exact Fintype.ofEquiv _ e

private def spectrumArrowRank {n t : ℕ} {p : Fin t → ℕ} {i₁ i₀ : Fin t} :
    SpectrumArrow n t p i₁ i₀ → ℕ
  | .sink _ _ => 0
  | .core m => m.1 + 1
  | .pos _ _ => n + 1

private theorem spectrumQuiver_step_rank {n t : ℕ} {p : Fin t → ℕ} {i₁ i₀ : Fin t}
    (hne : i₁ ≠ i₀) (a b : SpectrumArrow n t p i₁ i₀)
    (hsc : (spectrumQuiver n p i₁ i₀).src a = (spectrumQuiver n p i₁ i₀).tgt b)
    (hnr : ¬ (spectrumQuiver n p i₁ i₀).zeroRel a b) :
    spectrumArrowRank a < spectrumArrowRank b := by
  cases a with
  | core j =>
    cases b with
    | core i =>
      dsimp [spectrumQuiver] at hsc hnr
      have hpar : j.1 % 2 ≠ i.1 % 2 := by
        by_cases hj : (j.1 + 1) % 2 = 0 <;> by_cases hi : (i.1 + 2) % 2 = 0
        · omega
        · rw [if_pos hj, if_neg hi] at hsc; exact absurd hsc.symm hne
        · rw [if_neg hj, if_pos hi] at hsc; exact absurd hsc hne
        · omega
      have hlt : j.1 < i.1 := by
        have : ¬ i.1 < j.1 := fun h => hnr ⟨h, hpar⟩
        omega
      dsimp [spectrumArrowRank]; omega
    | pos v hv =>
      dsimp [spectrumArrowRank]; exact Nat.succ_lt_succ j.2
    | sink v hv =>
      dsimp [spectrumQuiver] at hsc
      split_ifs at hsc
      · exact absurd hsc.symm hv.2.1
      · exact absurd hsc.symm hv.1
  | pos u hu =>
    cases b with
    | core i =>
      dsimp [spectrumQuiver] at hsc
      split_ifs at hsc
      · exact absurd hsc hu.2.1
      · exact absurd hsc hu.1
    | pos v hv =>
      dsimp [spectrumQuiver] at hsc
      split_ifs at hsc
      · exact absurd hsc hu.2.1
      · exact absurd hsc hu.1
    | sink v hv =>
      dsimp [spectrumQuiver] at hsc
      subst hsc
      have := hu.2.2.1; have := hv.2.2; omega
  | sink u hu =>
    cases b with
    | core i => dsimp [spectrumArrowRank]; omega
    | pos v hv => dsimp [spectrumArrowRank]; omega
    | sink v hv =>
      dsimp [spectrumQuiver] at hsc
      exact absurd hsc.symm hv.1

private theorem rank_chain_bound {α : Type} (rk : α → ℕ) (M : ℕ) (hM : ∀ x, rk x ≤ M) :
    ∀ (l : List α), l.IsChain (fun a b => rk a < rk b) →
      (∀ a ∈ l.head?, l.length + rk a ≤ M + 1)
  | [], _, _, ha => by simp at ha
  | [a], _, x, hx => by
    simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hx
    subst hx; have := hM a; simp; omega
  | a :: b :: rs, hc, x, hx => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    obtain ⟨hab, htl⟩ := List.isChain_cons_cons.mp hc
    have hih := rank_chain_bound rk M hM (b :: rs) htl b rfl
    simp only [List.length_cons] at hih ⊢; omega

private theorem spectrumQuiver_hasPathBound {n t : ℕ} {p : Fin t → ℕ} {i₁ i₀ : Fin t}
    (hne : i₁ ≠ i₀) :
    (spectrumQuiver n p i₁ i₀).HasPathBound (n + 2) := fun q => by
  have hchain : ∀ {s : Fin t} {l : List (SpectrumArrow n t p i₁ i₀)},
      (spectrumQuiver n p i₁ i₀).IsAdm s l →
        l.IsChain (fun a b => spectrumArrowRank a < spectrumArrowRank b) := by
    intro s l h
    induction h with
    | nil _ => exact .nil
    | single _ => exact .singleton _
    | cons hsc hnr _ ih => exact .cons_cons (spectrumQuiver_step_rank hne _ _ hsc hnr) ih
  have hrk : ∀ x : SpectrumArrow n t p i₁ i₀, spectrumArrowRank x ≤ n + 1 := fun x => by
    cases x with
    | sink _ _ => dsimp [spectrumArrowRank]; omega
    | core m => dsimp [spectrumArrowRank]; omega
    | pos _ _ => exact le_rfl
  cases hl : q.arrows with
  | nil => simp
  | cons a rs =>
    have hle := rank_chain_bound spectrumArrowRank (n + 1) hrk (a :: rs) (hchain (hl ▸ q.adm)) a rfl
    omega

private theorem spectrumQuiver_finite {n t : ℕ} {p : Fin t → ℕ} {i₁ i₀ : Fin t}
    (hne : i₁ ≠ i₀) : Finite (spectrumQuiver n p i₁ i₀).AdmPath :=
  QuadMonomialQuiver.finite_admPath_of_bound (spectrumQuiver_hasPathBound hne)

private theorem spectrumQuiver_weaklyConnected {n t : ℕ} (hn : 1 ≤ n)
    {p : Fin t → ℕ} {i₁ i₀ : Fin t} (hle : ∀ v, p v ≤ n) :
    (spectrumQuiver n p i₁ i₀).IsWeaklyConnected := by
  let R := fun x y : Fin t => ∃ a : SpectrumArrow n t p i₁ i₀,
    ((spectrumQuiver n p i₁ i₀).src a = x ∧ (spectrumQuiver n p i₁ i₀).tgt a = y) ∨
    ((spectrumQuiver n p i₁ i₀).src a = y ∧ (spectrumQuiver n p i₁ i₀).tgt a = x)
  have hsymm : ∀ {x y}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hxy ih =>
      refine Relation.ReflTransGen.head ?_ ih
      obtain ⟨a, h1 | h2⟩ := hxy
      · exact ⟨a, Or.inr h1⟩
      · exact ⟨a, Or.inl h2⟩
  have h10 : Relation.ReflTransGen R i₁ i₀ :=
    .single ⟨.core ⟨0, hn⟩, Or.inl ⟨by simp [spectrumQuiver], by simp [spectrumQuiver]⟩⟩
  have hto1 : ∀ v : Fin t, Relation.ReflTransGen R v i₁ := fun v => by
    by_cases hv1 : v = i₁
    · subst hv1; exact .refl
    · by_cases hv0 : v = i₀
      · subst hv0; exact hsymm h10
      · by_cases hp0 : p v = 0
        · exact .single ⟨.sink v ⟨hv1, hv0, hp0⟩, Or.inr ⟨rfl, rfl⟩⟩
        · have hpos : v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v ∧ p v ≤ n := ⟨hv1, hv0, by omega, hle v⟩
          have hedge : R v ((spectrumQuiver n p i₁ i₀).tgt (.pos v hpos)) :=
            ⟨.pos v hpos, Or.inl ⟨rfl, rfl⟩⟩
          dsimp [spectrumQuiver] at hedge
          split_ifs at hedge
          · exact Relation.ReflTransGen.head hedge (hsymm h10)
          · exact .single hedge
  exact ⟨⟨i₁⟩, fun u v => (hto1 u).trans (hsymm (hto1 v))⟩

/-- Exact closed-form Fibonacci vector-space dimension of the spectrum-realising algebra
`(spectrumQuiver n p i₁ i₀).Alg k`:
`F_{n + 3} + ∑_{v extra, p v ≥ 1} (1 + F_{n + 2 - p v}) +
 k₀ * (1 + F_{n + 1} + ∑_{v extra, p v ≥ 1} F_{n - p v})`,
with `F_0 = 0`, `F_1 = 1`. -/
def spectrumAlgDim (n : ℕ) {t : ℕ} (p : Fin t → ℕ) (i₁ i₀ : Fin t) : ℕ :=
  let posSum := ∑ v : Fin t,
    if v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v then 1 + Nat.fib (n + 2 - p v) else 0
  let posToOne := ∑ v : Fin t,
    if v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v then Nat.fib (n - p v) else 0
  let k0 := ∑ v : Fin t, if v ≠ i₁ ∧ v ≠ i₀ ∧ p v = 0 then 1 else 0
  Nat.fib (n + 3) + posSum + k0 * (1 + Nat.fib (n + 1) + posToOne)

private theorem spectrumQuiver_admPath_card {n t : ℕ} (hn : 1 ≤ n)
    {p : Fin t → ℕ} {i₁ i₀ : Fin t} (hne : i₁ ≠ i₀) (hle : ∀ v, p v ≤ n) :
    Nat.card (spectrumQuiver n p i₁ i₀).AdmPath = spectrumAlgDim n p i₁ i₀ := by
  classical
  let Q := spectrumQuiver n p i₁ i₀
  have _ : Finite Q.AdmPath := spectrumQuiver_finite hne
  have _ : Fintype Q.AdmPath := Fintype.ofFinite Q.AdmPath
  let vmap : Fin 2 → Fin t := fun b => if b = 0 then i₀ else i₁
  have hvmap_inj : Function.Injective vmap := fun a b hab => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne.symm
    · exact absurd hab hne
    · rfl
  have hcore_st : ∀ m : Fin n,
      Q.src (.core m) = vmap ((fibonacciQuiver n).src m) ∧
      Q.tgt (.core m) = vmap ((fibonacciQuiver n).tgt m) := fun m => by
    refine ⟨?_, ?_⟩ <;> dsimp [Q, spectrumQuiver, vmap, fibonacciQuiver] <;>
      simp [Fin.ext_iff]
  let PType := {v : Fin t // v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v}
  let ZType := {v : Fin t // v ≠ i₁ ∧ v ≠ i₀ ∧ p v = 0}
  let PosPath (v : PType) :=
    {r : (fibonacciQuiver (n - p v.1)).AdmPath //
      r.start = ⟨(n - p v.1 + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩}
  let Base := (fibonacciQuiver n).AdmPath ⊕ (Σ v : PType, PosPath v)
  let baseTgtOne : Base → Prop
    | Sum.inl r => r.target = 1
    | Sum.inr ⟨v, r⟩ => r.1.target = 1
  have liftCore : ∀ {m : ℕ} (hm : m ≤ n) {s : Fin 2} {l : List (Fin m)},
      (fibonacciQuiver m).IsAdm s l →
        Q.IsAdm (vmap s) (l.map fun x => SpectrumArrow.core ⟨x.1, lt_of_lt_of_le x.2 hm⟩) := by
    intro m hm s l h
    induction h with
    | nil b => exact .nil (vmap b)
    | single a =>
      exact (hcore_st ⟨a.1, lt_of_lt_of_le a.2 hm⟩).1 ▸ .single _
    | cons hsc hnr _ ih =>
      refine .cons ?_ hnr ih
      rw [(hcore_st _).1, (hcore_st _).2]
      exact congr_arg vmap hsc
  have posAdm : ∀ (v : PType) (r : PosPath v),
      Q.IsAdm v.1
        ((r.1.arrows.map fun x =>
            SpectrumArrow.core ⟨x.1, lt_of_lt_of_le x.2 (Nat.sub_le n (p v.1))⟩) ++
          [SpectrumArrow.pos v.1 ⟨v.2.1, v.2.2.1, v.2.2.2, hle v.1⟩]) := fun v ⟨r, hrs⟩ =>
    QuadMonomialQuiver.isAdm_append (liftCore (Nat.sub_le n (p v.1)) r.adm)
      (.single (SpectrumArrow.pos v.1 ⟨v.2.1, v.2.2.1, v.2.2.2, hle v.1⟩))
      (by
        rw [hrs]
        dsimp [vmap, Q, spectrumQuiver, QuadMonomialQuiver.AdmPath.target]
        simp [Fin.ext_iff])
      (fun a ha b hb => by
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
        subst hb
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? ha)
        dsimp [Q, spectrumQuiver]
        intro hz
        exact absurd hz.1 (Nat.not_lt_of_ge (le_of_lt x.2)))
  let baseToPath : Base → Q.AdmPath
    | Sum.inl r => ⟨vmap r.start, r.arrows.map SpectrumArrow.core,
        liftCore le_rfl r.adm⟩
    | Sum.inr ⟨v, r⟩ =>
      ⟨v.1, (r.1.arrows.map fun x =>
          SpectrumArrow.core ⟨x.1, lt_of_lt_of_le x.2 (Nat.sub_le n (p v.1))⟩) ++
        [SpectrumArrow.pos v.1 ⟨v.2.1, v.2.2.1, v.2.2.2, hle v.1⟩], posAdm v r⟩
  have baseToPath_tgt : ∀ b : Base, (baseToPath b).target = i₁ ↔ baseTgtOne b := by
    rintro (r | ⟨v, ⟨r, hrs⟩⟩)
    · rcases r with ⟨s, l, h⟩
      cases l with
      | nil =>
        dsimp [baseToPath, baseTgtOne, QuadMonomialQuiver.AdmPath.target, vmap]
        fin_cases s <;> simp [hne.symm]
      | cons a _ =>
        change Q.tgt (.core a) = i₁ ↔ (fibonacciQuiver n).tgt a = 1
        rw [(hcore_st a).2]
        dsimp [vmap]
        split_ifs with h0
        · simp [hne.symm, h0]
        · have h1 : (fibonacciQuiver n).tgt a = 1 :=
            Fin.ext (by
              have h2 := ((fibonacciQuiver n).tgt a).2
              have h0' : ((fibonacciQuiver n).tgt a).1 ≠ 0 := fun e => h0 (Fin.ext e)
              omega)
          simp [h1]
    · rcases r with ⟨s, l, h⟩
      cases l with
      | nil =>
        change (if (n - p v.1 + 2) % 2 = 0 then i₀ else i₁) = i₁ ↔ s = 1
        have hs' : s.1 = (n - p v.1 + 2) % 2 := congr_arg Fin.val hrs
        split_ifs with h0
        · exact ⟨fun h => absurd h hne.symm, fun h => by have := congr_arg Fin.val h; omega⟩
        · exact ⟨fun _ => Fin.ext (by change s.1 = 1; omega), fun _ => rfl⟩
      | cons a _ =>
        change Q.tgt (.core ⟨a.1, lt_of_lt_of_le a.2 (Nat.sub_le n (p v.1))⟩) = i₁ ↔
          (fibonacciQuiver (n - p v.1)).tgt a = 1
        rw [(hcore_st ⟨a.1, lt_of_lt_of_le a.2 (Nat.sub_le n (p v.1))⟩).2]
        dsimp [vmap, fibonacciQuiver]
        by_cases h0 : (a.1 + 2) % 2 = 0
        · rw [if_pos (Fin.ext h0)]
          exact ⟨fun h => absurd h hne.symm,
            fun h => by have := congr_arg Fin.val h; dsimp at this; omega⟩
        · rw [if_neg (fun h => h0 (congr_arg Fin.val h))]
          exact ⟨fun _ => Fin.ext (by dsimp; omega), fun _ => rfl⟩
  let Total := Base ⊕ PType ⊕ ZType ⊕ (ZType × {b : Base // baseTgtOne b})
  let toPath : Total → Q.AdmPath
    | Sum.inl b => baseToPath b
    | Sum.inr (Sum.inl v) => Q.idPath v.1
    | Sum.inr (Sum.inr (Sum.inl z)) => Q.idPath z.1
    | Sum.inr (Sum.inr (Sum.inr ⟨z, ⟨b, hb⟩⟩)) =>
      let qb := baseToPath b
      ⟨qb.start, SpectrumArrow.sink z.1 z.2 :: qb.arrows, by
        have ht : qb.target = i₁ := (baseToPath_tgt b).mpr hb
        rcases qb with ⟨sq, lq, hq⟩
        cases lq with
        | nil =>
          change Q.IsAdm sq [SpectrumArrow.sink z.1 z.2]
          change sq = i₁ at ht
          rw [ht]; exact .single (SpectrumArrow.sink z.1 z.2)
        | cons c cs =>
          exact .cons ht.symm (fun h => by cases c <;> exact h) hq⟩
  have unliftCore : ∀ (m : ℕ) (hm : m ≤ n) {s : Fin t} (l : List (SpectrumArrow n t p i₁ i₀)),
      Q.IsAdm s l → (∀ a ∈ l, ∃ k : Fin m, a = .core ⟨k.1, lt_of_lt_of_le k.2 hm⟩) →
      (s = i₀ ∨ s = i₁) →
      ∃ (b : Fin 2) (l' : List (Fin m)),
        vmap b = s ∧
        (l'.map fun x => SpectrumArrow.core ⟨x.1, lt_of_lt_of_le x.2 hm⟩) = l ∧
        (fibonacciQuiver m).IsAdm b l' := by
    intro m hm s l hadm hall hs
    induction hadm with
    | nil v =>
      rcases hs with rfl | rfl
      · exact ⟨0, [], rfl, rfl, .nil 0⟩
      · exact ⟨1, [], rfl, rfl, .nil 1⟩
    | single a =>
      obtain ⟨ka, rfl⟩ := hall a (List.mem_singleton_self a)
      exact ⟨(fibonacciQuiver m).src ka, [ka],
        (hcore_st ⟨ka.1, lt_of_lt_of_le ka.2 hm⟩).1.symm, rfl, .single ka⟩
    | @cons s a c rs hsc hnr hrest ih =>
      obtain ⟨ka, rfl⟩ := hall a List.mem_cons_self
      obtain ⟨kc, rfl⟩ := hall c (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨b, r', hbv, hr'eq, hr'adm⟩ :=
        ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hs
      cases r' with
      | nil => simp at hr'eq
      | cons kc' rs' =>
        simp only [List.map_cons, List.cons.injEq, SpectrumArrow.core.injEq, Fin.ext_iff] at hr'eq
        have hkc : kc' = kc := Fin.ext hr'eq.1
        have hsc' : (fibonacciQuiver m).src ka = (fibonacciQuiver m).tgt kc' :=
          hvmap_inj (by
            have h1 : Q.src (.core ⟨ka.1, lt_of_lt_of_le ka.2 hm⟩) =
                vmap ((fibonacciQuiver m).src ka) := (hcore_st ⟨ka.1, lt_of_lt_of_le ka.2 hm⟩).1
            have h2 : Q.tgt (.core ⟨kc.1, lt_of_lt_of_le kc.2 hm⟩) =
                vmap ((fibonacciQuiver m).tgt kc) := (hcore_st ⟨kc.1, lt_of_lt_of_le kc.2 hm⟩).2
            rw [hkc, ← h1, ← h2]; exact hsc)
        have hnr' : ¬ (fibonacciQuiver m).zeroRel ka kc' := hkc.symm ▸ hnr
        exact ⟨b, ka :: kc' :: rs', hbv, by simp [hkc, hr'eq.2], .cons hsc' hnr' hr'adm⟩
  have baseNoSink : ∀ b : Base, ∀ z : ZType,
      (baseToPath b).arrows.head? ≠ some (.sink z.1 z.2) := by
    rintro (r | ⟨v, ⟨r, _⟩⟩) z
    · rcases r with ⟨_, l, _⟩; cases l <;> simp [baseToPath]
    · rcases r with ⟨_, l, _⟩; cases l <;> simp [baseToPath]
  have baseInj : Function.Injective baseToPath := by
    rintro (r₁ | ⟨v₁, ⟨r₁, hs₁⟩⟩) (r₂ | ⟨v₂, ⟨r₂, hs₂⟩⟩) heq
    · have hs : r₁.start = r₂.start :=
        hvmap_inj (congr_arg QuadMonomialQuiver.AdmPath.start heq)
      have hl : r₁.arrows = r₂.arrows :=
        List.map_injective_iff.mpr (fun _ _ h => SpectrumArrow.core.inj h)
          (congr_arg QuadMonomialQuiver.AdmPath.arrows heq)
      exact congr_arg Sum.inl (QuadMonomialQuiver.AdmPath.ext hs hl)
    · have hlast := congr_arg (fun q : Q.AdmPath => q.arrows.getLast?) heq
      simp only [baseToPath, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hlast
      cases h : r₁.arrows.getLast? with
      | none => simp [List.getLast?_eq_none_iff.mp h] at hlast
      | some a => rw [List.getLast?_map, h] at hlast; simp at hlast
    · have hlast := congr_arg (fun q : Q.AdmPath => q.arrows.getLast?) heq
      simp only [baseToPath, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hlast
      cases h : r₂.arrows.getLast? with
      | none => simp [List.getLast?_eq_none_iff.mp h] at hlast
      | some a => rw [List.getLast?_map, h] at hlast; simp at hlast
    · have hv : v₁ = v₂ := Subtype.ext (congr_arg QuadMonomialQuiver.AdmPath.start heq)
      subst hv
      have harr : (r₁.arrows.map fun x =>
            SpectrumArrow.core ⟨x.1, lt_of_lt_of_le x.2 (Nat.sub_le n (p v₁.1))⟩) =
          (r₂.arrows.map fun x =>
            SpectrumArrow.core ⟨x.1, lt_of_lt_of_le x.2 (Nat.sub_le n (p v₁.1))⟩) :=
        List.append_cancel_right (congr_arg QuadMonomialQuiver.AdmPath.arrows heq)
      let fc : Fin (n - p v₁.1) → SpectrumArrow n t p i₁ i₀ := fun x =>
        SpectrumArrow.core ⟨x.1, lt_of_lt_of_le x.2 (Nat.sub_le n (p v₁.1))⟩
      have hfc : Function.Injective fc := fun x y h =>
        Fin.ext (by
          have h' : (⟨x.1, lt_of_lt_of_le x.2 (Nat.sub_le n (p v₁.1))⟩ : Fin n) =
              ⟨y.1, lt_of_lt_of_le y.2 (Nat.sub_le n (p v₁.1))⟩ := SpectrumArrow.core.inj h
          change x.1 = y.1; exact congr_arg (fun z : Fin n => z.1) h')
      have hl : r₁.arrows = r₂.arrows := List.map_injective_iff.mpr hfc harr
      have hpe : (⟨r₁, hs₁⟩ : PosPath v₁) = ⟨r₂, hs₂⟩ :=
        Subtype.ext (QuadMonomialQuiver.AdmPath.ext (hs₁.trans hs₂.symm) hl)
      exact congr_arg (fun x : PosPath v₁ => (Sum.inr ⟨v₁, x⟩ : Base)) hpe
  have baseSurj : ∀ q : Q.AdmPath,
      (∀ z : ZType, q.arrows.head? ≠ some (.sink z.1 z.2)) →
      (∀ z : ZType, q ≠ Q.idPath z.1) →
      (∀ v : PType, q ≠ Q.idPath v.1) →
      ∃ b : Base, baseToPath b = q := fun q hnosink hnoid hnopos => by
    cases hl : q.arrows with
    | nil =>
      by_cases hs1 : q.start = i₁
      · exact ⟨Sum.inl ⟨1, [], .nil 1⟩, QuadMonomialQuiver.AdmPath.ext hs1.symm hl.symm⟩
      · by_cases hs0 : q.start = i₀
        · exact ⟨Sum.inl ⟨0, [], .nil 0⟩, QuadMonomialQuiver.AdmPath.ext hs0.symm hl.symm⟩
        · by_cases hp0 : p q.start = 0
          · exact absurd (show q = Q.idPath q.start from QuadMonomialQuiver.AdmPath.ext rfl hl)
              (hnoid ⟨q.start, hs1, hs0, hp0⟩)
          · exact absurd (show q = Q.idPath q.start from QuadMonomialQuiver.AdmPath.ext rfl hl)
              (hnopos ⟨q.start, hs1, hs0, by omega⟩)
    | cons _ _ =>
      have hne_l : q.arrows ≠ [] := by simp [hl]
      have hchain : q.arrows.IsChain (fun a b => spectrumArrowRank a < spectrumArrowRank b) := by
        have hgen : ∀ {s : Fin t} {l : List (SpectrumArrow n t p i₁ i₀)},
            Q.IsAdm s l → l.IsChain (fun a b => spectrumArrowRank a < spectrumArrowRank b) := by
          intro s l h
          induction h with
          | nil _ => exact .nil
          | single _ => exact .singleton _
          | cons hsc hnr _ ih => exact .cons_cons (spectrumQuiver_step_rank hne _ _ hsc hnr) ih
        exact hgen q.adm
      have hhead_pos : 1 ≤ spectrumArrowRank (q.arrows.head hne_l) := by
        cases hh : q.arrows.head hne_l with
        | sink v hv =>
          exact absurd (by rw [List.head?_eq_some_head hne_l, hh]) (hnosink ⟨v, hv⟩)
        | core m => dsimp [spectrumArrowRank]; omega
        | pos _ _ => dsimp [spectrumArrowRank]; omega
      have hall_pos : ∀ x ∈ q.arrows, 1 ≤ spectrumArrowRank x := by
        have hmono : ∀ (l : List (SpectrumArrow n t p i₁ i₀)),
            l.IsChain (fun a b => spectrumArrowRank a < spectrumArrowRank b) →
            ∀ a rs, l = a :: rs → ∀ x ∈ l, spectrumArrowRank a ≤ spectrumArrowRank x := by
          intro l hc
          induction hc with
          | nil => intro _ _ h; cases h
          | singleton a =>
            intro a' rs h x hx
            simp only [List.cons.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [List.mem_singleton.mp hx]
          | @cons_cons a b rs hab _ ih =>
            intro a' rs' h x hx
            simp only [List.cons.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact le_rfl
            · exact le_of_lt (lt_of_lt_of_le hab (ih b rs rfl x hx'))
        intro x hx
        exact le_trans hhead_pos
          (hmono q.arrows hchain (q.arrows.head hne_l) q.arrows.tail
            (List.cons_head_tail hne_l).symm x hx)
      have hdl_core : ∀ x ∈ q.arrows.dropLast, ∃ m : Fin n, x = .core m := by
        have hlt_max : ∀ (l : List (SpectrumArrow n t p i₁ i₀)),
            l.IsChain (fun a b => spectrumArrowRank a < spectrumArrowRank b) →
            ∀ x ∈ l.dropLast, spectrumArrowRank x ≤ n := by
          intro l hc
          induction hc with
          | nil => simp
          | singleton _ => simp
          | @cons_cons a b rs hab _ ih =>
            intro x hx
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rs), List.mem_cons] at hx
            rcases hx with rfl | hx'
            · have hbr : spectrumArrowRank b ≤ n + 1 := by
                cases b <;> dsimp [spectrumArrowRank] <;> omega
              omega
            · exact ih x hx'
        intro x hx
        have h1 := hall_pos x (List.dropLast_subset q.arrows hx)
        have h2 := hlt_max q.arrows hchain x hx
        cases x with
        | sink _ _ => dsimp [spectrumArrowRank] at h1; omega
        | pos _ _ => dsimp [spectrumArrowRank] at h2; omega
        | core m => exact ⟨m, rfl⟩
      cases hlast : q.arrows.getLast hne_l with
      | sink v hv =>
        have h1 := hall_pos (.sink v hv) (hlast ▸ List.getLast_mem hne_l)
        dsimp [spectrumArrowRank] at h1; omega
      | core m =>
        have hall_c : ∀ x ∈ q.arrows, ∃ k : Fin n, x = .core k := fun x hx => by
          rw [← List.dropLast_append_getLast hne_l, List.mem_append, List.mem_singleton] at hx
          rcases hx with hdl | rfl
          · exact hdl_core x hdl
          · exact ⟨m, hlast⟩
        have hqs : q.start = i₀ ∨ q.start = i₁ := by
          have := QuadMonomialQuiver.isAdm_start_eq_last_src q.adm
            (by rw [List.getLast?_eq_some_getLast hne_l, hlast])
          dsimp [Q, spectrumQuiver] at this
          split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
        obtain ⟨b, l', hbv, hl', hadm'⟩ := unliftCore n le_rfl q.arrows q.adm hall_c hqs
        exact ⟨Sum.inl ⟨b, l', hadm'⟩, QuadMonomialQuiver.AdmPath.ext hbv hl'⟩
      | pos v hv =>
        have hsp : q.arrows = q.arrows.dropLast ++ [.pos v hv] := by
          rw [← hlast]; exact (List.dropLast_append_getLast hne_l).symm
        obtain ⟨s0, hadm_dl, _, hs0eq, hbd⟩ :=
          QuadMonomialQuiver.isAdm_prefix_suffix q.arrows.dropLast [.pos v hv] (hsp ▸ q.adm)
        have hdl_small : ∀ x ∈ q.arrows.dropLast,
            ∃ k : Fin (n - p v), x = .core ⟨k.1, lt_of_lt_of_le k.2 (Nat.sub_le n (p v))⟩ := by
          have hne_dl : q.arrows.dropLast = [] ∨ q.arrows.dropLast ≠ [] := eq_or_ne _ _
          rcases hne_dl with hnil | hnn
          · intro x hx; rw [hnil] at hx; cases hx
          · obtain ⟨ml, hml⟩ := hdl_core (q.arrows.dropLast.getLast hnn) (List.getLast_mem hnn)
            have hml_lt : ml.1 < n - p v := by
              have hnr := hbd (.core ml)
                (by rw [List.getLast?_eq_some_getLast hnn, hml]; rfl) (.pos v hv) rfl
              have hsc : Q.src (.core ml) = Q.tgt (.pos v hv) := by
                have hfull : Q.IsAdm q.start (q.arrows.dropLast ++ [.pos v hv]) := hsp ▸ q.adm
                have h2 : ∀ {s : Fin t} (l1 : List (SpectrumArrow n t p i₁ i₀)) (a b : _),
                    Q.IsAdm s (l1 ++ [a, b]) → Q.src a = Q.tgt b := by
                  intro s l1 a b hh
                  induction l1 with
                  | nil => cases hh with | cons hsc' _ _ => exact hsc'
                  | cons c cs ih =>
                    cases hcs : cs ++ [a, b] with
                    | nil =>
                      have := congr_arg List.length hcs; simp at this
                    | cons d ds =>
                      have hh' : Q.IsAdm s (c :: d :: ds) := by simpa [hcs] using hh
                      cases hh' with | cons _ _ hr => exact ih (hcs.symm ▸ hr)
                have hsp2 : q.arrows.dropLast ++ [.pos v hv] =
                    q.arrows.dropLast.dropLast ++ [.core ml, .pos v hv] := by
                  conv_lhs => rw [← List.dropLast_append_getLast hnn, hml, List.append_assoc]
                  rfl
                exact h2 _ _ _ (hsp2 ▸ hfull)
              dsimp [Q, spectrumQuiver] at hsc hnr
              have hpar : ml.1 % 2 ≠ (n - p v) % 2 := by
                by_cases h1 : (ml.1 + 1) % 2 = 0 <;> by_cases h2 : (n - p v + 2) % 2 = 0
                · omega
                · rw [if_pos h1, if_neg h2] at hsc; exact absurd hsc.symm hne
                · rw [if_neg h1, if_pos h2] at hsc; exact absurd hsc hne
                · omega
              have : ¬ n - p v < ml.1 := fun h => hnr ⟨h, hpar⟩
              omega
            have hdl_chain : q.arrows.dropLast.IsChain
                (fun a b => spectrumArrowRank a < spectrumArrowRank b) := by
              rw [hsp] at hchain
              exact hchain.left_of_append
            have hle_last : ∀ (l : List (SpectrumArrow n t p i₁ i₀)),
                l.IsChain (fun a b => spectrumArrowRank a < spectrumArrowRank b) →
                (h : l ≠ []) → ∀ x ∈ l, spectrumArrowRank x ≤ spectrumArrowRank (l.getLast h) := by
              intro l hc
              induction hc with
              | nil => intro h; exact absurd rfl h
              | singleton a =>
                intro _ x hx; simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
              | @cons_cons a b rs hab _ ih =>
                intro _ x hx
                rw [List.getLast_cons (List.cons_ne_nil b rs)]
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact le_of_lt (lt_of_lt_of_le hab
                    (ih (List.cons_ne_nil b rs) b List.mem_cons_self))
                · exact ih (List.cons_ne_nil b rs) x hx'
            intro x hx
            obtain ⟨mx, rfl⟩ := hdl_core x hx
            have hrk := hle_last q.arrows.dropLast hdl_chain hnn (.core mx) hx
            rw [hml] at hrk
            dsimp [spectrumArrowRank] at hrk
            exact ⟨⟨mx.1, by omega⟩, rfl⟩
        have hs0_or : s0 = i₀ ∨ s0 = i₁ := by
          dsimp [Q, spectrumQuiver] at hs0eq
          split_ifs at hs0eq <;> [exact Or.inl hs0eq; exact Or.inr hs0eq]
        obtain ⟨b, l', hbv, hl', hadm'⟩ :=
          unliftCore (n - p v) (Nat.sub_le n (p v)) q.arrows.dropLast hadm_dl hdl_small hs0_or
        have hb_eq : b = ⟨(n - p v + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ := hvmap_inj (by
          rw [hbv, hs0eq]
          dsimp [vmap, Q, spectrumQuiver]
          simp [Fin.ext_iff])
        have hqs : q.start = v :=
          QuadMonomialQuiver.isAdm_start_eq_last_src q.adm
            (show q.arrows.getLast? = some (.pos v hv) by
              rw [List.getLast?_eq_some_getLast hne_l, hlast])
        exact ⟨Sum.inr ⟨⟨v, hv.1, hv.2.1, hv.2.2.1⟩, ⟨⟨b, l', hadm'⟩, hb_eq⟩⟩,
          QuadMonomialQuiver.AdmPath.ext hqs.symm
            (by dsimp [baseToPath]; rw [hl']; exact hsp.symm)⟩
  have baseNotIdP : ∀ b : Base, ∀ v : PType, baseToPath b ≠ Q.idPath v.1 := by
    rintro (r | ⟨w, ⟨r, _⟩⟩) v heq
    · have hs : vmap r.start = v.1 := congr_arg QuadMonomialQuiver.AdmPath.start heq
      rcases r with ⟨sr, _, _⟩
      fin_cases sr
      · exact v.2.2.1 hs.symm
      · exact v.2.1 hs.symm
    · have harr := congr_arg (fun q : Q.AdmPath => q.arrows.length) heq
      simp [baseToPath, QuadMonomialQuiver.idPath] at harr
  have baseNotIdZ : ∀ b : Base, ∀ z : ZType, baseToPath b ≠ Q.idPath z.1 := by
    rintro (r | ⟨w, ⟨r, _⟩⟩) z heq
    · have hs : vmap r.start = z.1 := congr_arg QuadMonomialQuiver.AdmPath.start heq
      rcases r with ⟨sr, _, _⟩
      fin_cases sr
      · exact z.2.2.1 hs.symm
      · exact z.2.1 hs.symm
    · have harr := congr_arg (fun q : Q.AdmPath => q.arrows.length) heq
      simp [baseToPath, QuadMonomialQuiver.idPath] at harr
  have toPath_inj : Function.Injective toPath := by
    intro x y hxy
    rcases x with b₁ | v₁ | z₁ | ⟨z₁, ⟨b₁, hb₁⟩⟩ <;>
      rcases y with b₂ | v₂ | z₂ | ⟨z₂, ⟨b₂, hb₂⟩⟩
    · exact congr_arg Sum.inl (baseInj hxy)
    · exact absurd hxy (baseNotIdP b₁ v₂)
    · exact absurd hxy (baseNotIdZ b₁ z₂)
    · exact absurd (congr_arg (fun q : Q.AdmPath => q.arrows.head?) hxy) (baseNoSink b₁ z₂)
    · exact absurd hxy.symm (baseNotIdP b₂ v₁)
    · exact congr_arg (fun v => Sum.inr (Sum.inl v))
        (Subtype.ext (congr_arg QuadMonomialQuiver.AdmPath.start hxy))
    · have : v₁.1 = z₂.1 := congr_arg QuadMonomialQuiver.AdmPath.start hxy
      have h1 := v₁.2.2.2; have h2 := z₂.2.2; rw [this] at h1; omega
    · have := congr_arg (fun q : Q.AdmPath => q.arrows.length) hxy
      simp [toPath, QuadMonomialQuiver.idPath] at this
    · exact absurd hxy.symm (baseNotIdZ b₂ z₁)
    · have : z₁.1 = v₂.1 := congr_arg QuadMonomialQuiver.AdmPath.start hxy
      have h1 := v₂.2.2.2; have h2 := z₁.2.2; rw [← this] at h1; omega
    · exact congr_arg (fun z => Sum.inr (Sum.inr (Sum.inl z)))
        (Subtype.ext (congr_arg QuadMonomialQuiver.AdmPath.start hxy))
    · have := congr_arg (fun q : Q.AdmPath => q.arrows.length) hxy
      simp [toPath, QuadMonomialQuiver.idPath] at this
    · exact absurd (congr_arg (fun q : Q.AdmPath => q.arrows.head?) hxy.symm) (baseNoSink b₂ z₁)
    · have := congr_arg (fun q : Q.AdmPath => q.arrows.length) hxy
      simp [toPath, QuadMonomialQuiver.idPath] at this
    · have := congr_arg (fun q : Q.AdmPath => q.arrows.length) hxy
      simp [toPath, QuadMonomialQuiver.idPath] at this
    · have hcons := congr_arg QuadMonomialQuiver.AdmPath.arrows hxy
      simp only [toPath, List.cons.injEq] at hcons
      have hz : z₁ = z₂ := Subtype.ext (SpectrumArrow.sink.inj hcons.1)
      have hbs : (baseToPath b₁).start = (baseToPath b₂).start := by
        simpa [toPath] using congr_arg QuadMonomialQuiver.AdmPath.start hxy
      have hb : b₁ = b₂ := baseInj (QuadMonomialQuiver.AdmPath.ext hbs hcons.2)
      subst hz; subst hb; rfl
  have toPath_surj : Function.Surjective toPath := fun q => by
    by_cases hsink : ∃ z : ZType, q.arrows.head? = some (.sink z.1 z.2)
    · obtain ⟨z, hz⟩ := hsink
      rcases q with ⟨sq, lq, hq⟩
      cases lq with
      | nil => simp at hz
      | cons a rs =>
        simp only [List.head?_cons, Option.some.injEq] at hz
        subst hz
        cases rs with
        | nil =>
          cases hq with
          | single _ =>
            have hb1 : baseTgtOne (Sum.inl ⟨1, [], .nil 1⟩) := rfl
            exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨z, ⟨Sum.inl ⟨1, [], .nil 1⟩, hb1⟩⟩)), rfl⟩
        | cons c cs =>
          cases hq with
          | cons hsc _ hrest =>
            let q' : Q.AdmPath := ⟨sq, c :: cs, hrest⟩
            have hq't : q'.target = i₁ := hsc.symm
            have hq'ns : ∀ z' : ZType, q'.arrows.head? ≠ some (.sink z'.1 z'.2) := fun z' hh => by
              simp only [q', List.head?_cons, Option.some.injEq] at hh
              subst hh
              dsimp [Q, spectrumQuiver] at hsc
              exact z'.2.1 hsc.symm
            obtain ⟨b, hb⟩ := baseSurj q' hq'ns
              (fun _ h => by
                have := congr_arg (fun w : Q.AdmPath => w.arrows) h
                simp [q', QuadMonomialQuiver.idPath] at this)
              (fun _ h => by
                have := congr_arg (fun w : Q.AdmPath => w.arrows) h
                simp [q', QuadMonomialQuiver.idPath] at this)
            have hbt : baseTgtOne b := (baseToPath_tgt b).mp (hb.symm ▸ hq't)
            refine ⟨Sum.inr (Sum.inr (Sum.inr ⟨z, ⟨b, hbt⟩⟩)), ?_⟩
            apply QuadMonomialQuiver.AdmPath.ext
            · change (baseToPath b).start = sq; rw [hb]
            · change SpectrumArrow.sink z.1 z.2 :: (baseToPath b).arrows = _; rw [hb]
    · by_cases hidz : ∃ z : ZType, q = Q.idPath z.1
      · obtain ⟨z, rfl⟩ := hidz; exact ⟨Sum.inr (Sum.inr (Sum.inl z)), rfl⟩
      · by_cases hidp : ∃ v : PType, q = Q.idPath v.1
        · obtain ⟨v, rfl⟩ := hidp; exact ⟨Sum.inr (Sum.inl v), rfl⟩
        · obtain ⟨b, hb⟩ := baseSurj q (fun z h => hsink ⟨z, h⟩)
            (fun z h => hidz ⟨z, h⟩) (fun v h => hidp ⟨v, h⟩)
          exact ⟨Sum.inl b, hb⟩
  have _ : Fintype (fibonacciQuiver n).AdmPath := Fintype.ofFinite _
  have _ : ∀ m, Fintype (fibonacciQuiver m).AdmPath := fun m => Fintype.ofFinite _
  have _ : Fintype Base := inferInstance
  have _ : Fintype Total := inferInstance
  rw [← Nat.card_congr (Equiv.ofBijective toPath ⟨toPath_inj, toPath_surj⟩)]
  have hpos_card : ∀ v : PType, Nat.card (PosPath v) = Nat.fib (n + 2 - p v.1) := fun v => by
    have h1 := fib_start_card (n - p v.1) ⟨(n - p v.1 + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩
    have hne' : (⟨(n - p v.1 + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ : Fin 2) ≠
        ⟨(n - p v.1 + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ := fun h => by
      have := congr_arg Fin.val h; dsimp at this; omega
    rw [if_neg hne'] at h1
    have hsub : n - p v.1 + 2 = n + 2 - p v.1 := by have := hle v.1; omega
    exact hsub ▸ h1
  have hpos_one_card : ∀ v : PType,
      Nat.card {r : PosPath v // r.1.target = 1} = Nat.fib (n - p v.1) := fun v => by
    let m := n - p v.1
    have hm : (Nat.card {r : (fibonacciQuiver m).AdmPath //
        r.start = ⟨(m + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ ∧ r.target = 1} : ℤ) =
        (fibonacciQuiver m).cartanMatrix 1 ⟨(m + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ := rfl
    have hval : ∀ r : ℕ,
        (fibonacciQuiver r).cartanMatrix 1 ⟨(r + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ =
          (Nat.fib r : ℤ) ∧
        (fibonacciQuiver r).cartanMatrix 1 ⟨(r + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ =
          (if r = 0 then 1 else Nat.fib (r - 1) : ℕ) := fun r => by
      induction r with
      | zero =>
        refine ⟨?_, ?_⟩
        · change (Nat.card {q : (fibonacciQuiver 0).AdmPath // q.start = 0 ∧ q.target = 1} : ℤ) = 0
          have _ : IsEmpty {q : (fibonacciQuiver 0).AdmPath // q.start = 0 ∧ q.target = 1} :=
            ⟨fun ⟨⟨_, l, _⟩, hs, ht⟩ => by
              cases l with | nil => cases hs.symm.trans ht | cons a _ => exact Fin.elim0 a⟩
          simp
        · change (Nat.card {q : (fibonacciQuiver 0).AdmPath // q.start = 1 ∧ q.target = 1} : ℤ) = 1
          let eu : {q : (fibonacciQuiver 0).AdmPath // q.start = 1 ∧ q.target = 1} ≃ Unit :=
            { toFun := fun _ => (), invFun := fun _ => ⟨⟨1, [], .nil 1⟩, rfl, rfl⟩,
              left_inv := fun ⟨⟨_, l, _⟩, hs, _⟩ => Subtype.ext (by
                cases l with
                | nil => exact QuadMonomialQuiver.AdmPath.ext hs.symm rfl
                | cons a _ => exact Fin.elim0 a),
              right_inv := fun _ => rfl }
          rw [Nat.card_congr eu, Nat.card_unique]; simp
      | succ r ihr =>
        have heq1 : (⟨(r + 1 + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ : Fin 2) =
            ⟨(r + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ := Fin.ext (by dsimp; omega)
        have hne2 : (⟨(r + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ : Fin 2) ≠
            ⟨(r + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ := fun h => by
          have := congr_arg Fin.val h; dsimp at this; omega
        refine ⟨?_, ?_⟩
        · rw [heq1, fib_cartan_step r 1 _, if_pos rfl, ihr.1, ihr.2]
          cases r with
          | zero => simp
          | succ s =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            norm_cast; exact (Nat.fib_add_two (n := s)).symm
        · rw [fib_cartan_step r 1 _, if_neg hne2, add_zero, ihr.1]
          simp
    let es : {r : PosPath v // r.1.target = 1} ≃
        {r : (fibonacciQuiver m).AdmPath //
          r.start = ⟨(m + 2) % 2, Nat.mod_lt _ Nat.two_pos⟩ ∧ r.target = 1} :=
      { toFun := fun ⟨⟨r, hs⟩, ht⟩ => ⟨r, hs, ht⟩
        invFun := fun ⟨r, hs, ht⟩ => ⟨⟨r, hs⟩, ht⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Nat.card_congr es]
    exact_mod_cast hm.trans (hval m).1
  have hbase_card : Fintype.card Base =
      Nat.fib (n + 3) + ∑ v : PType, Nat.fib (n + 2 - p v.1) := by
    have hcs : Fintype.card Base = Fintype.card (fibonacciQuiver n).AdmPath +
        Fintype.card (Σ v : PType, PosPath v) := by
      convert Fintype.card_sum (α := (fibonacciQuiver n).AdmPath)
        (β := Σ v : PType, PosPath v)
    rw [hcs, Fintype.card_sigma, ← Nat.card_eq_fintype_card, fib_admPath_card]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Nat.card_eq_fintype_card, hpos_card v]
  have hbt1_card : Fintype.card {b : Base // baseTgtOne b} =
      Nat.fib (n + 1) + ∑ v : PType, Nat.fib (n - p v.1) := by
    let es : {b : Base // baseTgtOne b} ≃
        {r : (fibonacciQuiver n).AdmPath // r.target = 1} ⊕
          (Σ v : PType, {r : PosPath v // r.1.target = 1}) :=
      { toFun := fun ⟨b, hb⟩ => match b, hb with
          | Sum.inl r, hb => Sum.inl ⟨r, hb⟩
          | Sum.inr ⟨v, r⟩, hb => Sum.inr ⟨v, ⟨r, hb⟩⟩
        invFun := fun s => match s with
          | Sum.inl ⟨r, hb⟩ => ⟨Sum.inl r, hb⟩
          | Sum.inr ⟨v, ⟨r, hb⟩⟩ => ⟨Sum.inr ⟨v, r⟩, hb⟩
        left_inv := fun ⟨b, _⟩ => by rcases b with _ | ⟨_, _⟩ <;> rfl
        right_inv := fun s => by rcases s with ⟨_, _⟩ | ⟨_, ⟨_, _⟩⟩ <;> rfl }
    rw [Fintype.card_congr es, Fintype.card_sum, Fintype.card_sigma,
      ← Nat.card_eq_fintype_card, fib_target_one_card]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Nat.card_eq_fintype_card, hpos_one_card v]
  have hsum_P : ∀ g : Fin t → ℕ,
      (∑ v : PType, g v.1) = ∑ v : Fin t, if v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v then g v else 0 :=
    fun g => by
      rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter _)
        (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
  have hcard_P : Fintype.card PType =
      ∑ v : Fin t, if v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v then 1 else 0 := by
    simpa using hsum_P (fun _ => 1)
  have hcard_Z : Fintype.card ZType =
      ∑ v : Fin t, if v ≠ i₁ ∧ v ≠ i₀ ∧ p v = 0 then 1 else 0 := by
    rw [← Finset.sum_filter, Fintype.card_subtype, Finset.card_eq_sum_ones]
  rw [Nat.card_eq_fintype_card]
  have htot_card : Fintype.card Total = Fintype.card Base +
      (Fintype.card PType + (Fintype.card ZType +
        Fintype.card ZType * Fintype.card {b : Base // baseTgtOne b})) := by
    let T3 := ZType × {b : Base // baseTgtOne b}
    let T2 := ZType ⊕ T3
    let T1 := PType ⊕ T2
    have h0 : Fintype.card Total = Fintype.card Base + Fintype.card T1 := by
      convert Fintype.card_sum (α := Base) (β := T1)
    have h1 : Fintype.card T1 = Fintype.card PType + Fintype.card T2 := by
      convert Fintype.card_sum (α := PType) (β := T2)
    have h2 : Fintype.card T2 = Fintype.card ZType + Fintype.card T3 := by
      convert Fintype.card_sum (α := ZType) (β := T3)
    have h3 : Fintype.card T3 =
        Fintype.card ZType * Fintype.card {b : Base // baseTgtOne b} :=
      Fintype.card_prod ZType {b : Base // baseTgtOne b}
    rw [h0, h1, h2, h3]
  change Fintype.card Total = _
  rw [htot_card,
    hbase_card, hbt1_card, hsum_P (fun v => Nat.fib (n + 2 - p v)),
    hsum_P (fun v => Nat.fib (n - p v)), hcard_P, hcard_Z]
  dsimp [spectrumAlgDim]
  have hcomb : (∑ v : Fin t, if v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v then Nat.fib (n + 2 - p v) else 0) +
      (∑ v : Fin t, if v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v then 1 else 0) =
      ∑ v : Fin t, if v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v then 1 + Nat.fib (n + 2 - p v) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> omega
  rw [← hcomb]
  ring

/-- Helper: unit determinant of a square integer matrix whose non-core vertices split into pure
sources (diagonal `1`, no off-diagonal row entries) and pure sinks (diagonal `1`, no off-diagonal
column entries), reducing to a `2 × 2` core of determinant `1`. -/
private theorem det_eq_one_of_core_sources_sinks {t : ℕ} (M : Matrix (Fin t) (Fin t) ℤ)
    (i₀ i₁ : Fin t) (hne : i₁ ≠ i₀)
    (hcore : M i₀ i₀ * M i₁ i₁ - M i₀ i₁ * M i₁ i₀ = 1)
    (hextra : ∀ v : Fin t, v ≠ i₁ → v ≠ i₀ →
      M v v = 1 ∧ ((∀ w : Fin t, w ≠ v → M v w = 0) ∨ (∀ w : Fin t, w ≠ v → M w v = 0))) :
    M.det = 1 := by
  classical
  let core : Finset (Fin t) := {i₀, i₁}
  have hgen : ∀ (S : Finset (Fin t)), ∀ (A : Matrix S S ℤ)
      (a₀ a₁ : S), a₁ ≠ a₀ →
      A a₀ a₀ * A a₁ a₁ - A a₀ a₁ * A a₁ a₀ = 1 →
      (∀ v : S, v ≠ a₁ → v ≠ a₀ →
        A v v = 1 ∧ ((∀ w : S, w ≠ v → A v w = 0) ∨ (∀ w : S, w ≠ v → A w v = 0))) →
      A.det = 1 := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
    intro A a₀ a₁ ha hAc hAe
    by_cases hex : ∃ v : S, v ≠ a₁ ∧ v ≠ a₀
    · obtain ⟨v, hv1, hv0⟩ := hex
      let S' : Finset (Fin t) := S.erase v.1
      have hS'lt : S' ⊂ S := Finset.erase_ssubset v.2
      let incl : S' → S := fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩
      let a₀' : S' := ⟨a₀.1, Finset.mem_erase.mpr ⟨fun h => hv0 (Subtype.ext h.symm), a₀.2⟩⟩
      let a₁' : S' := ⟨a₁.1, Finset.mem_erase.mpr ⟨fun h => hv1 (Subtype.ext h.symm), a₁.2⟩⟩
      let A' : Matrix S' S' ℤ := fun x y => A (incl x) (incl y)
      have hdet' : A'.det = 1 := ih S' hS'lt A' a₀' a₁'
        (fun h => ha (Subtype.ext (show a₁'.1 = a₀'.1 from congr_arg Subtype.val h))) hAc
        (fun x hx1 hx0 => by
          obtain ⟨hd, hrc⟩ := hAe (incl x)
            (fun h => hx1 (Subtype.ext (show x.1 = a₁.1 from congr_arg Subtype.val h)))
            (fun h => hx0 (Subtype.ext (show x.1 = a₀.1 from congr_arg Subtype.val h)))
          have hincl : Function.Injective incl :=
            fun y z h => Subtype.ext (congr_arg (fun w : S => w.1) h)
          refine ⟨hd, hrc.imp (fun hr y hy => hr (incl y) fun h => hy (hincl h))
            (fun hc y hy => hc (incl y) fun h => hy (hincl h))⟩)
      let eqv : Unit ⊕ S' ≃ S :=
        { toFun := fun s => match s with | Sum.inl () => v | Sum.inr x => incl x
          invFun := fun y =>
            if hy : y = v then Sum.inl ()
            else Sum.inr ⟨y.1, Finset.mem_erase.mpr ⟨fun h => hy (Subtype.ext h), y.2⟩⟩
          left_inv := fun s => by
            rcases s with ⟨⟩ | ⟨x, hx⟩
            · simp
            · have hne' : (⟨x, Finset.mem_of_mem_erase hx⟩ : S) ≠ v :=
                fun h => (Finset.mem_erase.mp hx).1 (congr_arg Subtype.val h)
              simp [incl, hne']
          right_inv := fun y => by dsimp only; split_ifs with hy <;> [exact hy.symm; rfl] }
      have hsub : A.det = (A.submatrix eqv eqv).det := (Matrix.det_reindex_self eqv.symm A).symm
      rw [hsub]
      obtain ⟨hvv, hrow | hcol⟩ := hAe v hv1 hv0
      · have hblk : A.submatrix eqv eqv =
            Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) (0 : Matrix Unit S' ℤ)
              (Matrix.of fun x (_ : Unit) => A (incl x) v) A' := by
          ext (⟨⟩ | x) (⟨⟩ | y)
          · exact hvv
          · exact hrow (incl y) fun h =>
              (Finset.mem_erase.mp y.2).1 (show y.1 = v.1 from congr_arg Subtype.val h)
          · rfl
          · rfl
        rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, hdet']
      · have hblk : A.submatrix eqv eqv =
            Matrix.fromBlocks (1 : Matrix Unit Unit ℤ)
              (Matrix.of fun (_ : Unit) y => A v (incl y))
              (0 : Matrix S' Unit ℤ) A' := by
          ext (⟨⟩ | x) (⟨⟩ | y)
          · exact hvv
          · rfl
          · exact hcol (incl x) fun h =>
              (Finset.mem_erase.mp x.2).1 (show x.1 = v.1 from congr_arg Subtype.val h)
          · rfl
        rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, hdet']
    · let eqv : Fin 2 ≃ S :=
        { toFun := fun b => if b = 0 then a₀ else a₁
          invFun := fun y => if y = a₀ then 0 else 1
          left_inv := fun b => by fin_cases b <;> simp [ha]
          right_inv := fun y => by
            dsimp only
            by_cases hy0 : y = a₀
            · simp [hy0]
            · have hy1 : y = a₁ := by by_contra h1; exact hex ⟨y, h1, hy0⟩
              rw [if_neg hy0, if_neg (show (1 : Fin 2) ≠ 0 by intro h; cases h), hy1] }
      rw [← Matrix.det_reindex_self eqv.symm A, Matrix.det_fin_two]
      simpa [eqv] using hAc
  let fullEqv : (Finset.univ : Finset (Fin t)) ≃ Fin t :=
    { toFun := Subtype.val, invFun := fun x => ⟨x, Finset.mem_univ x⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Matrix.det_reindex_self fullEqv.symm M]
  exact hgen Finset.univ (M.submatrix fullEqv fullEqv)
    ⟨i₀, Finset.mem_univ _⟩ ⟨i₁, Finset.mem_univ _⟩
    (fun h => hne (congr_arg Subtype.val h)) hcore
    (fun v hv1 hv0 => by
      obtain ⟨hd, hrc⟩ := hextra v.1 (fun h => hv1 (Subtype.ext h)) (fun h => hv0 (Subtype.ext h))
      exact ⟨hd, hrc.imp (fun hr w hw => hr w.1 fun h => hw (Subtype.ext h))
        (fun hc w hw => hc w.1 fun h => hw (Subtype.ext h))⟩)

private theorem spectrumQuiver_cartan_det {n t : ℕ}
    {p : Fin t → ℕ} {i₁ i₀ : Fin t} (hne : i₁ ≠ i₀) :
    (spectrumQuiver n p i₁ i₀).cartanMatrix.det = 1 := by
  let Q := spectrumQuiver n p i₁ i₀
  have _ : Finite Q.AdmPath := spectrumQuiver_finite hne
  have _ : Fintype Q.AdmPath := Fintype.ofFinite Q.AdmPath
  have _ : Fintype (fibonacciQuiver n).AdmPath := Fintype.ofFinite _
  let vmap : Fin 2 → Fin t := fun b => if b = 0 then i₀ else i₁
  have hvmap_inj : Function.Injective vmap := fun a b hab => by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hne.symm | exact absurd hab hne
  have hcore_entry : ∀ a b : Fin 2,
      Q.cartanMatrix (vmap a) (vmap b) = (fibonacciQuiver n).cartanMatrix a b := fun a b => by
    simp only [QuadMonomialQuiver.cartanMatrix]
    congr 1
    have liftA : ∀ {s : Fin 2} {l : List (Fin n)},
        (fibonacciQuiver n).IsAdm s l → Q.IsAdm (vmap s) (l.map .core) := by
      intro s l h
      induction h with
      | nil x => exact .nil _
      | single m =>
        have hs : Q.src (.core m) = vmap ((fibonacciQuiver n).src m) := by
          dsimp [Q, spectrumQuiver, vmap, fibonacciQuiver]; simp [Fin.ext_iff]
        exact hs ▸ .single _
      | cons hsc hnr _ ih =>
        refine .cons ?_ hnr ih
        dsimp [Q, spectrumQuiver, vmap, fibonacciQuiver] at hsc ⊢
        simp only [Fin.ext_iff] at hsc; simp [hsc]
    have onlyCore : ∀ q : Q.AdmPath, (q.start = i₀ ∨ q.start = i₁) →
        (q.target = i₀ ∨ q.target = i₁) →
        ∀ x ∈ q.arrows, ∃ m : Fin n, x = .core m := fun q hqs hqt => by
      rcases q with ⟨sq, lq, hq⟩
      induction hq with
      | nil _ => simp
      | single e =>
        intro x hx
        simp only [List.mem_singleton] at hx; subst hx
        cases x with
        | core m => exact ⟨m, rfl⟩
        | pos v hv =>
          rcases hqs with h | h <;> [exact absurd h hv.2.1; exact absurd h hv.1]
        | sink v hv =>
          dsimp [QuadMonomialQuiver.AdmPath.target, Q, spectrumQuiver] at hqt
          rcases hqt with h | h <;> [exact absurd h hv.2.1; exact absurd h hv.1]
      | @cons sq e c rs hsc hnr hrest ih =>
        have he : ∃ m : Fin n, e = .core m := by
          cases e with
          | core m => exact ⟨m, rfl⟩
          | pos v hv =>
            cases c with
            | core _ =>
              dsimp [Q, spectrumQuiver] at hsc; split_ifs at hsc
              · exact absurd hsc hv.2.1
              · exact absurd hsc hv.1
            | pos _ _ =>
              dsimp [Q, spectrumQuiver] at hsc; split_ifs at hsc
              · exact absurd hsc hv.2.1
              · exact absurd hsc hv.1
            | sink w hw =>
              dsimp [Q, spectrumQuiver] at hsc; subst hsc
              have := hv.2.2.1; have := hw.2.2; omega
          | sink v hv =>
            dsimp [QuadMonomialQuiver.AdmPath.target, Q, spectrumQuiver] at hqt
            rcases hqt with h | h <;> [exact absurd h hv.2.1; exact absurd h hv.1]
        obtain ⟨me, rfl⟩ := he
        have hct : (⟨sq, c :: rs, hrest⟩ : Q.AdmPath).target = i₀ ∨
            (⟨sq, c :: rs, hrest⟩ : Q.AdmPath).target = i₁ := by
          change Q.tgt c = i₀ ∨ Q.tgt c = i₁
          rw [← hsc]; dsimp [Q, spectrumQuiver]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨me, rfl⟩
        · exact ih hqs hct x hx'
    have unlift : ∀ (q : Q.AdmPath), q.start = vmap b → q.target = vmap a →
        ∃ r : (fibonacciQuiver n).AdmPath,
          r.start = b ∧ r.target = a ∧ r.arrows.map .core = q.arrows := fun q hqs hqt => by
      have hso : q.start = i₀ ∨ q.start = i₁ := by
        rw [hqs]; fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hto : q.target = i₀ ∨ q.target = i₁ := by
        rw [hqt]; fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hall := onlyCore q hso hto
      have hrec : ∀ {s : Fin t} {l : List (SpectrumArrow n t p i₁ i₀)},
          Q.IsAdm s l → (∀ x ∈ l, ∃ m : Fin n, x = .core m) →
          ∀ sb : Fin 2, s = vmap sb →
          ∃ l' : List (Fin n), (fibonacciQuiver n).IsAdm sb l' ∧ l'.map .core = l := by
        intro s l hadm
        induction hadm with
        | nil _ => intro _ sb _; exact ⟨[], .nil sb, rfl⟩
        | single e =>
          intro hc sb hsb
          obtain ⟨m, rfl⟩ := hc e (List.mem_singleton_self e)
          have hsb' : sb = (fibonacciQuiver n).src m := hvmap_inj (by
            rw [← hsb]; dsimp [Q, spectrumQuiver, vmap, fibonacciQuiver]; simp [Fin.ext_iff])
          exact ⟨[m], hsb' ▸ .single m, rfl⟩
        | @cons s e c rs hsc hnr hrest ih =>
          intro hc sb hsb
          obtain ⟨me, rfl⟩ := hc e List.mem_cons_self
          obtain ⟨l', hl'a, hl'e⟩ := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) sb hsb
          cases l' with
          | nil => simp at hl'e
          | cons mc ls =>
            simp only [List.map_cons, List.cons.injEq] at hl'e
            obtain ⟨hmc0, hls⟩ := hl'e
            have hsc' : (fibonacciQuiver n).src me = (fibonacciQuiver n).tgt mc := hvmap_inj (by
              have hs1 : Q.src (.core me) = vmap ((fibonacciQuiver n).src me) := by
                dsimp [Q, spectrumQuiver, vmap, fibonacciQuiver]; simp [Fin.ext_iff]
              have hs2 : Q.tgt (.core mc) = vmap ((fibonacciQuiver n).tgt mc) := by
                dsimp [Q, spectrumQuiver, vmap, fibonacciQuiver]; simp [Fin.ext_iff]
              rw [← hs1, ← hs2, hmc0]; exact hsc)
            have hnr' : ¬ (fibonacciQuiver n).zeroRel me mc := fun hz =>
              hnr (show Q.zeroRel (.core me) c by rw [← hmc0]; exact hz)
            exact ⟨me :: mc :: ls, .cons hsc' hnr' hl'a, by simp [hmc0, hls]⟩
      obtain ⟨l', hl'a, hl'e⟩ := hrec q.adm hall b hqs
      refine ⟨⟨b, l', hl'a⟩, rfl, hvmap_inj ?_, hl'e⟩
      rw [← hqt]
      cases l' with
      | nil =>
        have hqn : q.arrows = [] := hl'e.symm
        rcases q with ⟨sq, lq, _⟩; dsimp at hqn hqs; subst hqn; exact hqs.symm
      | cons m ms =>
        have hqc : q.arrows = .core m :: ms.map .core := hl'e.symm
        rcases q with ⟨sq, lq, _⟩; dsimp at hqc; subst hqc
        dsimp [QuadMonomialQuiver.AdmPath.target, Q, spectrumQuiver, vmap, fibonacciQuiver]
        simp [Fin.ext_iff]
    let eqv : {q : Q.AdmPath // q.start = vmap b ∧ q.target = vmap a} ≃
        {r : (fibonacciQuiver n).AdmPath // r.start = b ∧ r.target = a} :=
      { toFun := fun ⟨q, hqs, hqt⟩ =>
          let u := unlift q hqs hqt
          ⟨u.choose, u.choose_spec.1, u.choose_spec.2.1⟩
        invFun := fun ⟨r, hrs, hrt⟩ =>
          ⟨⟨vmap r.start, r.arrows.map .core, liftA r.adm⟩, congr_arg vmap hrs, by
            rw [← hrt]
            rcases r with ⟨sr, lr, _⟩
            cases lr with
            | nil => rfl
            | cons m _ =>
              dsimp [QuadMonomialQuiver.AdmPath.target, Q, spectrumQuiver, vmap, fibonacciQuiver]
              simp [Fin.ext_iff]⟩
        left_inv := fun ⟨q, hqs, hqt⟩ => Subtype.ext (QuadMonomialQuiver.AdmPath.ext
          (by dsimp; rw [(unlift q hqs hqt).choose_spec.1, hqs])
          (unlift q hqs hqt).choose_spec.2.2)
        right_inv := fun ⟨r, hrs, hrt⟩ => by
          let q' : Q.AdmPath := ⟨vmap r.start, r.arrows.map .core, liftA r.adm⟩
          have hqs' : q'.start = vmap b := congr_arg vmap hrs
          have hqt' : q'.target = vmap a := by
            rw [← hrt]
            rcases r with ⟨sr, lr, _⟩
            cases lr with
            | nil => rfl
            | cons m _ =>
              dsimp [q', QuadMonomialQuiver.AdmPath.target, Q, spectrumQuiver, vmap,
                fibonacciQuiver]
              simp [Fin.ext_iff]
          exact Subtype.ext (QuadMonomialQuiver.AdmPath.ext
            ((unlift q' hqs' hqt').choose_spec.1.trans hrs.symm)
            (List.map_injective_iff.mpr (fun _ _ h => SpectrumArrow.core.inj h)
              (unlift q' hqs' hqt').choose_spec.2.2)) }
    exact Nat.card_congr eqv
  refine det_eq_one_of_core_sources_sinks Q.cartanMatrix i₀ i₁ hne ?_ (fun v hv1 hv0 => ?_)
  · have hc00 := hcore_entry 0 0
    have hc11 := hcore_entry 1 1
    have hc01 := hcore_entry 0 1
    have hc10 := hcore_entry 1 0
    dsimp [vmap] at hc00 hc11 hc01 hc10
    rw [hc00, hc11, hc01, hc10]
    have hd := fibonacciQuiver_cartan_det n
    rwa [Matrix.det_fin_two] at hd
  · have hno_in_pos : 1 ≤ p v → ∀ e : SpectrumArrow n t p i₁ i₀, Q.tgt e ≠ v := fun hpv e he => by
      cases e with
      | core m =>
        dsimp [Q, spectrumQuiver] at he
        split_ifs at he <;> [exact hv0 he.symm; exact hv1 he.symm]
      | pos w _ =>
        dsimp [Q, spectrumQuiver] at he
        split_ifs at he <;> [exact hv0 he.symm; exact hv1 he.symm]
      | sink w hw =>
        dsimp [Q, spectrumQuiver] at he; subst he; have := hw.2.2; omega
    have hno_out_zero : p v = 0 → ∀ e : SpectrumArrow n t p i₁ i₀, Q.src e ≠ v := fun hp0 e he => by
      cases e with
      | core m =>
        dsimp [Q, spectrumQuiver] at he
        split_ifs at he <;> [exact hv0 he.symm; exact hv1 he.symm]
      | pos w hw =>
        dsimp [Q, spectrumQuiver] at he; subst he; have := hw.2.2.1; omega
      | sink w _ =>
        dsimp [Q, spectrumQuiver] at he; exact hv1 he.symm
    by_cases hp0 : p v = 0
    · have honly : ∀ q : Q.AdmPath, q.start = v → q = Q.idPath v := fun q hqs => by
        cases hl : q.arrows with
        | nil => exact QuadMonomialQuiver.AdmPath.ext hqs hl
        | cons a rs =>
          have hne_l : q.arrows ≠ [] := by simp [hl]
          have hsrc := QuadMonomialQuiver.isAdm_start_eq_last_src q.adm
            (List.getLast?_eq_some_getLast hne_l)
          exact absurd (hsrc.symm.trans hqs) (hno_out_zero hp0 _)
      refine ⟨?_, Or.inr fun w hw => ?_⟩
      · dsimp [QuadMonomialQuiver.cartanMatrix]
        let eu : {q : Q.AdmPath // q.start = v ∧ q.target = v} ≃ Unit :=
          { toFun := fun _ => (), invFun := fun _ => ⟨Q.idPath v, rfl, rfl⟩,
            left_inv := fun ⟨q, hqs, _⟩ => Subtype.ext (honly q hqs).symm,
            right_inv := fun _ => rfl }
        rw [Nat.card_congr eu, Nat.card_unique]; simp
      · dsimp [QuadMonomialQuiver.cartanMatrix]
        have _ : IsEmpty {q : Q.AdmPath // q.start = v ∧ q.target = w} :=
          ⟨fun ⟨q, hqs, hqt⟩ => hw (by rw [← hqt, honly q hqs]; rfl)⟩
        simp
    · have hpv : 1 ≤ p v := by omega
      have honly : ∀ q : Q.AdmPath, q.target = v → q = Q.idPath v := fun q hqt => by
        rcases q with ⟨sq, lq, hq⟩
        cases lq with
        | nil => exact QuadMonomialQuiver.AdmPath.ext hqt rfl
        | cons a _ => exact absurd hqt (hno_in_pos hpv a)
      refine ⟨?_, Or.inl fun w hw => ?_⟩
      · dsimp [QuadMonomialQuiver.cartanMatrix]
        let eu : {q : Q.AdmPath // q.start = v ∧ q.target = v} ≃ Unit :=
          { toFun := fun _ => (), invFun := fun _ => ⟨Q.idPath v, rfl, rfl⟩,
            left_inv := fun ⟨q, _, hqt⟩ => Subtype.ext (honly q hqt).symm,
            right_inv := fun _ => rfl }
        rw [Nat.card_congr eu, Nat.card_unique]; simp
      · dsimp [QuadMonomialQuiver.cartanMatrix]
        have _ : IsEmpty {q : Q.AdmPath // q.start = w ∧ q.target = v} :=
          ⟨fun ⟨q, hqs, hqt⟩ => hw (by rw [← hqs, honly q hqt]; rfl)⟩
        simp

/-- **Full homological and structural theorem for `spectrumQuiver n p i₁ i₀`**: for every field
`k : Type u`, every `n ≥ 1`, and every tuple `p : Fin t → ℕ` with `∀ v, p v ≤ n`, `p i₁ = n`, and
`p i₀ = n - 1`, the algebra `A = (spectrumQuiver n p i₁ i₀).Alg k` is finite-dimensional of exact
dimension `spectrumAlgDim n p i₁ i₀`, connected, split-basic, has unit Cartan determinant, satisfies
`globalDimension A = n` and `globalDimension Aᵐᵒᵖ = n`, and realises `p` on the nose as the
projective-dimension tuple of its complete irredundant simple left modules. -/
theorem spectrumAlg_realises (k : Type u) [Field k] {n t : ℕ} (hn : 1 ≤ n)
    (p : Fin t → ℕ) (i₁ i₀ : Fin t) (hle : ∀ v, p v ≤ n) (hi₁ : p i₁ = n) (hi₀ : p i₀ = n - 1) :
    let Q := spectrumQuiver n p i₁ i₀
    Module.Finite k (Q.Alg k) ∧
      Module.finrank k (Q.Alg k) = spectrumAlgDim n p i₁ i₀ ∧
      IsConnectedRing (Q.Alg k) ∧
      IsSplitBasicAlgebra k (Q.Alg k) t ∧
      Q.cartanMatrix.det = 1 ∧
      globalDimension (Q.Alg k) = n ∧
      globalDimension (Q.Alg k)ᵐᵒᵖ = n ∧
      (∃ S : Fin t → ModuleCat.{u} (Q.Alg k),
        IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p) := by
  have hne : i₁ ≠ i₀ := fun h => by have := congr_arg p h; omega
  let Q := spectrumQuiver n p i₁ i₀
  have _ : Finite Q.AdmPath := spectrumQuiver_finite hne
  have _ : Finite Q.opp.AdmPath :=
    Finite.of_equiv _ (QuadMonomialQuiver.AdmPath.revEquiv Q)
  let dpL : SpectrumArrow n t p i₁ i₀ → ℕ
    | .core m => n - 1 - m.1
    | .pos v _ => p v - 1
    | .sink _ _ => 0
  have hL := QuadMonomialQuiver.master_pd_and_globalDimension Q k dpL p
    (fun a b hba => by
      rcases a with i | ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases b with j | ⟨v, hv⟩ | ⟨v, hv⟩
      · dsimp [Q, spectrumQuiver] at hba; dsimp [dpL]; have := i.2; have := j.2; omega
      · exact False.elim hba
      · exact False.elim hba
      · dsimp [Q, spectrumQuiver] at hba; dsimp [dpL]
        have := j.2; have := hu.2.2.1; have := hu.2.2.2; omega
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba)
    (fun a => by
      cases a with
      | core m =>
        by_cases hm : m.1 + 1 < n
        · exact Or.inr ⟨.core ⟨m.1 + 1, hm⟩, ⟨Nat.lt_succ_self m.1, by dsimp; omega⟩,
            by dsimp [dpL]; omega⟩
        · exact Or.inl (by dsimp [dpL]; have := m.2; omega)
      | pos v hv =>
        by_cases hp1 : p v = 1
        · exact Or.inl (by dsimp [dpL]; omega)
        · have hm : n - p v + 1 < n := by have := hv.2.2.1; have := hv.2.2.2; omega
          exact Or.inr ⟨.core ⟨n - p v + 1, hm⟩,
            ⟨Nat.lt_succ_self _, by dsimp; omega⟩,
            by dsimp [dpL]; have := hv.2.2.1; have := hv.2.2.2; omega⟩
      | sink _ _ => exact Or.inl rfl)
    (fun a => by
      cases a with
      | core m =>
        dsimp [Q, spectrumQuiver, dpL]
        split_ifs with h0
        · rw [hi₀]; omega
        · rw [hi₁]; omega
      | pos v hv => dsimp [Q, spectrumQuiver, dpL]; have := hv.2.2.1; omega
      | sink _ _ => dsimp [Q, spectrumQuiver, dpL]; rw [hi₁]; exact hn)
    (fun v => by
      by_cases hv1 : v = i₁
      · subst hv1
        exact Or.inr ⟨.core ⟨0, hn⟩, by simp [Q, spectrumQuiver], by dsimp [dpL]; omega⟩
      · by_cases hv0 : v = i₀
        · subst hv0
          by_cases hn2 : 2 ≤ n
          · exact Or.inr ⟨.core ⟨1, hn2⟩, by simp [Q, spectrumQuiver], by dsimp [dpL]; omega⟩
          · exact Or.inl (by omega)
        · by_cases hp0 : p v = 0
          · exact Or.inl hp0
          · exact Or.inr ⟨.pos v ⟨hv1, hv0, by omega, hle v⟩, rfl, by dsimp [dpL]; omega⟩)
  let dpR : SpectrumArrow n t p i₁ i₀ → ℕ
    | .core m => m.1
    | .pos _ _ => 0
    | .sink _ _ => 0
  let pR : Fin t → ℕ := fun v =>
    if v = i₁ then
      if n % 2 = 1 then (if n = 1 ∧ (∃ w : Fin t, w ≠ i₁ ∧ w ≠ i₀ ∧ p w > 0 ∧
        (n - p w + 2) % 2 ≠ 0) then 1 else n - 1)
      else n
    else if v = i₀ then
      if n % 2 = 0 then n - 1 else n
    else if p v = 0 then 1 else 0
  have hpR_fix : ∃ qR : Fin t → ℕ,
      (∀ v, qR v ≤ n) ∧ (∃ v, qR v = n) ∧
      (∀ a : SpectrumArrow n t p i₁ i₀, dpR a + 1 ≤ qR (Q.opp.src a)) ∧
      (∀ v : Fin t, qR v = 0 ∨ ∃ a : SpectrumArrow n t p i₁ i₀,
        Q.opp.src a = v ∧ qR v = dpR a + 1) := by
    classical
    let hasPosTo : Fin t → Prop := fun v =>
      ∃ w : Fin t, ∃ hw : w ≠ i₁ ∧ w ≠ i₀ ∧ 1 ≤ p w ∧ p w ≤ n, Q.tgt (.pos w hw) = v
    let qR : Fin t → ℕ := fun v =>
      if v = i₁ then
        if n % 2 = 0 then n else max (n - 1) (if hasPosTo i₁ then 1 else 0)
      else if v = i₀ then
        if n % 2 = 1 then n else n - 1
      else if p v = 0 then 1 else 0
    refine ⟨qR, fun v => ?_, ?_, fun a => ?_, fun v => ?_⟩
    · dsimp [qR]; split_ifs <;> omega
    · by_cases hpar : n % 2 = 0
      · exact ⟨i₁, by simp [qR, hpar]⟩
      · have h1 : n % 2 = 1 := by omega
        exact ⟨i₀, by simp [qR, hne.symm, h1]⟩
    · cases a with
      | core m =>
        dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver, dpR, qR]
        have hm2 := m.2
        by_cases h0 : (m.1 + 2) % 2 = 0
        · rw [if_pos h0, if_neg hne.symm, if_pos rfl]
          split_ifs with hp <;> omega
        · rw [if_neg h0, if_pos rfl]
          split_ifs with hp <;> omega
      | pos w hw =>
        have hht : hasPosTo (Q.tgt (.pos w hw)) := ⟨w, hw, rfl⟩
        have hcases : Q.tgt (.pos w hw) = i₀ ∨ Q.tgt (.pos w hw) = i₁ := by
          dsimp [Q, spectrumQuiver]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        change 1 ≤ qR (Q.tgt (.pos w hw))
        rcases hcases with ht0 | ht1
        · rw [ht0]; dsimp [qR]; rw [if_neg hne.symm, if_pos rfl]
          split_ifs with hp
          · exact hn
          · have : 2 ≤ n := by omega
            omega
        · rw [ht1] at hht ⊢; dsimp [qR]; rw [if_pos rfl]
          split_ifs <;> omega
      | sink w hw =>
        dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver, dpR, qR]
        rw [if_neg hw.1, if_neg hw.2.1, if_pos hw.2.2]
    · by_cases hv1 : v = i₁
      · rw [hv1]
        simp only [qR, ↓reduceIte]
        by_cases hpar : n % 2 = 0
        · rw [if_pos hpar]
          refine Or.inr ⟨.core ⟨n - 1, by omega⟩, ?_, by dsimp [dpR]; omega⟩
          dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver]
          rw [if_neg (by omega)]
        · rw [if_neg hpar]
          by_cases hn2 : 2 ≤ n
          · have hmax : max (n - 1) (if hasPosTo i₁ then 1 else 0) = n - 1 := by
              split_ifs <;> omega
            rw [hmax]
            refine Or.inr ⟨.core ⟨n - 2, by omega⟩, ?_, by dsimp [dpR]; omega⟩
            dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver]
            rw [if_neg (by omega)]
          · have hn1 : n = 1 := by omega
            subst hn1
            by_cases hpt : hasPosTo i₁
            · rw [if_pos hpt]
              obtain ⟨w, hw, hwt⟩ := hpt
              exact Or.inr ⟨.pos w hw, hwt, rfl⟩
            · rw [if_neg hpt]; exact Or.inl rfl
      · by_cases hv0 : v = i₀
        · rw [hv0]
          simp only [qR, hne.symm, ↓reduceIte]
          by_cases hpar : n % 2 = 1
          · rw [if_pos hpar]
            refine Or.inr ⟨.core ⟨n - 1, by omega⟩, ?_, by dsimp [dpR]; omega⟩
            dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver]
            rw [if_pos (by omega)]
          · rw [if_neg hpar]
            have hn2 : 2 ≤ n := by omega
            refine Or.inr ⟨.core ⟨n - 2, by omega⟩, ?_, by dsimp [dpR]; omega⟩
            dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver]
            rw [if_pos (by omega)]
        · dsimp [qR]; rw [if_neg hv1, if_neg hv0]
          by_cases hp0 : p v = 0
          · rw [if_pos hp0]
            exact Or.inr ⟨.sink v ⟨hv1, hv0, hp0⟩, rfl, rfl⟩
          · rw [if_neg hp0]; exact Or.inl rfl
  clear pR
  obtain ⟨qR, hqR_le, hqR_ex, hqR_src, hqR_eq⟩ := hpR_fix
  have hR := QuadMonomialQuiver.master_pd_and_globalDimension Q.opp k dpR qR
    (fun a b hba => by
      rcases a with j | ⟨v, hv⟩ | ⟨v, hv⟩ <;> rcases b with i | ⟨u, hu⟩ | ⟨u, hu⟩
      · exact hba.1
      · dsimp [dpR]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hba.1)
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba)
    (fun a => by
      cases a with
      | core m =>
        cases hm : m.1 with
        | zero => exact Or.inl hm
        | succ r =>
          have hr : r < n := by have := m.2; omega
          exact Or.inr ⟨.core ⟨r, hr⟩,
            ⟨by dsimp; omega, by dsimp; omega⟩, hm⟩
      | pos _ _ => exact Or.inl rfl
      | sink _ _ => exact Or.inl rfl)
    hqR_src hqR_eq
  have hglL : globalDimension (Q.Alg k) = n := hL.2.2 n hle ⟨i₁, hi₁⟩
  have hglR : globalDimension (Q.Alg k)ᵐᵒᵖ = n :=
    (QuadMonomialQuiver.globalDimension_eq_of_ringEquiv
      (QuadMonomialQuiver.oppAlgEquiv Q k).toRingEquiv).trans (hR.2.2 n hqR_le hqR_ex)
  exact ⟨inferInstance,
    (QuadMonomialQuiver.finrank_alg Q k).trans (spectrumQuiver_admPath_card hn hne hle),
    QuadMonomialQuiver.isConnectedRing_alg Q (spectrumQuiver_weaklyConnected hn hle) k,
    QuadMonomialQuiver.isSplitBasicAlgebra_alg Q k,
    spectrumQuiver_cartan_det hne, hglL, hglR, ⟨_, hL.1, hL.2.1⟩⟩

/-- **Complete simple projective-dimension tuple spectrum equivalence**: for every field
`k : Type u`, every `n ≥ 1`, every `t : ℕ`, and every tuple `p : Fin t → ℕ`, the following are
equivalent:
1. `p` is the simple projective-dimension tuple of a connected split-basic quadratic-monomial
   finite-dimensional `k`-algebra `A` with `globalDimension A = n`, `globalDimension Aᵐᵒᵖ = n`,
   and unit Cartan determinant;
2. `p` is the simple projective-dimension tuple of a finite-dimensional `k`-algebra `A` with
   `globalDimension A = n`;
3. `p` is the simple projective-dimension tuple of a left Artinian ring `A` with
   `globalDimension A = n`;
4. `IsAdmissiblePDTuple n p`, i.e. `(∀ i, p i ≤ n) ∧ (∃ i, p i = n) ∧ (∃ j, p j = n - 1)`. -/
theorem simple_pd_tuple_spectrum_iff (k : Type u) [Field k] {n t : ℕ} (hn : 1 ≤ n)
    (p : Fin t → ℕ) :
    ((∃ (E : Type) (_ : Fintype E) (Q : QuadMonomialQuiver (Fin t) E) (_ : Finite Q.AdmPath),
        IsConnectedRing (Q.Alg k) ∧ IsSplitBasicAlgebra k (Q.Alg k) t ∧
          Q.cartanMatrix.det = 1 ∧
          globalDimension (Q.Alg k) = n ∧ globalDimension (Q.Alg k)ᵐᵒᵖ = n ∧
          ∃ S : Fin t → ModuleCat.{u} (Q.Alg k),
            IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p) ↔
      IsAdmissiblePDTuple n p) ∧
    ((∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A),
        globalDimension A = n ∧
          ∃ S : Fin t → ModuleCat.{u} A,
            IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p) ↔
      IsAdmissiblePDTuple n p) ∧
    ((∃ (A : Type u) (_ : Ring A) (_ : IsArtinianRing A),
        globalDimension A = n ∧
          ∃ S : Fin t → ModuleCat.{u} A,
            IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p) ↔
      IsAdmissiblePDTuple n p) := by
  have h4to1 : IsAdmissiblePDTuple n p →
      ∃ (E : Type) (_ : Fintype E) (Q : QuadMonomialQuiver (Fin t) E) (_ : Finite Q.AdmPath),
        IsConnectedRing (Q.Alg k) ∧ IsSplitBasicAlgebra k (Q.Alg k) t ∧
          Q.cartanMatrix.det = 1 ∧
          globalDimension (Q.Alg k) = n ∧ globalDimension (Q.Alg k)ᵐᵒᵖ = n ∧
          ∃ S : Fin t → ModuleCat.{u} (Q.Alg k),
            IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p := by
    rintro ⟨hle, ⟨i₁, hi₁⟩, ⟨i₀, hi₀⟩⟩
    have hne : i₁ ≠ i₀ := fun h => by have := congr_arg p h; omega
    obtain ⟨_, _, hconn, hsb, hdet, hglL, hglR, hS⟩ :=
      spectrumAlg_realises k hn p i₁ i₀ hle hi₁ hi₀
    exact ⟨SpectrumArrow n t p i₁ i₀, inferInstance, spectrumQuiver n p i₁ i₀,
      spectrumQuiver_finite hne, hconn, hsb, hdet, hglL, hglR, hS⟩
  have h3to4 : (∃ (A : Type u) (_ : Ring A) (_ : IsArtinianRing A),
      globalDimension A = n ∧
        ∃ S : Fin t → ModuleCat.{u} A,
          IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p) → IsAdmissiblePDTuple n p := by
    rintro ⟨A, _, _, hgl, S, hS, hp⟩
    exact (artinian_no_top_gap hn hgl hS hp).2
  have h2to3 : (∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A),
      globalDimension A = n ∧
        ∃ S : Fin t → ModuleCat.{u} A,
          IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p) →
      ∃ (A : Type u) (_ : Ring A) (_ : IsArtinianRing A),
        globalDimension A = n ∧
          ∃ S : Fin t → ModuleCat.{u} A,
            IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p := by
    rintro ⟨A, rA, aA, fA, hgl, S, hS, hp⟩
    exact ⟨A, rA, QuadMonomialQuiver.isArtinianRing_of_finite_algebra k A, hgl, S, hS, hp⟩
  have h1to2 : (∃ (E : Type) (_ : Fintype E) (Q : QuadMonomialQuiver (Fin t) E)
      (_ : Finite Q.AdmPath),
        IsConnectedRing (Q.Alg k) ∧ IsSplitBasicAlgebra k (Q.Alg k) t ∧
          Q.cartanMatrix.det = 1 ∧
          globalDimension (Q.Alg k) = n ∧ globalDimension (Q.Alg k)ᵐᵒᵖ = n ∧
          ∃ S : Fin t → ModuleCat.{u} (Q.Alg k),
            IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p) →
      ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A),
        globalDimension A = n ∧
          ∃ S : Fin t → ModuleCat.{u} A,
            IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p := by
    rintro ⟨E, _, Q, _, _, _, _, hglL, _, S, hS, hp⟩
    exact ⟨Q.Alg k, inferInstance, inferInstance, inferInstance, hglL, S, hS, hp⟩
  exact ⟨⟨fun h => h3to4 (h2to3 (h1to2 h)), h4to1⟩,
    ⟨fun h => h3to4 (h2to3 h), fun h => h1to2 (h4to1 h)⟩,
    ⟨h3to4, fun h => h2to3 (h1to2 (h4to1 h))⟩⟩

/-- **Complete resolution of MathOverflow 312427 (`r_{n, t} = n * t - 1`, `s_{n, t} = 2 * n - 1`,
full integer interval `[2 * n - 1, n * t - 1]`, and field/connectedness/basicness invariance)**:
for every field `k : Type u` and all `1 ≤ n` and `2 ≤ t`, both `realizedConnectedBasicPDSums k n t`
and `realizedPDSums k n t` equal `Set.Icc (2 * n - 1) (n * t - 1)`, with exact maximum
`r_{n, t} = n * t - 1` and exact minimum `s_{n, t} = 2 * n - 1`. -/
theorem realized_pd_sums_interval_and_extrema (k : Type u) [Field k] {n t : ℕ}
    (hn : 1 ≤ n) (ht : 2 ≤ t) :
    realizedConnectedBasicPDSums k n t = Set.Icc (2 * n - 1) (n * t - 1) ∧
      realizedPDSums k n t = Set.Icc (2 * n - 1) (n * t - 1) ∧
      IsGreatest (realizedPDSums k n t) (n * t - 1) ∧
      IsGreatest (realizedConnectedBasicPDSums k n t) (n * t - 1) ∧
      IsLeast (realizedPDSums k n t) (2 * n - 1) ∧
      IsLeast (realizedConnectedBasicPDSums k n t) (2 * n - 1) := by
  have hsub1 : realizedConnectedBasicPDSums k n t ⊆ realizedPDSums k n t := by
    rintro s ⟨A, rA, aA, fA, _, _, hgl, _, S, p, hS, hp, hsum⟩
    exact ⟨A, rA, aA, fA, hgl, S, p, hS, hp, hsum⟩
  have hsub2 : realizedPDSums k n t ⊆ Set.Icc (2 * n - 1) (n * t - 1) := by
    rintro s ⟨A, _, _, _, hgl, S, p, hS, hp, rfl⟩
    have _ : IsArtinianRing A := QuadMonomialQuiver.isArtinianRing_of_finite_algebra k A
    obtain ⟨_, hadm⟩ := artinian_no_top_gap hn hgl hS hp
    obtain ⟨hlo, hhi, _, _⟩ := admissible_sum_bounds_and_cases hn hadm
    exact ⟨hlo, hhi⟩
  have hsub3 : Set.Icc (2 * n - 1) (n * t - 1) ⊆ realizedConnectedBasicPDSums k n t := by
    rintro s ⟨hlo, hhi⟩
    obtain ⟨p, ⟨hle, ⟨i₁, hi₁⟩, ⟨i₀, hi₀⟩⟩, rfl⟩ :=
      exists_admissible_tuple_with_sum hn ht hlo hhi
    obtain ⟨fA, _, hconn, hsb, _, hglL, hglR, S, hS, hp⟩ :=
      spectrumAlg_realises k hn p i₁ i₀ hle hi₁ hi₀
    exact ⟨_, inferInstance, inferInstance, fA, hconn, hsb, hglL, hglR, S, p, hS, hp, rfl⟩
  have heqCB : realizedConnectedBasicPDSums k n t = Set.Icc (2 * n - 1) (n * t - 1) :=
    Set.Subset.antisymm (hsub1.trans hsub2) hsub3
  have heqAll : realizedPDSums k n t = Set.Icc (2 * n - 1) (n * t - 1) :=
    Set.Subset.antisymm hsub2 (hsub3.trans hsub1)
  have hle_ends : 2 * n - 1 ≤ n * t - 1 := by
    have : 2 * n ≤ n * t := by rw [mul_comm 2 n]; exact Nat.mul_le_mul_left n ht
    omega
  have hG : IsGreatest (Set.Icc (2 * n - 1) (n * t - 1)) (n * t - 1) :=
    ⟨⟨hle_ends, le_rfl⟩, fun _ hx => hx.2⟩
  have hL : IsLeast (Set.Icc (2 * n - 1) (n * t - 1)) (2 * n - 1) :=
    ⟨⟨le_rfl, hle_ends⟩, fun _ hx => hx.1⟩
  exact ⟨heqCB, heqAll, heqAll ▸ hG, heqCB ▸ hG, heqAll ▸ hL, heqCB ▸ hL⟩

/-! ### Section 5. Opposite extremal duality and simultaneous bi-maximal `(n t - 1, n t - 1)` -/

/-- The canonical extremal tuple `extremalPDTuple n t : Fin t → ℕ` sending `0 ↦ n - 1` and every
`i ≠ 0` to `n`, whose sum is `n * t - 1`. -/
def extremalPDTuple (n t : ℕ) : Fin t → ℕ :=
  fun i => if i.1 = 0 then n - 1 else n

/-- **Opposite-algebra extremal duality**: for every field `k : Type u` and all `1 ≤ n` and
`2 ≤ t`, the connected split-basic quadratic-monomial algebra `A` attached to `extremalPDTuple n t`
has exact dimension `Nat.fib (n + 3) + 2 * (t - 2)` (with `F_0 = 0`, `F_1 = 1`), unit Cartan
determinant, `globalDimension A = n`, `globalDimension Aᵐᵒᵖ = n`, maximum left sum
`φ(A) = n * t - 1 = r_{n, t}`, and minimum right sum `φ(Aᵐᵒᵖ) = 2 * n - 1 = s_{n, t}`; passing to
`Aᵐᵒᵖ` simultaneously attains `φ(Aᵐᵒᵖ) = 2 * n - 1` on the left and `n * t - 1` on the right in
the same dimension `Nat.fib (n + 3) + 2 * (t - 2)`. -/
theorem extremal_opposite_duality (k : Type u) [Field k] {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) :
    ∃ (E : Type) (_ : Fintype E) (Q : QuadMonomialQuiver (Fin t) E) (_ : Finite Q.AdmPath),
      Module.finrank k (Q.Alg k) = Nat.fib (n + 3) + 2 * (t - 2) ∧
        IsConnectedRing (Q.Alg k) ∧
        IsSplitBasicAlgebra k (Q.Alg k) t ∧
        Q.cartanMatrix.det = 1 ∧
        globalDimension (Q.Alg k) = n ∧
        globalDimension (Q.Alg k)ᵐᵒᵖ = n ∧
        (∃ (S : Fin t → ModuleCat.{u} (Q.Alg k)) (p : Fin t → ℕ),
          IsCompleteSimpleFamily S ∧ IsSimplePDTuple S p ∧ ∑ i, p i = n * t - 1) ∧
        (∃ (S' : Fin t → ModuleCat.{u} (Q.Alg k)ᵐᵒᵖ) (p' : Fin t → ℕ),
          IsCompleteSimpleFamily S' ∧ IsSimplePDTuple S' p' ∧ ∑ i, p' i = 2 * n - 1) := by
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  let p := extremalPDTuple n t
  have hne : i₁ ≠ i₀ := fun h => by have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hle : ∀ v, p v ≤ n := fun v => by dsimp [p, extremalPDTuple]; split_ifs <;> omega
  have hi₁ : p i₁ = n := rfl
  have hi₀ : p i₀ = n - 1 := rfl
  let Q := spectrumQuiver n p i₁ i₀
  have _ : Finite Q.AdmPath := spectrumQuiver_finite hne
  have _ : Finite Q.opp.AdmPath := Finite.of_equiv _ (QuadMonomialQuiver.AdmPath.revEquiv Q)
  obtain ⟨_, hfr, hconn, hsb, hdet, hglL, hglR, S, hS, hp⟩ :=
    spectrumAlg_realises k hn p i₁ i₀ hle hi₁ hi₀
  have hdim : spectrumAlgDim n p i₁ i₀ = Nat.fib (n + 3) + 2 * (t - 2) := by
    dsimp [spectrumAlgDim]
    have hk0 : (∑ v : Fin t, if v ≠ i₁ ∧ v ≠ i₀ ∧ p v = 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => if_neg fun ⟨_, hv0, hp0⟩ => by
        have hv0' : v.1 ≠ 0 := fun h => hv0 (Fin.ext h)
        simp only [p, extremalPDTuple, hv0', ↓reduceIte] at hp0; omega
    have hpos : (∑ v : Fin t, if v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v then 1 + Nat.fib (n + 2 - p v) else 0) =
        2 * (t - 2) := by
      have heq : ∀ v : Fin t,
          (if v ≠ i₁ ∧ v ≠ i₀ ∧ 1 ≤ p v then 1 + Nat.fib (n + 2 - p v) else 0) =
            if v ∈ (Finset.univ \ ({i₁, i₀} : Finset (Fin t))) then 2 else 0 := fun v => by
        by_cases hv1 : v = i₁
        · simp [hv1]
        · by_cases hv0 : v = i₀
          · simp [hv0]
          · have hv0' : v.1 ≠ 0 := fun h => hv0 (Fin.ext h)
            have hpv : p v = n := if_neg hv0'
            have hfib2 : 1 + Nat.fib (n + 2 - n) = 2 := by rw [Nat.add_sub_cancel_left]; rfl
            simp [hv1, hv0, hpv, hn]
      simp_rw [heq]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_pair hne, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hk0, zero_mul, add_zero, hpos]
  have hsumL : ∑ i, p i = n * t - 1 :=
    (admissible_sum_bounds_and_cases hn ⟨hle, ⟨i₁, hi₁⟩, ⟨i₀, hi₀⟩⟩).2.2.1.mpr
      ⟨i₀, hi₀, fun v hv => if_neg fun h => hv (Fin.ext h)⟩
  let dpR : SpectrumArrow n t p i₁ i₀ → ℕ
    | .core m => m.1
    | .pos _ _ => 0
    | .sink _ _ => 0
  let pR : Fin t → ℕ := fun v =>
    if v = i₁ then (if n % 2 = 0 then n else n - 1)
    else if v = i₀ then (if n % 2 = 0 then n - 1 else n)
    else 0
  have hR := QuadMonomialQuiver.master_pd_and_globalDimension Q.opp k dpR pR
    (fun a b hba => by
      rcases a with j | ⟨v, hv⟩ | ⟨v, hv⟩ <;> rcases b with i | ⟨u, hu⟩ | ⟨u, hu⟩
      · exact hba.1
      · dsimp [dpR]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hba.1)
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba
      · exact False.elim hba)
    (fun a => by
      cases a with
      | core m =>
        cases hm : m.1 with
        | zero => exact Or.inl hm
        | succ r =>
          have hr : r < n := by have := m.2; omega
          exact Or.inr ⟨.core ⟨r, hr⟩,
            ⟨by dsimp; omega, by dsimp; omega⟩, hm⟩
      | pos _ _ => exact Or.inl rfl
      | sink _ _ => exact Or.inl rfl)
    (fun a => by
      cases a with
      | core m =>
        dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver, dpR, pR]
        have := m.2
        by_cases h0 : (m.1 + 2) % 2 = 0
        · rw [if_pos h0, if_neg hne.symm, if_pos rfl]; split_ifs <;> omega
        · rw [if_neg h0, if_pos rfl]; split_ifs <;> omega
      | pos w hw =>
        have hw0 : w.1 ≠ 0 := fun h => hw.2.1 (Fin.ext h)
        have hpw : p w = n := if_neg hw0
        dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver, dpR, pR]
        rw [hpw, Nat.sub_self, if_pos rfl, if_neg hne.symm, if_pos rfl]
        split_ifs <;> omega
      | sink w hw =>
        have hw0 : w.1 ≠ 0 := fun h => hw.2.1 (Fin.ext h)
        have hpw : p w = n := if_neg hw0
        have := hw.2.2; omega)
    (fun v => by
      by_cases hv1 : v = i₁
      · rw [hv1]; simp only [pR, ↓reduceIte]
        by_cases hpar : n % 2 = 0
        · rw [if_pos hpar]
          refine Or.inr ⟨.core ⟨n - 1, by omega⟩, ?_, by dsimp [dpR]; omega⟩
          dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver]; rw [if_neg (by omega)]
        · rw [if_neg hpar]
          by_cases hn2 : 2 ≤ n
          · refine Or.inr ⟨.core ⟨n - 2, by omega⟩, ?_, by dsimp [dpR]; omega⟩
            dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver]; rw [if_neg (by omega)]
          · exact Or.inl (by omega)
      · by_cases hv0 : v = i₀
        · rw [hv0]; simp only [pR, hne.symm, ↓reduceIte]
          by_cases hpar : n % 2 = 0
          · rw [if_pos hpar]
            refine Or.inr ⟨.core ⟨n - 2, by omega⟩, ?_, by dsimp [dpR]; omega⟩
            dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver]; rw [if_pos (by omega)]
          · rw [if_neg hpar]
            refine Or.inr ⟨.core ⟨n - 1, by omega⟩, ?_, by dsimp [dpR]; omega⟩
            dsimp [Q, QuadMonomialQuiver.opp, spectrumQuiver]; rw [if_pos (by omega)]
        · dsimp [pR]; rw [if_neg hv1, if_neg hv0]; exact Or.inl rfl)
  obtain ⟨S', hS', hp'⟩ := QuadMonomialQuiver.simple_family_of_ringEquiv
    (QuadMonomialQuiver.oppAlgEquiv Q k).toRingEquiv hR.1 hR.2.1
  have hsumR : ∑ i, pR i = 2 * n - 1 := by
    by_cases hpar : n % 2 = 0
    · exact (admissible_sum_bounds_and_cases hn
        ⟨fun v => by dsimp [pR]; split_ifs <;> omega,
          ⟨i₁, by simp [pR, hpar]⟩, ⟨i₀, by simp [pR, hne.symm, hpar]⟩⟩).2.2.2.mpr
        ⟨i₁, i₀, hne, by simp [pR, hpar], by simp [pR, hne.symm, hpar],
          fun v h1 h0 => by simp [pR, h1, h0]⟩
    · exact (admissible_sum_bounds_and_cases hn
        ⟨fun v => by dsimp [pR]; split_ifs <;> omega,
          ⟨i₀, by simp [pR, hne.symm, hpar]⟩, ⟨i₁, by simp [pR, hpar]⟩⟩).2.2.2.mpr
        ⟨i₀, i₁, hne.symm, by simp [pR, hne.symm, hpar], by simp [pR, hpar],
          fun v h0 h1 => by simp [pR, h1, h0]⟩
  exact ⟨_, inferInstance, Q, inferInstance, hfr.trans hdim, hconn, hsb, hdet,
    hglL, hglR, ⟨S, p, hS, hp, hsumL⟩, ⟨S', pR, hS', hp', hsumR⟩⟩

end

end Mathoverflow312427

open CategoryTheory in
/-- Affirmative solution of MathOverflow 312427: for all `1 ≤ n` and `2 ≤ t` and every
universe `u`, there exists a finite-dimensional algebra of left global dimension `n` with
exactly `t` simple left modules up to isomorphism whose projective dimensions sum to
`n * t - 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_312427.main := by
  intro n t hn ht
  obtain ⟨_, _, Q, _, _, _, _, _, hgl, _, ⟨S, p, ⟨h1, h2, h3⟩, hp, hsum⟩, _⟩ :=
    Mathoverflow312427.extremal_opposite_duality (ULift ℚ) hn ht
  exact ⟨ULift ℚ, Q.Alg (ULift ℚ), inferInstance, inferInstance, inferInstance,
    inferInstance, hgl, S, h1, h2, h3, p, hp, hsum⟩
