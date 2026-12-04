import FormalConjectures.Wikipedia.SerreMultiplicityConjectures
import Mathlib

/-! If one input has finite length, its intersection multiplicity equals its length times the generic rank of the other input.
An exact sequence from a finite free presentation gives the same subtraction for multiplicities as for ranks.
Induction on a finite free resolution proves the equality, including for torsion modules of rank zero. -/
-- Credit: @ordinarybob
namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R2
open TensorProduct CategoryTheory Limits MonoidalCategory
universe u

theorem free_tensor_length (R M N : Type u) [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Free R N] :
    Module.length R (M ⊗[R] N)=Module.finrank R N * Module.length R M := by
  classical
  let b := (Module.finBasis R N).equivFun
  let e := (TensorProduct.congr (LinearEquiv.refl R M) b).trans
    ((TensorProduct.piRight R R M (fun _ : Fin (Module.finrank R N) => R)).trans
      (LinearEquiv.piCongrRight fun _ => TensorProduct.rid R M))
  rw [e.length_eq,Module.length_pi_of_fintype]
  simp

theorem right_free (R M N : Type u) [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Free R N] :
    Module.intersectionMultiplicity R M N = (Module.finrank R N:ℤ)*(Module.length R M).toNat := by
  rw [Module.intersectionMultiplicity_of_projective,free_tensor_length]
  simp [ENat.toNat_mul]

theorem finrank_syzygy {R N : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] {r : ℕ} (f : (Fin r→R) →ₗ[R] N)
    (hf : Function.Surjective f) : Module.finrank R N+Module.finrank R (LinearMap.ker f)=r := by
  have raw := f.rank_eq_of_surjective hf
  have rank : Module.finrank R (Fin r→R)=r := by simp
  apply Eq.trans _ rank
  exact_mod_cast (show (Module.finrank R N : Cardinal.{u})+(Module.finrank R (LinearMap.ker f) : Cardinal.{u})=
    (Module.finrank R (Fin r→R):Cardinal.{u}) by simpa only [Module.finrank_eq_rank] using raw.symm)


theorem intersectionMultiplicity_of_left_flat (R M N : Type u) [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Flat R M] [AddCommGroup N] [Module R N] :
    Module.intersectionMultiplicity R M N=(Module.length R (M ⊗[R] N)).toNat := by
  let C:=ModuleCat.{u} R
  let F: C ⥤ C := (tensoringLeft C).obj (ModuleCat.of R M)
  let P:=projectiveResolution (ModuleCat.of R N)
  haveI : PreservesFiniteLimits F := by
    change PreservesFiniteLimits (tensorLeft (ModuleCat.of R M))
    infer_instance
  haveI : PreservesFiniteColimits F := by
    change PreservesFiniteColimits (tensorLeft (ModuleCat.of R M))
    infer_instance
  have hi (n : ℕ) : IsZero (((Tor C (n+1)).obj (ModuleCat.of R M)).obj (ModuleCat.of R N)) := by
    refine IsZero.of_iso ?_ (P.isoLeftDerivedObj F (n+1))
    erw [←HomologicalComplex.exactAt_iff_isZero_homology]
    exact (P.complex_exactAt_succ n).map F
  unfold Module.intersectionMultiplicity
  rw [finsum_eq_single _ 0]
  · have iso : ((Tor C 0).obj (ModuleCat.of R M)).obj (ModuleCat.of R N) ≅
        ModuleCat.of R M ⊗ ModuleCat.of R N := F.leftDerivedZeroIsoSelf.app _
    rw [pow_zero,one_mul,iso.toLinearEquiv.length_eq]
    rfl
  · intro i hn
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn
    haveI := ModuleCat.isZero_iff_subsingleton.mp (hi n)
    simp

/-- Finite free resolution induction over a regular local domain. A property which
holds on finite free modules and passes from a syzygy to the presented module
holds on all finite modules. -/
def H1 : Prop := ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], IsDomain R ∧
  ∀ (P : (L : Type) → [AddCommGroup L] → [Module R L] → Prop),
    (∀ (L : Type) [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Free R L], P L) →
    (∀ (L : Type) [AddCommGroup L] [Module R L] [Module.Finite R L] (r : ℕ)
      (f : (Fin r→R) →ₗ[R] L), Function.Surjective f → P (LinearMap.ker f) → P L) →
    ∀ (L : Type) [AddCommGroup L] [Module R L] [Module.Finite R L], P L

/-- Additivity on a finite free presentation with a finite-length input, in both positions. -/
def H2 : Prop := ∀ (R M N : Type) [CommRing R] [IsRegularLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N],
    IsFiniteLength R M → ∀ (r : ℕ) (f : (Fin r→R) →ₗ[R] N), Function.Surjective f →
      Module.intersectionMultiplicity R M (Fin r→R)=
        Module.intersectionMultiplicity R M (LinearMap.ker f)+Module.intersectionMultiplicity R M N ∧
      Module.intersectionMultiplicity R (Fin r→R) M=
        Module.intersectionMultiplicity R (LinearMap.ker f) M+Module.intersectionMultiplicity R N M

/-- The residual non-negativity case requires two modules of infinite length, with neither of the flat or projective base cases applicable. -/
def H3 : Prop := ∀ (R M N : Type) [CommRing R] [IsRegularLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N],
    IsFiniteLength R (M ⊗[R] N) → ¬IsFiniteLength R M → ¬IsFiniteLength R N →
    ¬Module.Flat R M → ¬Module.Projective R N → 0≤Module.intersectionMultiplicity R M N

theorem finite_input_formula (resolutions : H1) (additivity : H2) (R M N : Type)
    [CommRing R] [IsRegularLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (hm : IsFiniteLength R M) :
    Module.intersectionMultiplicity R M N=(Module.finrank R N:ℤ)*(Module.length R M).toNat ∧
    Module.intersectionMultiplicity R N M=(Module.finrank R N:ℤ)*(Module.length R M).toNat := by
  obtain ⟨dom,induct⟩:=resolutions R
  letI : IsDomain R := dom
  let P (L : Type) [AddCommGroup L] [Module R L] : Prop :=
    Module.intersectionMultiplicity R M L=(Module.finrank R L:ℤ)*(Module.length R M).toNat ∧
    Module.intersectionMultiplicity R L M=(Module.finrank R L:ℤ)*(Module.length R M).toNat
  apply induct P _ _ N
  · intro L _ _ _ _
    refine ⟨right_free R M L,?_⟩
    rw [intersectionMultiplicity_of_left_flat,(TensorProduct.comm R L M).length_eq,free_tensor_length]
    simp [ENat.toNat_mul]
  · intro L _ _ _ r f hf ih
    have pair:=additivity R M L hm r f hf
    have base1 := right_free R M (Fin r→R)
    have base2 : Module.intersectionMultiplicity R (Fin r→R) M=(r:ℤ)*(Module.length R M).toNat := by
      rw [intersectionMultiplicity_of_left_flat,(TensorProduct.comm R (Fin r→R) M).length_eq,free_tensor_length]
      simp [ENat.toNat_mul]
    have z : (Module.finrank R L:ℤ)+(Module.finrank R (LinearMap.ker f):ℤ)=r := by
      exact_mod_cast finrank_syzygy f hf
    obtain ⟨eq₁,eq₂⟩:=pair
    rw [base1,ih.1,show Module.finrank R (Fin r→R)=r by simp,←z,add_mul] at eq₁
    rw [base2,ih.2,←z,add_mul] at eq₂
    exact ⟨by linarith,by linarith⟩

private theorem small_nonneg (res : H1) (add : H2) (hard : H3) (R M N : Type)
    [CommRing R] [IsRegularLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (h : IsFiniteLength R (M ⊗[R] N)) :
    0≤Module.intersectionMultiplicity R M N := by
  classical
  by_cases hm : IsFiniteLength R M
  · rw [(finite_input_formula res add R M N hm).1]
    positivity
  by_cases hn : IsFiniteLength R N
  · rw [(finite_input_formula res add R N M hn).2]
    positivity
  by_cases fl : Module.Flat R M
  · letI := fl
    rw [intersectionMultiplicity_of_left_flat]
    positivity
  by_cases pj : Module.Projective R N
  · letI := pj
    rw [Module.intersectionMultiplicity_of_projective]
    positivity
  exact hard R M N h hm hn fl pj
/- The universe descent below is from Robert Beathard's published reduction of
this same theorem (open-math-agents c9d36170c3). Only the lemmas required to
transport the original pair and its intersection multiplicity are used. -/
open IsLocalRing
private lemma flat_baseChange_tor_iso
    (A : Type) [CommRing A] (R : Type u) [CommRing R] [Algebra A R] [Module.Flat A R]
    (M₀ N₀ : Type) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (i : ℕ) :
    Nonempty
      ((R ⊗[A] (((Tor (ModuleCat.{0} A) i).obj (ModuleCat.of A M₀)).obj (ModuleCat.of A N₀))) ≃ₗ[R]
        (((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R (R ⊗[A] M₀))).obj
          (ModuleCat.of R (R ⊗[A] N₀)))) := by
  let F : ModuleCat.{0} A ⥤ ModuleCat.{u} R := {
    obj := fun M => ModuleCat.of R (R ⊗[A] M)
    map := fun g => ModuleCat.ofHom (LinearMap.baseChange R g.hom)
    map_id := fun _ => by ext x; simp
    map_comp := fun _ _ => by ext x; simp
  }
  have hFAdd : F.Additive := {
    map_add := fun {X Y g₁ g₂} => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun (LinearMap.baseChange_add (A := R) g₁.hom g₂.hom) x
  }
  have hFExact : ∀ (S : ShortComplex (ModuleCat.{0} A)), S.Exact → (S.map F).Exact := by
    intro S hS
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
    exact Module.Flat.lTensor_exact (R := A) (M := R) hS
  have hFLim : PreservesFiniteLimits F :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr fun S hS => by
      refine ⟨hFExact S hS.exact, ?_⟩
      rw [ModuleCat.mono_iff_injective]
      exact Module.Flat.lTensor_preserves_injective_linearMap S.f.hom
        ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f)
  have hFColim : PreservesFiniteColimits F :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr fun S hS => by
      refine ⟨hFExact S hS.exact, ?_⟩
      rw [ModuleCat.epi_iff_surjective]
      exact LinearMap.lTensor_surjective R ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)
  have hFHom : F.PreservesHomology := inferInstance
  have hFProj : F.PreservesProjectiveObjects := {
    projective_obj := fun {X} hX => by
      have : Module.Projective A X := (IsProjective.iff_projective (R := A) X).mpr hX
      have : Module.Projective R (R ⊗[A] X) := Module.Projective.tensorProduct
      exact (IsProjective.iff_projective (R := R) (F.obj X)).mp this
  }
  let L_A := (tensoringLeft (ModuleCat.{0} A)).obj (ModuleCat.of A M₀)
  let L_R := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⊗[A] M₀))
  let compEquiv : ∀ (Q : ModuleCat.{0} A),
      (L_A ⋙ F).obj Q ≃ₗ[R] (F ⋙ L_R).obj Q := fun Q =>
    ((AlgebraTensorModule.assoc A A R R M₀ Q).symm).trans
      ((AlgebraTensorModule.cancelBaseChange A R R (R ⊗[A] M₀) Q).symm)
  let compIso : ∀ (Q : ModuleCat.{0} A), (L_A ⋙ F).obj Q ≅ (F ⋙ L_R).obj Q := fun Q =>
    { hom := ModuleCat.ofHom (X := (L_A ⋙ F).obj Q) (Y := (F ⋙ L_R).obj Q)
        (compEquiv Q).toLinearMap
      inv := ModuleCat.ofHom (X := (F ⋙ L_R).obj Q) (Y := (L_A ⋙ F).obj Q)
        (compEquiv Q).symm.toLinearMap
      hom_inv_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (compEquiv Q).symm_apply_apply x
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (compEquiv Q).apply_symm_apply x }
  have hnat : ∀ {Q₁ Q₂ : ModuleCat.{0} A} (g : Q₁ ⟶ Q₂),
      CategoryStruct.comp ((L_A ⋙ F).map g) (compIso Q₂).hom =
        CategoryStruct.comp (compIso Q₁).hom ((F ⋙ L_R).map g) := by
    intro Q₁ Q₂ g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂]
    | tmul r z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, hz₁, hz₂]
      | tmul m q =>
        change compEquiv Q₂ (r ⊗ₜ[A] (m ⊗ₜ[A] g q)) =
          (LinearMap.lTensor (R ⊗[A] M₀) (LinearMap.baseChange R g.hom))
            (compEquiv Q₁ (r ⊗ₜ[A] (m ⊗ₜ[A] q)))
        rfl
  let P : ProjectiveResolution (ModuleCat.of A N₀) := projectiveResolution (ModuleCat.of A N₀)
  let FP : ProjectiveResolution (F.obj (ModuleCat.of A N₀)) := F.mapProjectiveResolution P
  let iso1 : F.obj (((Tor (ModuleCat.{0} A) i).obj (ModuleCat.of A M₀)).obj (ModuleCat.of A N₀)) ≅
      F.obj ((HomologicalComplex.homologyFunctor (ModuleCat.{0} A) _ i).obj
        ((L_A.mapHomologicalComplex _).obj P.complex)) :=
    F.mapIso (P.isoLeftDerivedObj L_A i)
  let K := (L_A.mapHomologicalComplex _).obj P.complex
  let iso2 : F.obj ((HomologicalComplex.homologyFunctor (ModuleCat.{0} A) _ i).obj K) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((F.mapHomologicalComplex _).obj K) :=
    ((K.sc i).mapHomologyIso F).symm
  let cpxIso : (F.mapHomologicalComplex _).obj K ≅
      (L_R.mapHomologicalComplex _).obj FP.complex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => compIso (P.complex.X n))
      (fun i j _ => (hnat (P.complex.d i j)).symm)
  let iso3 : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((F.mapHomologicalComplex _).obj K) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((L_R.mapHomologicalComplex _).obj FP.complex) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).mapIso cpxIso
  let iso4 : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((L_R.mapHomologicalComplex _).obj FP.complex) ≅
      ((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R (R ⊗[A] M₀))).obj
        (ModuleCat.of R (R ⊗[A] N₀)) :=
    (FP.isoLeftDerivedObj L_R i).symm
  exact ⟨(iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4).toLinearEquiv⟩


private lemma interMult_congr
    {R : Type u} [CommRing R]
    {M₁ M₂ N₁ N₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (eM : M₁ ≃ₗ[R] M₂) (eN : N₁ ≃ₗ[R] N₂) :
    Module.intersectionMultiplicity R M₁ N₁ = Module.intersectionMultiplicity R M₂ N₂ := by
  unfold Module.intersectionMultiplicity
  congr 1
  ext i
  congr 2
  let iso : ((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R M₁)).obj (ModuleCat.of R N₁) ≅
      ((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R M₂)).obj (ModuleCat.of R N₂) :=
    (((Tor (ModuleCat.{u} R) i).mapIso eM.toModuleIso).app _) ≪≫
      (((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R M₂)).mapIso eN.toModuleIso)
  exact congrArg ENat.toNat iso.toLinearEquiv.length_eq


private lemma flat_baseChange_interMult
    (A : Type) [CommRing A] [IsLocalRing A]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hm : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (M₀ N₀ : Type) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) (eN : R ⊗[A] N₀ ≃ₗ[R] N) :
    Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ := by
  rw [← interMult_congr eM eN]
  unfold Module.intersectionMultiplicity
  congr 1
  ext i
  congr 2
  obtain ⟨eTor⟩ := flat_baseChange_tor_iso A R M₀ N₀ i
  rw [← eTor.length_eq, IsLocalRing.length_baseChange A R, hm]
  have hlen1 : Module.length R (R ⧸ maximalIdeal R) = 1 := by
    have hsimple : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩
    exact Module.length_eq_one_iff.mpr hsimple
  rw [hlen1, mul_one]


private lemma flat_baseChange_isFiniteLength_tensor_iff
    (A : Type) [CommRing A] [IsLocalRing A]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hm : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (M₀ N₀ : Type) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) (eN : R ⊗[A] N₀ ≃ₗ[R] N) :
    IsFiniteLength R (M ⊗[R] N) ↔ IsFiniteLength A (M₀ ⊗[A] N₀) := by
  let e : R ⊗[A] (M₀ ⊗[A] N₀) ≃ₗ[R] M ⊗[R] N :=
    ((AlgebraTensorModule.assoc A A R R M₀ N₀).symm).trans
      (((AlgebraTensorModule.cancelBaseChange A R R (R ⊗[A] M₀) N₀).symm).trans
        (AlgebraTensorModule.congr eM eN))
  rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff, ← e.length_eq,
    IsLocalRing.length_baseChange A R, hm]
  have hlen1 : Module.length R (R ⧸ maximalIdeal R) = 1 := by
    have hsimple : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩
    exact Module.length_eq_one_iff.mpr hsimple
  rw [hlen1, mul_one]


private lemma exists_ltSeries_of_krullDim_eq_nat
    {α : Type*} [Preorder α] {n : ℕ} (h : Order.krullDim α = (n : WithBot ℕ∞)) :
    ∃ l : LTSeries α, l.length = n := by
  have hne : Nonempty α := by
    by_contra hmt
    rw [not_nonempty_iff] at hmt
    rw [Order.krullDim_eq_bot] at h
    exact WithBot.bot_ne_coe h
  rw [Order.krullDim_eq_iSup_length] at h
  have h' : (⨆ l : LTSeries α, (l.length : ℕ∞)) = (n : ℕ∞) := WithBot.coe_injective h
  by_contra hno
  have hle : ∀ l : LTSeries α, l.length < n := by
    intro l
    have h1 : (l.length : ℕ∞) ≤ (n : ℕ∞) := h' ▸ le_iSup (fun p : LTSeries α => (p.length : ℕ∞)) l
    have h2 : l.length ≤ n := Nat.cast_le.mp h1
    exact lt_of_le_of_ne h2 (fun heq => hno ⟨l, heq⟩)
  cases n with
  | zero =>
    obtain ⟨a⟩ := hne
    exact Nat.not_lt_zero _ (hle (RelSeries.singleton _ a))
  | succ m =>
    have hsup : (⨆ l : LTSeries α, (l.length : ℕ∞)) ≤ (m : ℕ∞) := by
      apply iSup_le
      intro l
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hle l))
    rw [h'] at hsup
    have : m + 1 ≤ m := Nat.cast_le.mp hsup
    omega


private lemma countable_subring_closure {R : Type u} [CommRing R] {s : Set R} (hs : s.Countable) :
    (Subring.closure s : Set R).Countable := by
  let step : Set R → Set R := fun t =>
    t ∪ ((fun p : R × R => p.1 + p.2) '' (t ×ˢ t)) ∪
      ((fun p : R × R => p.1 * p.2) '' (t ×ˢ t)) ∪
      ((fun x : R => -x) '' t)
  let L : ℕ → Set R := Nat.rec (s ∪ {0, 1}) (fun _ t => step t)
  have hL_count : ∀ n, (L n).Countable := by
    intro n
    induction n with
    | zero => exact hs.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
    | succ n ih =>
      exact ((ih.union ((ih.prod ih).image _)).union ((ih.prod ih).image _)).union (ih.image _)
  have hL_step : ∀ n, L n ⊆ L (n + 1) := fun n x hx => Or.inl (Or.inl (Or.inl hx))
  have hL_mono : Monotone L := monotone_nat_of_le_succ hL_step
  let U : Set R := ⋃ n : ℕ, L n
  let B : Subring R := {
    carrier := U
    zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
    one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
    add_mem' := fun {a b} ha hb => by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
      refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr ?_))⟩
      exact ⟨(a, b), ⟨hL_mono (le_max_left m n) hm, hL_mono (le_max_right m n) hn⟩, rfl⟩
    mul_mem' := fun {a b} ha hb => by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
      refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inr ?_)⟩
      exact ⟨(a, b), ⟨hL_mono (le_max_left m n) hm, hL_mono (le_max_right m n) hn⟩, rfl⟩
    neg_mem' := fun {a} ha => by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, hn, rfl⟩⟩
  }
  have hsub : (Subring.closure s : Set R) ⊆ U := by
    change Subring.closure s ≤ B
    rw [Subring.closure_le]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  exact (Set.countable_iUnion hL_count).mono hsub


private lemma baseChange_quotient_span_equiv
    (A : Type) [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
    (a b : ℕ) (rows₀ : Fin b → (Fin a → A)) :
    Nonempty
      ((R ⊗[A] ((Fin a → A) ⧸ Submodule.span A (Set.range rows₀))) ≃ₗ[R]
        ((Fin a → R) ⧸ Submodule.span R
          (Set.range (fun i : Fin b => fun j : Fin a => algebraMap A R (rows₀ i j))))) := by
  let K₀ : Submodule A (Fin a → A) := Submodule.span A (Set.range rows₀)
  let rowsR : Fin b → (Fin a → R) := fun i j => algebraMap A R (rows₀ i j)
  let KR : Submodule R (Fin a → R) := Submodule.span R (Set.range rowsR)
  let eFin : R ⊗[A] (Fin a → A) ≃ₗ[R] (Fin a → R) :=
    TensorProduct.piScalarRight A R R (Fin a)
  have heFin_tmul : ∀ (r : R) (v : Fin a → A) (j : Fin a),
      eFin (r ⊗ₜ[A] v) j = r * algebraMap A R (v j) := by
    intro r v j
    simp [eFin, Algebra.smul_def, mul_comm]
  let fwdBilin : R →ₗ[R] ((Fin a → A) ⧸ K₀) →ₗ[A] ((Fin a → R) ⧸ KR) := {
    toFun := fun r =>
      K₀.liftQ
        { toFun := fun v => Submodule.Quotient.mk (fun j => r * algebraMap A R (v j))
          map_add' := fun v w => by
            rw [← Submodule.Quotient.mk_add]
            congr 1; ext j; simp [mul_add]
          map_smul' := fun c v => by
            simp only [RingHom.id_apply]
            conv_rhs => rw [← algebraMap_smul R c, ← Submodule.Quotient.mk_smul]
            congr 1; ext j
            simp only [Pi.smul_apply, smul_eq_mul, map_mul]
            ring }
        (by
          intro v hv
          rw [LinearMap.mem_ker]
          change Submodule.Quotient.mk (fun j => r * algebraMap A R (v j)) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨i, rfl⟩
            have h1 : (fun j => r * algebraMap A R (rows₀ i j)) = r • rowsR i := by
              ext j; rfl
            rw [h1]
            exact Submodule.smul_mem KR r (Submodule.subset_span ⟨i, rfl⟩)
          · have h0 : (fun j : Fin a => r * algebraMap A R ((0 : Fin a → A) j)) = 0 := by
              ext j; simp
            rw [h0]; exact KR.zero_mem
          · intro x y _ _ hx hy
            have hadd : (fun j => r * algebraMap A R ((x + y) j)) =
                (fun j => r * algebraMap A R (x j)) + (fun j => r * algebraMap A R (y j)) := by
              ext j; simp [mul_add]
            rw [hadd]; exact KR.add_mem hx hy
          · intro c x _ hx
            have hsm : (fun j => r * algebraMap A R ((c • x) j)) =
                (algebraMap A R c) • (fun j => r * algebraMap A R (x j)) := by
              ext j; simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
            rw [hsm]; exact KR.smul_mem _ hx)
    map_add' := fun r₁ r₂ => by
      apply LinearMap.ext
      intro v
      induction v using Submodule.Quotient.induction_on with
      | _ v =>
        change Submodule.Quotient.mk (p := KR) (fun j => (r₁ + r₂) * algebraMap A R (v j)) =
          Submodule.Quotient.mk (p := KR) (fun j => r₁ * algebraMap A R (v j)) +
            Submodule.Quotient.mk (p := KR) (fun j => r₂ * algebraMap A R (v j))
        rw [← Submodule.Quotient.mk_add]
        congr 1; ext j; simp only [Pi.add_apply]; ring
    map_smul' := fun r₁ r₂ => by
      apply LinearMap.ext
      intro v
      induction v using Submodule.Quotient.induction_on with
      | _ v =>
        simp only [RingHom.id_apply, smul_eq_mul]
        change Submodule.Quotient.mk (p := KR) (fun j => (r₁ * r₂) * algebraMap A R (v j)) =
          r₁ • Submodule.Quotient.mk (p := KR) (fun j => r₂ * algebraMap A R (v j))
        rw [← Submodule.Quotient.mk_smul]
        congr 1; ext j; simp [mul_assoc]
  }
  let fwd : R ⊗[A] ((Fin a → A) ⧸ K₀) →ₗ[R] ((Fin a → R) ⧸ KR) :=
    AlgebraTensorModule.lift fwdBilin
  let bwd0 : (Fin a → R) →ₗ[R] R ⊗[A] ((Fin a → A) ⧸ K₀) :=
    (LinearMap.baseChange R K₀.mkQ).comp eFin.symm.toLinearMap
  have hbwd_ker : KR ≤ LinearMap.ker bwd0 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hpre : eFin (1 ⊗ₜ[A] rows₀ i) = rowsR i := by
      ext j; rw [heFin_tmul, one_mul]
    rw [← hpre]
    change (LinearMap.baseChange R K₀.mkQ) (eFin.symm (eFin (1 ⊗ₜ[A] rows₀ i))) = 0
    rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
    have hzero : K₀.mkQ (rows₀ i) = 0 :=
      (Submodule.Quotient.mk_eq_zero K₀).mpr (Submodule.subset_span ⟨i, rfl⟩)
    rw [hzero, TensorProduct.tmul_zero]
  let bwd : ((Fin a → R) ⧸ KR) →ₗ[R] R ⊗[A] ((Fin a → A) ⧸ K₀) := KR.liftQ bwd0 hbwd_ker
  have hleft : ∀ x, bwd (fwd x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
    | tmul r u =>
      induction u using Submodule.Quotient.induction_on with
      | _ v =>
        change bwd0 (fun j => r * algebraMap A R (v j)) = r ⊗ₜ[A] Submodule.Quotient.mk v
        have hpre : eFin (r ⊗ₜ[A] v) = fun j => r * algebraMap A R (v j) := by
          ext j; exact heFin_tmul r v j
        rw [← hpre]
        change (LinearMap.baseChange R K₀.mkQ) (eFin.symm (eFin (r ⊗ₜ[A] v))) = _
        rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
        rfl
  have hright : ∀ y, fwd (bwd y) = y := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | _ w =>
      have hw : w = eFin (eFin.symm w) := (eFin.apply_symm_apply w).symm
      rw [hw]
      generalize eFin.symm w = z
      induction z using TensorProduct.induction_on with
      | zero => simp [bwd, bwd0]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, Submodule.Quotient.mk_add, map_add, map_add, hz₁, hz₂]
      | tmul r v =>
        change fwd (bwd0 (eFin (r ⊗ₜ[A] v))) = Submodule.Quotient.mk (eFin (r ⊗ₜ[A] v))
        change fwd ((LinearMap.baseChange R K₀.mkQ) (eFin.symm (eFin (r ⊗ₜ[A] v)))) = _
        rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
        have h1 : fwd (r ⊗ₜ[A] K₀.mkQ v) =
            Submodule.Quotient.mk (fun j => r * algebraMap A R (v j)) := rfl
        rw [h1]
        congr 1; ext j; exact (heFin_tmul r v j).symm
  exact ⟨LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)⟩


private lemma exists_countable_flat_subring
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (S₀ : Set R) (hS₀_count : S₀.Countable) :
    ∃ (R₀ : Subring R), Countable R₀ ∧ S₀ ⊆ (R₀ : Set R) ∧
      IsLocalHom (algebraMap R₀ R) ∧ IsLocalRing R₀ ∧
      Module.Flat R₀ R ∧ IsNoetherianRing R₀ := by
  classical
  let syzGen : ∀ (n : ℕ) (f : Fin n → R), Finset (Fin n → R) := fun n f =>
    let φ : (Fin n → R) →ₗ[R] R := {
      toFun := fun v => ∑ i : Fin n, f i * v i
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    }
    (IsNoetherian.noetherian (LinearMap.ker φ)).choose
  have hsyzGen : ∀ (n : ℕ) (f : Fin n → R),
      Submodule.span R (syzGen n f : Set (Fin n → R)) =
      LinearMap.ker ({
        toFun := fun v : Fin n → R => ∑ i : Fin n, f i * v i
        map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      } : (Fin n → R) →ₗ[R] R) := fun n f =>
    (IsNoetherian.noetherian _).choose_spec
  let stepSet : Subring R → Set R := fun B =>
    (B : Set R) ∪
    Set.range (fun u : { b : B // IsUnit (b : R) } => ((u.2.unit⁻¹ : Rˣ) : R)) ∪
    ⋃ (q : Σ n : ℕ, Fin n → B), ⋃ (v : syzGen q.1 (fun i => (q.2 i : R))),
      Set.range (v.1 : Fin q.1 → R)
  have hstep_count : ∀ B : Subring R, (B : Set R).Countable → (stepSet B).Countable := by
    intro B hB
    have _ : Countable B := hB.to_subtype
    have h1 : (Set.range (fun u : { b : B // IsUnit (b : R) } => ((u.2.unit⁻¹ : Rˣ) : R))).Countable :=
      Set.countable_range _
    have h2 : (⋃ (q : Σ n : ℕ, Fin n → B), ⋃ (v : syzGen q.1 (fun i => (q.2 i : R))),
        Set.range (v.1 : Fin q.1 → R)).Countable := by
      refine Set.countable_iUnion fun q => ?_
      refine Set.countable_iUnion fun v => ?_
      exact Set.countable_range _
    exact (hB.union h1).union h2
  let T : ℕ → Subring R := Nat.rec (Subring.closure S₀) (fun _ B => Subring.closure (stepSet B))
  have hT_count : ∀ k, (SetLike.coe (T k)).Countable := by
    intro k
    induction k with
    | zero => exact countable_subring_closure hS₀_count
    | succ k ih => exact countable_subring_closure (hstep_count (T k) ih)
  have hT_step : ∀ k, T k ≤ T (k + 1) := by
    intro k x hx
    exact Subring.subset_closure (Or.inl (Or.inl (show x ∈ SetLike.coe (T k) from hx)))
  have hT_mono : Monotone T := monotone_nat_of_le_succ hT_step
  let R₀ : Subring R := ⨆ k : ℕ, T k
  have hR₀_mem : ∀ x : R, x ∈ R₀ ↔ ∃ k : ℕ, x ∈ T k := fun x =>
    Subring.mem_iSup_of_directed hT_mono.directed_le
  have hR₀_count : (R₀ : Set R).Countable := by
    have heq : (R₀ : Set R) = ⋃ k : ℕ, SetLike.coe (T k) := by
      ext x; simp only [SetLike.mem_coe, Set.mem_iUnion, hR₀_mem]
    rw [heq]
    exact Set.countable_iUnion hT_count
  have hcnt : Countable R₀ := hR₀_count.to_subtype
  have hS₀_sub : S₀ ⊆ (R₀ : Set R) := fun x hx =>
    (hR₀_mem x).mpr ⟨0, Subring.subset_closure hx⟩
  have hlocalHom₀ : IsLocalHom (algebraMap R₀ R) := by
    constructor
    intro b hb
    obtain ⟨k, hk⟩ := (hR₀_mem b.1).mp b.2
    have hinv_mem : ((hb.unit⁻¹ : Rˣ) : R) ∈ T (k + 1) :=
      Subring.subset_closure (Or.inl (Or.inr ⟨⟨⟨b.1, hk⟩, hb⟩, rfl⟩))
    have hinvR₀ : ((hb.unit⁻¹ : Rˣ) : R) ∈ R₀ := (hR₀_mem _).mpr ⟨k + 1, hinv_mem⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨((hb.unit⁻¹ : Rˣ) : R), hinvR₀⟩, ?_⟩
    ext
    exact hb.unit.mul_inv
  have hloc₀ : IsLocalRing R₀ := (algebraMap R₀ R).domain_isLocalRing
  have hflat₀ : Module.Flat R₀ R := by
    apply Module.Flat.of_forall_isTrivialRelation
    intro l f x hrel
    have hex_k : ∃ k : ℕ, ∀ i : Fin l, (f i : R) ∈ T k := by
      have : ∀ i : Fin l, ∃ k : ℕ, (f i : R) ∈ T k := fun i => (hR₀_mem _).mp (f i).2
      choose fk hfk using this
      refine ⟨Finset.univ.sup fk, fun i => hT_mono (Finset.le_sup (Finset.mem_univ i)) (hfk i)⟩
    obtain ⟨k, hk⟩ := hex_k
    let f_k : Fin l → T k := fun i => ⟨(f i : R), hk i⟩
    let G := syzGen l (fun i => (f_k i : R))
    have hx_mem : x ∈ Submodule.span R (G : Set (Fin l → R)) := by
      rw [hsyzGen l (fun i => (f_k i : R)), LinearMap.mem_ker]
      exact hrel
    rw [Finsupp.mem_span_iff_linearCombination] at hx_mem
    obtain ⟨c, hc⟩ := hx_mem
    let m : ℕ := G.card
    let eG : Fin m ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    have hmem_coord : ∀ (j : Fin m) (i : Fin l), (eG j).1 i ∈ R₀ := fun j i => by
      have h1 : (eG j).1 i ∈ T (k + 1) := by
        apply Subring.subset_closure
        right
        refine Set.mem_iUnion.mpr ⟨⟨l, f_k⟩, ?_⟩
        refine Set.mem_iUnion.mpr ⟨eG j, ?_⟩
        exact ⟨i, rfl⟩
      exact (hR₀_mem _).mpr ⟨k + 1, h1⟩
    refine ⟨m, fun i j => ⟨(eG j).1 i, hmem_coord j i⟩, fun j => c (eG j), ?_, ?_⟩
    · intro i
      have hci := congrFun hc.symm i
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] at hci
      · rw [hci]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc ∑ g : G, c g * g.1 i
            = ∑ j : Fin m, c (eG j) * (eG j).1 i := (Equiv.sum_comp eG (fun g : G => c g * g.1 i)).symm
          _ = ∑ j : Fin m, (⟨(eG j).1 i, hmem_coord j i⟩ : R₀) • c (eG j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              change c (eG j) * (eG j).1 i = (eG j).1 i * c (eG j)
              ring
      · intro _; exact zero_smul R _
    · intro j
      apply Subtype.ext
      have hkerj : (eG j).1 ∈ Submodule.span R (G : Set (Fin l → R)) :=
        Submodule.subset_span (eG j).2
      rw [hsyzGen l (fun i => (f_k i : R)), LinearMap.mem_ker] at hkerj
      simpa [f_k] using hkerj
  have hff₀ : Module.FaithfullyFlat R₀ R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hnoeth₀ : IsNoetherianRing R₀ := by
    rw [IsNoetherianRing, ← monotone_stabilizes_iff_noetherian]
    intro f
    let g : ℕ →o Submodule R R := {
      toFun := fun n => Ideal.map (algebraMap R₀ R) (f n)
      monotone' := fun _ _ h => Ideal.map_mono (f.monotone h)
    }
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) g
    refine ⟨N, fun n hn => ?_⟩
    exact Ideal.map_injective_of_faithfullyFlat (A := R₀) (B := R) (hN n hn)
  exact ⟨R₀, hcnt, hS₀_sub, hlocalHom₀, hloc₀, hflat₀, hnoeth₀⟩



private lemma descent_via_opaque_ring
    (A : Type) [CommRing A] [IsRegularLocalRing A]
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hmax_mapA : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hfin : IsFiniteLength R (M ⊗[R] N))
    (aM bM aN bN : ℕ)
    (rowsM₀ : Fin bM → (Fin aM → A)) (rowsN₀ : Fin bN → (Fin aN → A))
    (eM_pres : ((Fin aM → R) ⧸ Submodule.span R
      (Set.range (fun i : Fin bM => fun j : Fin aM => algebraMap A R (rowsM₀ i j)))) ≃ₗ[R] M)
    (eN_pres : ((Fin aN → R) ⧸ Submodule.span R
      (Set.range (fun i : Fin bN => fun j : Fin aN => algebraMap A R (rowsN₀ i j)))) ≃ₗ[R] N) :
    ∃ (M₀ N₀ : Type) (_ : AddCommGroup M₀) (_ : Module A M₀) (_ : Module.Finite A M₀)
      (_ : AddCommGroup N₀) (_ : Module A N₀) (_ : Module.Finite A N₀),
      IsFiniteLength A (M₀ ⊗[A] N₀) ∧
      Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ := by
  let M₀ : Type := (Fin aM → A) ⧸ Submodule.span A (Set.range rowsM₀)
  let N₀ : Type := (Fin aN → A) ⧸ Submodule.span A (Set.range rowsN₀)
  obtain ⟨eM₀⟩ := baseChange_quotient_span_equiv A R aM bM rowsM₀
  obtain ⟨eN₀⟩ := baseChange_quotient_span_equiv A R aN bN rowsN₀
  let eM : R ⊗[A] M₀ ≃ₗ[R] M := eM₀.trans eM_pres
  let eN : R ⊗[A] N₀ ≃ₗ[R] N := eN₀.trans eN_pres
  have hfinA : IsFiniteLength A (M₀ ⊗[A] N₀) :=
    (flat_baseChange_isFiniteLength_tensor_iff A R hmax_mapA M₀ N₀ M N eM eN).mp hfin
  have hinterA : Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ :=
    flat_baseChange_interMult A R hmax_mapA M₀ N₀ M N eM eN
  exact ⟨M₀, N₀, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hfinA, hinterA⟩


private lemma exists_countable_flat_descent
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hfin : IsFiniteLength R (M ⊗[R] N)) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsRegularLocalRing A)
      (M₀ N₀ : Type) (_ : AddCommGroup M₀) (_ : Module A M₀) (_ : Module.Finite A M₀)
      (_ : AddCommGroup N₀) (_ : Module A N₀) (_ : Module.Finite A N₀),
      IsFiniteLength A (M₀ ⊗[A] N₀) ∧
      Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ := by
  classical
  let d : ℕ := (maximalIdeal R).spanFinrank
  have hdimR : ringKrullDim R = (d : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  obtain ⟨gMax, hgMax_card, hgMax_span⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  obtain ⟨cR, hcR_len⟩ := exists_ltSeries_of_krullDim_eq_nat hdimR
  have hwR_ex : ∀ i : Fin d, ∃ w : R,
      w ∈ (cR ⟨i.1 + 1, by omega⟩).asIdeal ∧ w ∉ (cR ⟨i.1, by omega⟩).asIdeal := fun i => by
    have hlt : (cR ⟨i.1, by omega⟩).asIdeal < (cR ⟨i.1 + 1, by omega⟩).asIdeal :=
      cR.strictMono (by show (⟨i.1, _⟩ : Fin (cR.length + 1)) < ⟨i.1 + 1, _⟩; exact Nat.lt_succ_self _)
    exact SetLike.exists_of_lt hlt
  choose wR hwR_mem hwR_nmem using hwR_ex
  obtain ⟨aM, πM, hπM⟩ := Module.Finite.exists_fin' R M
  obtain ⟨sKM, hsKM⟩ := IsNoetherian.noetherian (LinearMap.ker πM)
  let bM : ℕ := sKM.card
  let eKM : Fin bM ≃ sKM := (Fintype.equivFinOfCardEq (Fintype.card_coe sKM)).symm
  let rowsM : Fin bM → (Fin aM → R) := fun i => (eKM i).1
  have hrowsM_span : Submodule.span R (Set.range rowsM) = LinearMap.ker πM := by
    rw [← hsKM]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, rowsM]
    constructor
    · rintro ⟨i, rfl⟩; exact (eKM i).2
    · intro hx; exact ⟨eKM.symm ⟨x, hx⟩, by simp⟩
  let eM_pres : ((Fin aM → R) ⧸ Submodule.span R (Set.range rowsM)) ≃ₗ[R] M :=
    (Submodule.quotEquivOfEq _ _ hrowsM_span).trans (LinearMap.quotKerEquivOfSurjective πM hπM)
  obtain ⟨aN, πN, hπN⟩ := Module.Finite.exists_fin' R N
  obtain ⟨sKN, hsKN⟩ := IsNoetherian.noetherian (LinearMap.ker πN)
  let bN : ℕ := sKN.card
  let eKN : Fin bN ≃ sKN := (Fintype.equivFinOfCardEq (Fintype.card_coe sKN)).symm
  let rowsN : Fin bN → (Fin aN → R) := fun i => (eKN i).1
  have hrowsN_span : Submodule.span R (Set.range rowsN) = LinearMap.ker πN := by
    rw [← hsKN]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, rowsN]
    constructor
    · rintro ⟨i, rfl⟩; exact (eKN i).2
    · intro hx; exact ⟨eKN.symm ⟨x, hx⟩, by simp⟩
  let eN_pres : ((Fin aN → R) ⧸ Submodule.span R (Set.range rowsN)) ≃ₗ[R] N :=
    (Submodule.quotEquivOfEq _ _ hrowsN_span).trans (LinearMap.quotKerEquivOfSurjective πN hπN)
  let S₀ : Set R :=
    (gMax : Set R) ∪ Set.range wR ∪
    Set.range (fun p : Fin bM × Fin aM => rowsM p.1 p.2) ∪
    Set.range (fun p : Fin bN × Fin aN => rowsN p.1 p.2)
  have hS₀_count : S₀.Countable :=
    (((gMax.countable_toSet.union (Set.countable_range wR)).union
      (Set.countable_range _)).union (Set.countable_range _))
  obtain ⟨R₀, _, hS₀_sub, hlocalHom₀, _, hflat₀, hnoeth₀⟩ :=
    exists_countable_flat_subring R S₀ hS₀_count
  have hff₀ : Module.FaithfullyFlat R₀ R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hgMax_in_R₀ : ∀ x ∈ gMax, x ∈ R₀ := fun x hx =>
    hS₀_sub (Or.inl (Or.inl (Or.inl hx)))
  let gMax₀ : Finset R₀ := gMax.attach.image (fun x => ⟨x.1, hgMax_in_R₀ x.1 x.2⟩)
  have hgMax₀_card : gMax₀.card ≤ d := by
    change gMax₀.card ≤ (maximalIdeal R).spanFinrank
    rw [← hgMax_card]
    exact Finset.card_image_le.trans (by simp)
  have hgMax₀_sub : (gMax₀ : Set R₀) ⊆ (maximalIdeal R₀ : Set R₀) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
    have hym : y ∈ maximalIdeal R := by rw [← hgMax_span]; exact Ideal.subset_span hy
    show (⟨y, hgMax_in_R₀ y hy⟩ : R₀) ∈ maximalIdeal R₀
    rw [← IsLocalRing.maximalIdeal_comap (algebraMap R₀ R)]
    exact hym
  have hmax_map : (maximalIdeal R₀).map (algebraMap R₀ R) = maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      exact le_of_eq (IsLocalRing.maximalIdeal_comap (algebraMap R₀ R)).symm
    · rw [← hgMax_span, Ideal.span_le]
      intro y hy
      have hy0 : (⟨y, hgMax_in_R₀ y hy⟩ : R₀) ∈ maximalIdeal R₀ :=
        hgMax₀_sub (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩))
      exact Ideal.mem_map_of_mem (algebraMap R₀ R) hy0
  have hmax₀_span : Ideal.span (gMax₀ : Set R₀) = maximalIdeal R₀ := by
    apply Ideal.map_injective_of_faithfullyFlat (A := R₀) (B := R)
    rw [hmax_map, Ideal.map_span, ← hgMax_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨⟨z, hz⟩, _, rfl⟩ := hx
      exact hz
    · intro hy
      exact ⟨⟨y, hgMax_in_R₀ y hy⟩,
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
  have hspan_le : (maximalIdeal R₀).spanFinrank ≤ d := by
    rw [← hmax₀_span]
    calc (Ideal.span (gMax₀ : Set R₀)).spanFinrank ≤ (gMax₀ : Set R₀).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite gMax₀.finite_toSet
      _ = gMax₀.card := Set.ncard_coe_finset gMax₀
      _ ≤ d := hgMax₀_card
  have hdim₀_ge : (d : WithBot ℕ∞) ≤ ringKrullDim R₀ := by
    let cR₀ : LTSeries (PrimeSpectrum R₀) := {
      length := d
      toFun := fun i => PrimeSpectrum.comap (algebraMap R₀ R) (cR ⟨i.1, by omega⟩)
      step := fun i => by
        change (cR ⟨i.1, by omega⟩).asIdeal.comap (algebraMap R₀ R) <
          (cR ⟨i.1 + 1, by omega⟩).asIdeal.comap (algebraMap R₀ R)
        refine lt_of_le_of_ne (Ideal.comap_mono (cR.monotone (by
          show (⟨i.1, _⟩ : Fin (cR.length + 1)) ≤ ⟨i.1 + 1, _⟩; exact Nat.le_succ _))) ?_
        intro heq
        have hw_in : wR i ∈ R₀ :=
          hS₀_sub (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
        have h1 : (⟨wR i, hw_in⟩ : R₀) ∈ (cR ⟨i.1 + 1, by omega⟩).asIdeal.comap (algebraMap R₀ R) :=
          hwR_mem i
        rw [← heq] at h1
        exact hwR_nmem i h1
    }
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun l : LTSeries (PrimeSpectrum R₀) => (l.length : ℕ∞)) cR₀)
  have hreg₀ : IsRegularLocalRing R₀ :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R := R₀)
      ((WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hspan_le)).trans hdim₀_ge)
  let A : Type := Shrink.{0} R₀
  let eA : A ≃+* R₀ := Shrink.ringEquiv.{0} R₀
  let _ : Algebra A R := (R₀.subtype.comp eA.toRingHom).toAlgebra
  have hregA : IsRegularLocalRing A := IsRegularLocalRing.of_ringEquiv eA.symm
  have hlocalA : IsLocalHom (algebraMap A R) := by
    constructor
    intro a ha
    have h1 : IsUnit (eA a) := hlocalHom₀.map_nonunit (eA a) ha
    have h2 : IsUnit (eA.symm (eA a)) := h1.map eA.symm.toRingHom
    rwa [eA.symm_apply_apply] at h2
  have hflatA : Module.Flat A R := by
    apply Module.Flat.of_forall_isTrivialRelation
    intro l f x hrel
    have hrel₀ : ∑ i : Fin l, (eA (f i)) • x i = 0 := hrel
    obtain ⟨k, a, y, hxy, hfa⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel₀
    refine ⟨k, fun i j => eA.symm (a i j), y, fun i => ?_, fun j => ?_⟩
    · have h1 : ∀ j, algebraMap A R (eA.symm (a i j)) = algebraMap R₀ R (a i j) := fun j => by
        change (eA (eA.symm (a i j)) : R) = (a i j : R); simp
      simpa [Algebra.smul_def, h1] using hxy i
    · apply eA.injective
      simpa [map_sum, map_mul] using hfa j
  have hmax_mapA : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R := by
    have heq : (maximalIdeal A).map eA.toRingHom = maximalIdeal R₀ :=
      IsLocalRing.map_ringEquiv_maximalIdeal eA
    change (maximalIdeal A).map (R₀.subtype.comp eA.toRingHom) = maximalIdeal R
    rw [← Ideal.map_map, heq]
    exact hmax_map
  have hrowsM_in : ∀ (i : Fin bM) (j : Fin aM), rowsM i j ∈ R₀ := fun i j =>
    hS₀_sub (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  have hrowsN_in : ∀ (i : Fin bN) (j : Fin aN), rowsN i j ∈ R₀ := fun i j =>
    hS₀_sub (Or.inr ⟨(i, j), rfl⟩)
  let rowsM₀ : Fin bM → (Fin aM → A) := fun i j => eA.symm ⟨rowsM i j, hrowsM_in i j⟩
  let rowsN₀ : Fin bN → (Fin aN → A) := fun i j => eA.symm ⟨rowsN i j, hrowsN_in i j⟩
  have hrowsM_eq : (fun i : Fin bM => fun j : Fin aM => algebraMap A R (rowsM₀ i j)) = rowsM := by
    ext i j; change (eA (eA.symm ⟨rowsM i j, hrowsM_in i j⟩) : R) = rowsM i j; simp
  have hrowsN_eq : (fun i : Fin bN => fun j : Fin aN => algebraMap A R (rowsN₀ i j)) = rowsN := by
    ext i j; change (eA (eA.symm ⟨rowsN i j, hrowsN_in i j⟩) : R) = rowsN i j; simp
  obtain ⟨M₀, N₀, _, _, _, _, _, _, hfinA, hinterA⟩ :=
    descent_via_opaque_ring A R hmax_mapA M N hfin aM bM aN bN
      rowsM₀ rowsN₀
      ((Submodule.quotEquivOfEq _ _ (by rw [hrowsM_eq])).trans eM_pres)
      ((Submodule.quotEquivOfEq _ _ (by rw [hrowsN_eq])).trans eN_pres)
  exact ⟨A, inferInstance, hregA, M₀, N₀, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hfinA, hinterA⟩


theorem main : H1 → H2 → H3 → type_of% @SerreMultiplicityConjectures.intersectionMultiplicity_nonneg := by
  intro res add hard R _ _ M N _ _ _ _ _ _ h
  obtain ⟨A, _, _, M₀, N₀, _, _, _, _, _, _, hfin, ident⟩ := exists_countable_flat_descent R M N h
  rw [ident]
  exact small_nonneg res add hard A M₀ N₀ hfin
end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R2