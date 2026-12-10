import OMAStatements.S_mo_295691
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Proof of $L$-function of induced Galois representation

Source: https://mathoverflow.net/questions/295691

We prove the induction formula for local `L`-factors of continuous `ℓ`-adic representations
`V` of `H := Gal(L̄/K) ≤ G := Gal(L̄/L)` via:
1. Finite-dimensionality and continuity of `Ind_H^G V` (using openness of `H` in `G`).
2. Profinite Galois action on `𝓞 L̄` giving transitivity on primes above `p` and surjectivity
   of the decomposition group onto the residue automorphism group (hence existence of geometric
   Frobenius elements).
3. Independence of `det(1 - Fr_p X | W^{I_p})` from the choice of prime `Q | p` and lift `Fr_p`.
4. Explicit Mackey + inertia-invariant linear equivalence
   `(Ind_H^G V)^{I_{Q₀}} ≃ₗ[E] ∏_{P | p} (Fin f_P → V^{I_{Q_P}})` intertwining `σ₀` with the
   cyclic shift of length `f_P` twisted by `σ_P`.
5. Determinant factorization `L * U` for the cyclic shift block matrix, showing
   `det(1 - X • shift_τ) = (det(1 - X • τ)).comp (X ^ f_P)`, followed by evaluation at
   `N(p)^{-s}` using `N(P) = N(p)^{f_P}`.
-/

open OMA.S_mo_295691
open scoped NumberField Pointwise Polynomial TensorProduct

namespace OMAProof_mo_295691

section InducedProps

variable {L : Type*} [Field L] [NumberField L]
  (K : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L K]
  {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

private lemma finite_quotient_fixing :
    Finite (Gal(AlgebraicClosure L / L) ⧸ K.fixingSubgroup) :=
  Subgroup.quotient_finite_of_isOpen K.fixingSubgroup K.fixingSubgroup_isOpen

private noncomputable def repOfCoset (q : Gal(AlgebraicClosure L / L) ⧸ K.fixingSubgroup) :
    Gal(AlgebraicClosure L / L) :=
  (Quotient.out q)⁻¹

omit [NumberField L] [FiniteDimensional L K] in
private lemma mul_repOfCoset_inv_mem (x : Gal(AlgebraicClosure L / L)) :
    x * (repOfCoset K (QuotientGroup.mk x⁻¹))⁻¹ ∈ K.fixingSubgroup := by
  have h : QuotientGroup.mk (s := K.fixingSubgroup) (Quotient.out (QuotientGroup.mk x⁻¹)) =
      QuotientGroup.mk x⁻¹ := Quotient.out_eq _
  rw [QuotientGroup.eq] at h
  have hinv := K.fixingSubgroup.inv_mem h
  simpa [repOfCoset, mul_inv_rev] using hinv

omit [NumberField L] [FiniteDimensional L K] in
private lemma mk_inv_mul_eq (h : K.fixingSubgroup) (x : Gal(AlgebraicClosure L / L)) :
    QuotientGroup.mk (s := K.fixingSubgroup) (h.1 * x)⁻¹ =
      QuotientGroup.mk (s := K.fixingSubgroup) x⁻¹ := by
  rw [QuotientGroup.eq]
  simp [mul_inv_rev, mul_assoc, h.2]

private noncomputable def indLinearEquivPi (ρ : K.fixingSubgroup →* (V ≃ₗ[E] V)) :
    indModule K ρ ≃ₗ[E] ((Gal(AlgebraicClosure L / L) ⧸ K.fixingSubgroup) → V) where
  toFun f q := f.1 (repOfCoset K q)
  invFun φ := ⟨fun x =>
      ρ ⟨x * (repOfCoset K (QuotientGroup.mk x⁻¹))⁻¹, mul_repOfCoset_inv_mem K x⟩
        (φ (QuotientGroup.mk x⁻¹)),
    fun h x => by
      have hm := mk_inv_mul_eq K h x
      have hsub : (⟨h.1 * x * (repOfCoset K (QuotientGroup.mk (h.1 * x)⁻¹))⁻¹,
          mul_repOfCoset_inv_mem K (h.1 * x)⟩ : K.fixingSubgroup) =
        h * ⟨x * (repOfCoset K (QuotientGroup.mk x⁻¹))⁻¹, mul_repOfCoset_inv_mem K x⟩ := by
        ext
        simp
      change ρ _ (φ (QuotientGroup.mk (h.1 * x)⁻¹)) = _
      rw [hsub, hm, map_mul]
      rfl⟩
  left_inv f := Subtype.ext <| funext fun x => by
    change ρ ⟨x * (repOfCoset K (QuotientGroup.mk x⁻¹))⁻¹, _⟩
      (f.1 (repOfCoset K (QuotientGroup.mk x⁻¹))) = f.1 x
    rw [← f.2]
    simp [mul_assoc]
  right_inv φ := funext fun q => by
    have hq : QuotientGroup.mk (s := K.fixingSubgroup) (repOfCoset K q)⁻¹ = q := by
      simp [repOfCoset, Quotient.out_eq]
    have h1 : (⟨repOfCoset K q * (repOfCoset K (QuotientGroup.mk (repOfCoset K q)⁻¹))⁻¹,
        mul_repOfCoset_inv_mem K (repOfCoset K q)⟩ : K.fixingSubgroup) = 1 := by
      ext
      simp [hq]
    change ρ _ (φ (QuotientGroup.mk (repOfCoset K q)⁻¹)) = φ q
    rw [h1, hq, map_one]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma indModule_finiteDimensional [FiniteDimensional E V]
    (ρ : K.fixingSubgroup →* (V ≃ₗ[E] V)) :
    FiniteDimensional E (indModule K ρ) := by
  have := finite_quotient_fixing K
  exact (indLinearEquivPi K ρ).symm.finiteDimensional

omit [NumberField L] in
private lemma indAction_continuous [TopologicalSpace V]
    (ρ : ContinuousRepresentation K.fixingSubgroup E V) :
    Continuous (fun gv : Gal(AlgebraicClosure L / L) × indModule K ρ.action =>
      indAction K ρ.action gv.1 gv.2) := by
  classical
  refine continuous_induced_rng.mpr ?_
  rw [continuous_pi_iff]
  intro x
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, f₀⟩
  let U : Set (Gal(AlgebraicClosure L / L)) :=
    {g | x * g * (x * g₀)⁻¹ ∈ K.fixingSubgroup}
  have hU_open : IsOpen U :=
    K.fixingSubgroup_isOpen.preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  have hU_mem : g₀ ∈ U := by
    simp [U]
  let F : Gal(AlgebraicClosure L / L) × indModule K ρ.action → V := fun gv =>
    if hg : x * gv.1 * (x * g₀)⁻¹ ∈ K.fixingSubgroup then
      ρ.action ⟨x * gv.1 * (x * g₀)⁻¹, hg⟩ (gv.2.1 (x * g₀))
    else
      gv.2.1 (x * gv.1)
  have hF_eq : (fun gv : Gal(AlgebraicClosure L / L) × indModule K ρ.action =>
      (indAction K ρ.action gv.1 gv.2).1 x) =ᶠ[nhds (g₀, f₀)] F := by
    filter_upwards [(hU_open.prod isOpen_univ).mem_nhds ⟨hU_mem, trivial⟩] with gv hgv
    have hmem : x * gv.1 * (x * g₀)⁻¹ ∈ K.fixingSubgroup := hgv.1
    change gv.2.1 (x * gv.1) = F gv
    dsimp only [F]
    rw [dif_pos hmem]
    have hmul : x * gv.1 = (x * gv.1 * (x * g₀)⁻¹) * (x * g₀) := by group
    rw [← show gv.2.1 ((x * gv.1 * (x * g₀)⁻¹) * (x * g₀)) = gv.2.1 (x * gv.1) by
      rw [← hmul]]
    exact gv.2.2 ⟨x * gv.1 * (x * g₀)⁻¹, hmem⟩ (x * g₀)
  have hsub : Continuous (fun gv : U × indModule K ρ.action =>
      (⟨x * gv.1.1 * (x * g₀)⁻¹, gv.1.2⟩ : K.fixingSubgroup)) :=
    (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).subtype_mk _)
  have hev : Continuous (fun gv : U × indModule K ρ.action => gv.2.1 (x * g₀)) :=
    (continuous_apply (x * g₀)).comp (continuous_subtype_val.comp continuous_snd)
  have hcomp : Continuous (fun gv : U × indModule K ρ.action =>
      ρ.action ⟨x * gv.1.1 * (x * g₀)⁻¹, gv.1.2⟩ (gv.2.1 (x * g₀))) :=
    ρ.continuous_action.comp (hsub.prodMk hev)
  have hopen_prod : IsOpen (U ×ˢ (Set.univ : Set (indModule K ρ.action))) :=
    hU_open.prod isOpen_univ
  have hemb := IsOpen.isOpenEmbedding_subtypeVal hopen_prod
  have hcont_sub : Continuous (fun z : ↥(U ×ˢ (Set.univ : Set (indModule K ρ.action))) =>
      F z.1) := by
    refine (hcomp.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      fun z => z.2.1).prodMk (continuous_snd.comp continuous_subtype_val))).congr
      fun z => by
        dsimp only [F, Function.comp_def]
        split_ifs with h
        · rfl
        · exact absurd z.2.1 h
  have hFat : ContinuousAt F (g₀, f₀) :=
    (hemb.continuousAt_iff (x := ⟨(g₀, f₀), hU_mem, trivial⟩)).mp hcont_sub.continuousAt
  exact hFat.congr hF_eq.symm

end InducedProps

section ProfiniteGalois

private lemma isInvariant_gal (L : Type*) [Field L] [NumberField L] :
    Algebra.IsInvariant (𝓞 L) (𝓞 (AlgebraicClosure L)) Gal(AlgebraicClosure L / L) := by
  refine ⟨fun b hb => ?_⟩
  have hmem : (b : AlgebraicClosure L) ∈ IntermediateField.fixedField
      (⊤ : Subgroup Gal(AlgebraicClosure L / L)) := fun g =>
    congrArg Subtype.val (hb g.1)
  have hbot : IntermediateField.fixedField (⊤ : Subgroup Gal(AlgebraicClosure L / L)) = ⊥ := by
    rw [← IntermediateField.fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup]
  rw [hbot, IntermediateField.mem_bot] at hmem
  obtain ⟨x, hx⟩ := hmem
  have hint : IsIntegral ℤ x := by
    rw [← isIntegral_algebraMap_iff (algebraMap L (AlgebraicClosure L)).injective, hx]
    exact b.2
  exact ⟨⟨x, hint⟩, Subtype.ext hx⟩

private lemma isInvariant_fixing (L : Type*) [Field L] [NumberField L]
    (K : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L K] :
    Algebra.IsInvariant (𝓞 K) (𝓞 (AlgebraicClosure L)) K.fixingSubgroup := by
  refine ⟨fun b hb => ?_⟩
  have hmem : (b : AlgebraicClosure L) ∈ IntermediateField.fixedField K.fixingSubgroup :=
    fun g => congrArg Subtype.val (hb g)
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem
  have hint : IsIntegral ℤ (⟨b.1, hmem⟩ : K) := by
    rw [← isIntegral_algebraMap_iff (algebraMap (↥K) (AlgebraicClosure L)).injective]
    exact b.2
  exact ⟨⟨⟨b.1, hmem⟩, hint⟩, Subtype.ext rfl⟩

private lemma compactSpace_fixing (L : Type*) [Field L] [NumberField L]
    (K : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L K] :
    CompactSpace K.fixingSubgroup :=
  isCompact_iff_compactSpace.mp K.fixingSubgroup_isClosed.isCompact

private lemma continuousSMul_gal_discrete (L : Type*) [Field L] [NumberField L] :
    letI : TopologicalSpace (𝓞 (AlgebraicClosure L)) := ⊥
    haveI : DiscreteTopology (𝓞 (AlgebraicClosure L)) := ⟨rfl⟩
    ContinuousSMul Gal(AlgebraicClosure L / L) (𝓞 (AlgebraicClosure L)) := by
  let : TopologicalSpace (𝓞 (AlgebraicClosure L)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure L)) := ⟨rfl⟩
  refine ⟨continuous_iff_continuousAt.mpr ?_⟩
  rintro ⟨g₀, b₀⟩
  rw [ContinuousAt, show nhds ((g₀, b₀).1 • (g₀, b₀).2) = pure (g₀ • b₀) from
    congrFun (nhds_discrete _) _, Filter.tendsto_pure]
  have hstab : MulAction.stabilizer Gal(AlgebraicClosure L / L) b₀ =
      MulAction.stabilizer Gal(AlgebraicClosure L / L) (b₀ : AlgebraicClosure L) := by
    ext g
    exact Subtype.ext_iff
  have hopen : IsOpen ((MulAction.stabilizer Gal(AlgebraicClosure L / L) b₀ :
      Subgroup Gal(AlgebraicClosure L / L)) : Set Gal(AlgebraicClosure L / L)) := by
    rw [hstab]
    exact stabilizer_isOpen_of_isIntegral (b₀ : AlgebraicClosure L)
  have hcos : IsOpen (g₀ • ((MulAction.stabilizer Gal(AlgebraicClosure L / L) b₀ :
      Subgroup Gal(AlgebraicClosure L / L)) : Set Gal(AlgebraicClosure L / L))) :=
    hopen.leftCoset g₀
  filter_upwards [(hcos.prod (isOpen_discrete {b₀})).mem_nhds
    ⟨⟨1, one_mem _, mul_one g₀⟩, rfl⟩] with gb hgb
  rcases hgb.1 with ⟨s, hs, hgs⟩
  have hb : gb.2 = b₀ := hgb.2
  change gb.1 • gb.2 = g₀ • b₀
  rw [← hgs, hb]
  change (g₀ * s) • b₀ = g₀ • b₀
  rw [mul_smul]
  exact congrArg (g₀ • ·) hs

private lemma continuousSMul_fixing_discrete (L : Type*) [Field L] [NumberField L]
    (K : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L K] :
    letI : TopologicalSpace (𝓞 (AlgebraicClosure L)) := ⊥
    haveI : DiscreteTopology (𝓞 (AlgebraicClosure L)) := ⟨rfl⟩
    ContinuousSMul K.fixingSubgroup (𝓞 (AlgebraicClosure L)) := by
  let : TopologicalSpace (𝓞 (AlgebraicClosure L)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure L)) := ⟨rfl⟩
  have := continuousSMul_gal_discrete L
  refine ⟨continuous_smul.comp (f := fun p : K.fixingSubgroup × 𝓞 (AlgebraicClosure L) =>
    (p.1.1, p.2)) ?_⟩
  exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

private lemma exists_smul_primes_over {A B Γ : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group Γ] [MulSemiringAction Γ B] [SMulCommClass Γ A B]
    [TopologicalSpace Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [IsTopologicalGroup Γ]
    [Algebra.IsInvariant A B Γ]
    (hcont : letI : TopologicalSpace B := ⊥
      haveI : DiscreteTopology B := ⟨rfl⟩
      ContinuousSMul Γ B)
    {p : Ideal A} {Q₁ Q₂ : Ideal B} [Q₁.IsPrime] [Q₂.IsPrime] [Q₁.LiesOver p] [Q₂.LiesOver p] :
    ∃ g : Γ, Q₂ = g • Q₁ := by
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have := hcont
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite Q₁ Q₂
    ((Q₁.over_def p).symm.trans (Q₂.over_def p))

private lemma exists_prime_over_ringOfIntegers {F : Type*} [Field F] [NumberField F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsIntegral F E]
    (p : Ideal (𝓞 F)) [p.IsPrime] :
    ∃ (Q : Ideal (𝓞 E)), Q.IsPrime ∧ Q.LiesOver p := by
  have : Algebra.IsIntegral (𝓞 F) (𝓞 E) := by
    refine ⟨fun x => IsIntegral.tower_top (R := ℤ) (A := 𝓞 F) x.isIntegral⟩
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 E)) := fun a b h => by
    apply NumberField.RingOfIntegers.coe_injective (K := F)
    apply (algebraMap F E).injective
    have := congrArg (algebraMap (𝓞 E) E) h
    simpa [← IsScalarTower.algebraMap_apply] using this
  have hcom : (⊥ : Ideal (𝓞 E)).comap (algebraMap (𝓞 F) (𝓞 E)) ≤ p := by
    intro a ha
    have : a = 0 := hinj (by simpa using ha)
    simp [this]
  obtain ⟨Q, _, hQp, hQo⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal (𝓞 E)) hcom
  exact ⟨Q, hQp, ⟨hQo.symm⟩⟩

private lemma finite_quot_of_ne_bot {A : Type*} [CommRing A] [IsDedekindDomain A]
    [Module.Free ℤ A] [Module.Finite ℤ A] {p : Ideal A} (hp : p ≠ ⊥) : Finite (A ⧸ p) :=
  (Ideal.absNorm_ne_zero_iff p).mp (mt Ideal.absNorm_eq_zero_iff.mp hp)

private lemma exists_geomFrob_of_profinite {A B Γ : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsDedekindDomain A] [Module.Free ℤ A] [Module.Finite ℤ A]
    [Group Γ] [MulSemiringAction Γ B] [SMulCommClass Γ A B]
    [TopologicalSpace Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [IsTopologicalGroup Γ]
    [Algebra.IsInvariant A B Γ]
    (hcont : letI : TopologicalSpace B := ⊥
      haveI : DiscreteTopology B := ⟨rfl⟩
      ContinuousSMul Γ B)
    (hnotf : ¬ IsField A)
    {p : Ideal A} [p.IsMaximal] {Q : Ideal B} [Q.IsPrime] [Q.LiesOver p] :
    ∃ σ : Γ, IsGeomFrob A σ Q := by
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have := hcont
  have : Algebra.IsIntegral A B :=
    Algebra.IsInvariant.isIntegral_of_profinite (A := A) (B := B) (G := Γ)
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q p
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have hp_ne : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField inferInstance hnotf
  have : Finite (A ⧸ p) := finite_quot_of_ne_bot hp_ne
  let : Fintype (A ⧸ p) := Fintype.ofFinite _
  have : Algebra.IsAlgebraic (A ⧸ p) (B ⧸ Q) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hi : IsIntegral A (Ideal.Quotient.mk Q b) :=
      (Algebra.IsIntegral.isIntegral (R := A) b).map (Ideal.Quotient.mkₐ A Q)
    have hi' : IsIntegral (A ⧸ p) (Ideal.Quotient.mk Q b) :=
      IsIntegral.tower_top hi
    exact hi'.isAlgebraic
  let φ : (B ⧸ Q) ≃ₐ[A ⧸ p] (B ⧸ Q) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (A ⧸ p) (B ⧸ Q)
  obtain ⟨τ, hτ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Γ) p Q φ
  refine ⟨τ.1⁻¹, fun b => ?_⟩
  rw [inv_inv, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow]
  have hev := DFunLike.congr_fun hτ (Ideal.Quotient.mk Q b)
  rw [Ideal.Quotient.stabilizerHom_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at hev
  have hcard : Nat.card (A ⧸ Q.under A) = Fintype.card (A ⧸ p) := by
    have h1 := congrArg (fun I : Ideal A => Nat.card (A ⧸ I))
      (Q.over_def p).symm
    exact h1.trans (Nat.card_eq_fintype_card (α := A ⧸ p))
  rw [hcard]
  exact sub_eq_zero.mpr hev

end ProfiniteGalois

section LocalLFactorInvariance

private lemma localLFactorPoly_congr_end {E M N : Type*} [Field E]
    [AddCommGroup M] [Module E M] [AddCommGroup N] [Module E N]
    {f : M →ₗ[E] M} {g : N →ₗ[E] N} (e : M → N) (einv : N → M)
    (hadd : ∀ x y, e (x + y) = e x + e y) (hsmul : ∀ (c : E) x, e (c • x) = c • e x)
    (hl : ∀ x, einv (e x) = x) (hr : ∀ y, e (einv y) = y)
    (he : ∀ x, e (f x) = g (e x)) :
    LinearMap.det (LinearMap.id - (Polynomial.X : E[X]) • f.baseChange E[X]) =
      LinearMap.det (LinearMap.id - (Polynomial.X : E[X]) • g.baseChange E[X]) := by
  let eL : M ≃ₗ[E] N :=
    { toFun := e
      invFun := einv
      left_inv := hl
      right_inv := hr
      map_add' := hadd
      map_smul' := hsmul }
  let eX : (E[X] ⊗[E] M) ≃ₗ[E[X]] (E[X] ⊗[E] N) := eL.baseChange E E[X] M N
  have hconj : eX.toLinearMap ∘ₗ (LinearMap.id - (Polynomial.X : E[X]) • f.baseChange E[X]) ∘ₗ
      eX.symm.toLinearMap = LinearMap.id - (Polynomial.X : E[X]) • g.baseChange E[X] := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul p n =>
      simp [eX, eL, he, hr]
  rw [← hconj, LinearMap.det_conj]

private lemma mem_inertia_smul_iff {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B]
    {Q : Ideal B} {g u : G} :
    u ∈ (g • Q).inertia G ↔ g⁻¹ * u * g ∈ Q.inertia G := by
  constructor
  · intro hu x
    have heq : (g⁻¹ * u * g) • x - x = g⁻¹ • (u • (g • x) - g • x) := by
      simp [smul_sub, mul_smul]
    rw [heq]
    exact (Ideal.mem_pointwise_smul_iff_inv_smul_mem (a := g) (S := Q)).mp (hu (g • x))
  · intro hu x
    change u • x - x ∈ g • Q
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    simpa [smul_sub, mul_smul] using hu (g⁻¹ • x)

private lemma geomFrob_conj_inertia_local {R B G : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G R B]
    {Q : Ideal B} [Q.IsPrime] {σ : G} (hσ : IsGeomFrob R σ Q) :
    ∀ u ∈ Q.inertia G, σ⁻¹ * u * σ ∈ Q.inertia G := fun u hu x => by
  have hstab : σ ∈ MulAction.stabilizer G Q :=
    (Subgroup.inv_mem_iff _).mp (IsArithFrobAt.mem_stabilizer hσ)
  have heq : (σ⁻¹ * u * σ) • x - x = σ⁻¹ • (u • (σ • x) - σ • x) := by
    simp [smul_sub, mul_smul]
  rw [heq]
  exact (Ideal.mem_pointwise_smul_iff_inv_smul_mem (a := σ) (S := Q)).mp
    (hstab.symm ▸ hu (σ • x))

end LocalLFactorInvariance

section CyclicShiftDet

open Matrix

private def cyclicShiftLin {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    {f : ℕ} (hf : 0 < f) (τ : W →ₗ[E] W) :
    (Fin f → W) →ₗ[E] (Fin f → W) where
  toFun w i :=
    if h : i.1 + 1 < f then w ⟨i.1 + 1, h⟩ else τ (w ⟨0, hf⟩)
  map_add' w₁ w₂ := funext fun i => by
    dsimp
    split_ifs <;> simp [map_add]
  map_smul' c w := funext fun i => by
    dsimp
    split_ifs <;> simp [map_smul]

private def cyclicShiftMat {R ι : Type*} [CommRing R] [DecidableEq ι]
    {f : ℕ} (T : Matrix ι ι R) :
    Matrix (Fin f × ι) (Fin f × ι) R :=
  fun p q =>
    if p.1.1 + 1 < f then
      if q.1.1 = p.1.1 + 1 ∧ p.2 = q.2 then 1 else 0
    else
      if q.1.1 = 0 then T p.2 q.2 else 0

private noncomputable def shiftFactorL {E ι : Type*} [Field E] [DecidableEq ι]
    {f : ℕ} (hf : 0 < f) (T : Matrix ι ι E) :
    Matrix (Fin f × ι) (Fin f × ι) E[X] :=
  let last : Fin f := ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩
  fun p q =>
    if p.1 = q.1 then
      if p.2 = q.2 then 1 else 0
    else if p.1 = last then
      -(Polynomial.X ^ (q.1.1 + 1) * Polynomial.C (T p.2 q.2))
    else 0

private noncomputable def shiftFactorU {E ι : Type*} [Field E] [DecidableEq ι]
    {f : ℕ} (hf : 0 < f) (T : Matrix ι ι E) :
    Matrix (Fin f × ι) (Fin f × ι) E[X] :=
  let last : Fin f := ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩
  fun p q =>
    if p.1 = q.1 then
      if p.1 = last then
        (if p.2 = q.2 then 1 else 0) - Polynomial.X ^ f * Polynomial.C (T p.2 q.2)
      else
        if p.2 = q.2 then 1 else 0
    else if p.1.1 + 1 = q.1.1 then
      if p.2 = q.2 then -Polynomial.X else 0
    else 0

private lemma shiftFactor_mul {E ι : Type*} [Field E] [Fintype ι] [DecidableEq ι]
    {f : ℕ} (hf : 0 < f) (T : Matrix ι ι E) :
    shiftFactorL hf T * shiftFactorU hf T =
      1 - (Polynomial.X : E[X]) • (cyclicShiftMat T).map Polynomial.C := by
  let last : Fin f := ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩
  ext ⟨i, a⟩ ⟨k, c⟩
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases hi : i = last
  · subst hi
    have hnotlt : ¬ (last.1 + 1 < f) := by simp [last]; omega
    simp only [cyclicShiftMat, if_neg hnotlt]
    by_cases hk : k = last
    · subst hk
      by_cases hf1 : f = 1
      · subst hf1
        have hlast0 : last = 0 := by ext; simp [last]
        rw [Fin.sum_univ_one]
        simp [shiftFactorL, shiftFactorU, hlast0, last]
      · let prev : Fin f := ⟨f - 2, by omega⟩
        have hprev_ne : prev ≠ last := by
          intro h; have := congrArg Fin.val h; simp [prev, last] at this; omega
        have hsum_j : ∑ j : Fin f, ∑ b : ι,
            shiftFactorL hf T (last, a) (j, b) * shiftFactorU hf T (j, b) (last, c) =
            (∑ b : ι, shiftFactorL hf T (last, a) (last, b) *
              shiftFactorU hf T (last, b) (last, c)) +
            (∑ b : ι, shiftFactorL hf T (last, a) (prev, b) *
              shiftFactorU hf T (prev, b) (last, c)) := by
          rw [← Finset.sum_add_sum_compl {last, prev}]
          have hzero : ∑ j ∈ ({last, prev} : Finset (Fin f))ᶜ, ∑ b : ι,
              shiftFactorL hf T (last, a) (j, b) * shiftFactorU hf T (j, b) (last, c) = 0 := by
            refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun b _ => ?_
            simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have h1 : j.1 + 1 ≠ last.1 := by
              intro hval; apply hj.2; ext; simp [prev, last] at hval ⊢; omega
            simp [shiftFactorU, hj.1, h1]
          rw [hzero, add_zero, Finset.sum_pair hprev_ne.symm]
        rw [hsum_j]
        have h1 : ∑ b : ι, shiftFactorL hf T (last, a) (last, b) *
            shiftFactorU hf T (last, b) (last, c) =
            (if a = c then 1 else 0) - Polynomial.X ^ f * Polynomial.C (T a c) := by
          simp [shiftFactorL, shiftFactorU, last]
        have h2 : ∑ b : ι, shiftFactorL hf T (last, a) (prev, b) *
            shiftFactorU hf T (prev, b) (last, c) =
            Polynomial.X ^ f * Polynomial.C (T a c) := by
          have hps : prev.1 + 1 = last.1 := by simp [prev, last]; omega
          have hpf : prev.1 + 1 + 1 = f := by simp [prev]; omega
          rw [Finset.sum_eq_single c]
          · dsimp only [shiftFactorL, shiftFactorU]
            have hne1 : last ≠ prev := hprev_ne.symm
            have hlast_eq : last = ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩ := rfl
            rw [if_neg hne1, if_pos hlast_eq, if_neg hprev_ne, if_pos hps, if_pos rfl]
            rw [neg_mul_neg]
            calc (Polynomial.X : E[X]) ^ (prev.1 + 1) * Polynomial.C (T a c) * Polynomial.X
                = (Polynomial.X : E[X]) ^ (prev.1 + 1 + 1) * Polynomial.C (T a c) := by
                    rw [pow_succ]; ring
              _ = Polynomial.X ^ f * Polynomial.C (T a c) := by rw [hpf]
          · intro b _ hbc
            dsimp only [shiftFactorU]
            rw [if_neg hprev_ne, if_pos hps, if_neg hbc, mul_zero]
          · intro h; exact absurd (Finset.mem_univ c) h
        rw [h1, h2, sub_add_cancel]
        have hlast_ne0 : last.1 ≠ 0 := by simp [last]; omega
        simp [hlast_ne0]
    · have hk_lt : k.1 < last.1 :=
        lt_of_le_of_ne (by simp [last]; omega) (fun h => hk (Fin.ext h))
      by_cases hk0 : k.1 = 0
      · have hsum_j : ∑ j : Fin f, ∑ b : ι,
            shiftFactorL hf T (last, a) (j, b) * shiftFactorU hf T (j, b) (k, c) =
            ∑ b : ι, shiftFactorL hf T (last, a) (k, b) *
              shiftFactorU hf T (k, b) (k, c) := by
          refine Finset.sum_eq_single k (fun j _ hjk => ?_) (fun h => absurd (Finset.mem_univ k) h)
          refine Finset.sum_eq_zero fun b _ => ?_
          have hno : j.1 + 1 ≠ k.1 := by omega
          simp [shiftFactorU, hjk, hno]
        rw [hsum_j]
        simp [shiftFactorL, shiftFactorU, hk, hk0, Ne.symm hk, last]
      · let prev : Fin f := ⟨k.1 - 1, by omega⟩
        have hprev_ne_k : prev ≠ k := by
          intro h; have := congrArg Fin.val h; simp [prev] at this; omega
        have hprev_ne_last : prev ≠ last := by
          intro h; have := congrArg Fin.val h; simp [prev, last] at this; omega
        have hsum_j : ∑ j : Fin f, ∑ b : ι,
            shiftFactorL hf T (last, a) (j, b) * shiftFactorU hf T (j, b) (k, c) =
            (∑ b : ι, shiftFactorL hf T (last, a) (k, b) *
              shiftFactorU hf T (k, b) (k, c)) +
            (∑ b : ι, shiftFactorL hf T (last, a) (prev, b) *
              shiftFactorU hf T (prev, b) (k, c)) := by
          rw [← Finset.sum_add_sum_compl {k, prev}]
          have hzero : ∑ j ∈ ({k, prev} : Finset (Fin f))ᶜ, ∑ b : ι,
              shiftFactorL hf T (last, a) (j, b) * shiftFactorU hf T (j, b) (k, c) = 0 := by
            refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun b _ => ?_
            simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have h1 : j.1 + 1 ≠ k.1 := by
              intro hval; apply hj.2; ext; simp [prev]; omega
            simp [shiftFactorU, hj.1, h1]
          rw [hzero, add_zero, Finset.sum_pair hprev_ne_k.symm]
        rw [hsum_j]
        have h1 : ∑ b : ι, shiftFactorL hf T (last, a) (k, b) *
            shiftFactorU hf T (k, b) (k, c) =
            -(Polynomial.X ^ (k.1 + 1) * Polynomial.C (T a c)) := by
          simp [shiftFactorL, shiftFactorU, hk, Ne.symm hk, last]
        have h2 : ∑ b : ι, shiftFactorL hf T (last, a) (prev, b) *
            shiftFactorU hf T (prev, b) (k, c) =
            Polynomial.X ^ (k.1 + 1) * Polynomial.C (T a c) := by
          have hps : prev.1 + 1 = k.1 := by simp [prev]; omega
          rw [Finset.sum_eq_single c]
          · dsimp only [shiftFactorL, shiftFactorU]
            have hne1 : last ≠ prev := hprev_ne_last.symm
            have hlast_eq : last = ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩ := rfl
            rw [if_neg hne1, if_pos hlast_eq, if_neg hprev_ne_k, if_pos hps, if_pos rfl]
            rw [neg_mul_neg]
            calc (Polynomial.X : E[X]) ^ (prev.1 + 1) * Polynomial.C (T a c) * Polynomial.X
                = (Polynomial.X : E[X]) ^ (prev.1 + 1 + 1) * Polynomial.C (T a c) := by
                    rw [pow_succ]; ring
              _ = Polynomial.X ^ (k.1 + 1) * Polynomial.C (T a c) := by rw [hps]
          · intro b _ hbc
            dsimp only [shiftFactorU]
            rw [if_neg hprev_ne_k, if_pos hps, if_neg hbc, mul_zero]
          · intro h; exact absurd (Finset.mem_univ c) h
        rw [h1, h2, neg_add_cancel]
        simp [hk0, Ne.symm hk]
  · have hilt : i.1 + 1 < f := by
      have : i.1 ≠ f - 1 := fun h => hi (Fin.ext h)
      omega
    have hsum_j : ∑ j : Fin f, ∑ b : ι,
        shiftFactorL hf T (i, a) (j, b) * shiftFactorU hf T (j, b) (k, c) =
        shiftFactorU hf T (i, a) (k, c) := by
      rw [Finset.sum_eq_single i]
      · simp [shiftFactorL]
      · intro j _ hji
        exact Finset.sum_eq_zero fun b _ => by simp [shiftFactorL, hi, Ne.symm hji, last]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum_j]
    have hne_last : i ≠ ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩ := hi
    dsimp only [cyclicShiftMat, shiftFactorU]
    rw [if_pos hilt]
    by_cases hik : i = k
    · subst hik
      have hne : ¬ (i.1 = i.1 + 1) := by omega
      rw [if_pos rfl, if_neg hne_last]
      by_cases hac : a = c <;> simp [hac]
    · rw [if_neg hik]
      by_cases hsucc : i.1 + 1 = k.1
      · rw [if_pos hsucc]
        by_cases hac : a = c <;> simp [hik, hsucc.symm, hac]
      · rw [if_neg hsucc]
        simp [hik, Ne.symm hsucc]

private lemma det_shiftFactorL {E ι : Type*} [Field E] [Fintype ι] [DecidableEq ι]
    {f : ℕ} (hf : 0 < f) (T : Matrix ι ι E) :
    (shiftFactorL hf T).det = 1 := by
  let last : Fin f := ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩
  rw [Matrix.twoBlockTriangular_det (shiftFactorL hf T) (fun p => p.1 = last)]
  · have h1 : Matrix.toSquareBlockProp (shiftFactorL hf T) (fun p => p.1 = last) = 1 := by
      refine Matrix.ext fun ⟨⟨i, a⟩, hi⟩ ⟨⟨j, b⟩, hj⟩ => ?_
      have hi' : i = last := hi
      have hj' : j = last := hj
      subst hi' hj'
      change shiftFactorL hf T (last, a) (last, b) =
        (1 : Matrix {p : Fin f × ι // p.1 = last} {p : Fin f × ι // p.1 = last} E[X])
          ⟨(last, a), hi⟩ ⟨(last, b), hj⟩
      dsimp only [shiftFactorL]
      rw [if_pos rfl, Matrix.one_apply]
      simp
    have h2 : Matrix.toSquareBlockProp (shiftFactorL hf T) (fun p => ¬ p.1 = last) = 1 := by
      refine Matrix.ext fun ⟨⟨i, a⟩, hi⟩ ⟨⟨j, b⟩, hj⟩ => ?_
      have hne : i ≠ last := hi
      change shiftFactorL hf T (i, a) (j, b) =
        (1 : Matrix {p : Fin f × ι // ¬ p.1 = last} {p : Fin f × ι // ¬ p.1 = last} E[X])
          ⟨(i, a), hi⟩ ⟨(j, b), hj⟩
      dsimp only [shiftFactorL]
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        simp
      · rw [if_neg hij, if_neg hne]
        simp [hij]
    rw [h1, h2, Matrix.det_one, Matrix.det_one, mul_one]
  · rintro ⟨i, a⟩ hi ⟨j, b⟩ hj
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    have hnl : i ≠ last := hi
    dsimp only [shiftFactorL]
    rw [if_neg hne, if_neg hnl]

private lemma det_shiftFactorU {E ι : Type*} [Field E] [Fintype ι] [DecidableEq ι]
    {f : ℕ} (hf : 0 < f) (T : Matrix ι ι E) :
    (shiftFactorU hf T).det =
      ((1 : Matrix ι ι E[X]) - (Polynomial.X : E[X]) ^ f • T.map Polynomial.C).det := by
  let last : Fin f := ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩
  have htri : (shiftFactorU hf T).BlockTriangular Prod.fst := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hlt
    change j.1 < i.1 at hlt
    have hne : i ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hns : i.1 + 1 ≠ j.1 := by omega
    simp [shiftFactorU, hne, hns]
  rw [htri.det]
  by_cases hι : Nonempty ι
  · have himg : Finset.univ.image (Prod.fst : Fin f × ι → Fin f) = Finset.univ := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨(i, Classical.arbitrary ι), rfl⟩
    rw [himg, Finset.prod_eq_single last]
    · let eqv : {p : Fin f × ι // p.1 = last} ≃ ι :=
        { toFun := fun p => p.1.2
          invFun := fun a => ⟨(last, a), rfl⟩
          left_inv := fun ⟨⟨i, a⟩, hi⟩ => Subtype.ext (Prod.ext hi.symm rfl)
          right_inv := fun _ => rfl }
      rw [← Matrix.det_submatrix_equiv_self eqv.symm]
      congr 1
      refine Matrix.ext fun a b => ?_
      change shiftFactorU hf T (last, a) (last, b) =
        (1 : Matrix ι ι E[X]) a b - (Polynomial.X : E[X]) ^ f * Polynomial.C (T a b)
      dsimp only [shiftFactorU]
      rw [if_pos rfl, if_pos rfl]
      simp [Matrix.one_apply]
    · intro i _ hi
      let eqv : {p : Fin f × ι // p.1 = i} ≃ ι :=
        { toFun := fun p => p.1.2
          invFun := fun a => ⟨(i, a), rfl⟩
          left_inv := fun ⟨⟨j, a⟩, hj⟩ => Subtype.ext (Prod.ext hj.symm rfl)
          right_inv := fun _ => rfl }
      have hsub : ((shiftFactorU hf T).toSquareBlock Prod.fst i).det =
          (((shiftFactorU hf T).toSquareBlock Prod.fst i).submatrix eqv.symm eqv.symm).det :=
        (Matrix.det_submatrix_equiv_self eqv.symm _).symm
      rw [hsub]
      have hmat : ((shiftFactorU hf T).toSquareBlock Prod.fst i).submatrix
          eqv.symm eqv.symm = 1 := by
        refine Matrix.ext fun a b => ?_
        have hne : i ≠ ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩ := hi
        change shiftFactorU hf T (i, a) (i, b) = if a = b then 1 else 0
        dsimp only [shiftFactorU]
        rw [if_pos rfl, if_neg hne]
      rw [hmat, Matrix.det_one]
    · intro h; exact absurd (Finset.mem_univ last) h
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp

private lemma det_one_sub_X_cyclicShift {E W : Type*} [Field E]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    {f : ℕ} (hf : 0 < f) (τ : W →ₗ[E] W) :
    LinearMap.det (LinearMap.id - (Polynomial.X : E[X]) • (cyclicShiftLin hf τ).baseChange E[X]) =
      (LinearMap.det (LinearMap.id - (Polynomial.X : E[X]) • τ.baseChange E[X])).comp
        (Polynomial.X ^ f) := by
  classical
  let ι := Module.Free.ChooseBasisIndex E W
  let b : Module.Basis ι E W := Module.Free.chooseBasis E W
  let T : Matrix ι ι E := LinearMap.toMatrix b b τ
  let bF : Module.Basis (Fin f × ι) E (Fin f → W) :=
    (Pi.basis fun _ : Fin f => b).reindex (Equiv.sigmaEquivProd (Fin f) ι)
  have hmat : LinearMap.toMatrix bF bF (cyclicShiftLin hf τ) = cyclicShiftMat T := by
    ext ⟨i, a⟩ ⟨j, c⟩
    rw [LinearMap.toMatrix_apply]
    have hbF_j : bF (j, c) = Pi.single j (b c) := by
      simp [bF, Pi.basis_apply]
    rw [hbF_j]
    have hcoord : ∀ v : Fin f → W, bF.repr v (i, a) = b.repr (v i) a := fun v => by
      simp [bF]
    rw [hcoord]
    simp only [cyclicShiftLin, LinearMap.coe_mk, AddHom.coe_mk, cyclicShiftMat]
    split_ifs with hilt hcond hzero
    · have hj : (⟨i.1 + 1, hilt⟩ : Fin f) = j := Fin.ext hcond.1.symm
      rw [hj, Pi.single_eq_same, hcond.2, b.repr_self, Finsupp.single_eq_same]
    · by_cases hj : j.1 = i.1 + 1
      · have hj' : (⟨i.1 + 1, hilt⟩ : Fin f) = j := Fin.ext hj.symm
        rw [hj', Pi.single_eq_same]
        have hac : c ≠ a := fun h => hcond ⟨hj, h.symm⟩
        simp [b.repr_self, hac]
      · have hj' : (⟨i.1 + 1, hilt⟩ : Fin f) ≠ j := fun h => hj (congrArg Fin.val h).symm
        simp [Pi.single_eq_of_ne hj']
    · have hj' : (⟨0, hf⟩ : Fin f) = j := Fin.ext hzero.symm
      rw [hj', Pi.single_eq_same]
      exact (LinearMap.toMatrix_apply b b τ a c).symm
    · have hj' : (⟨0, hf⟩ : Fin f) ≠ j := fun h => hzero (congrArg Fin.val h).symm
      simp [Pi.single_eq_of_ne hj', map_zero]
  have hlhs : LinearMap.det
      (LinearMap.id - (Polynomial.X : E[X]) • (cyclicShiftLin hf τ).baseChange E[X]) =
      ((1 : Matrix (Fin f × ι) (Fin f × ι) E[X]) -
        (Polynomial.X : E[X]) • (cyclicShiftMat T).map Polynomial.C).det := by
    rw [← LinearMap.det_toMatrix (bF.baseChange E[X])]
    congr 1
    refine Matrix.ext fun p q => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, ← hmat,
      LinearMap.toMatrix_apply, Module.Basis.baseChange_apply, smul_eq_mul]
    rw [Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; simp [Algebra.smul_def, Polynomial.algebraMap_eq]
    · simp [hpq, Algebra.smul_def, Polynomial.algebraMap_eq]
  have hrhs_det : LinearMap.det (LinearMap.id - (Polynomial.X : E[X]) • τ.baseChange E[X]) =
      ((1 : Matrix ι ι E[X]) - (Polynomial.X : E[X]) • T.map Polynomial.C).det := by
    rw [← LinearMap.det_toMatrix (b.baseChange E[X])]
    congr 1
    refine Matrix.ext fun a c => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, T,
      LinearMap.toMatrix_apply, Module.Basis.baseChange_apply, smul_eq_mul]
    rw [Matrix.one_apply]
    by_cases hac : a = c
    · subst hac; simp [Algebra.smul_def, Polynomial.algebraMap_eq]
    · simp [hac, Algebra.smul_def, Polynomial.algebraMap_eq]
  have hcomp : ((1 : Matrix ι ι E[X]) - (Polynomial.X : E[X]) • T.map Polynomial.C).det.comp
      (Polynomial.X ^ f) =
      ((1 : Matrix ι ι E[X]) - (Polynomial.X : E[X]) ^ f • T.map Polynomial.C).det := by
    let φ : E[X] →+* E[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ f)
    have hφ : ∀ p : E[X], φ p = p.comp (Polynomial.X ^ f) := fun p => by
      rw [Polynomial.comp_eq_aeval]; simp [φ, Polynomial.aeval_def]
    rw [← hφ, RingHom.map_det]
    congr 1
    ext a c
    by_cases hac : a = c <;> simp [φ, hac, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
  rw [hlhs, hrhs_det, hcomp, ← shiftFactor_mul hf T, Matrix.det_mul,
    det_shiftFactorL hf T, one_mul, det_shiftFactorU hf T]

end CyclicShiftDet

section MainProof

private lemma det_one_sub_X_pi {E ι : Type*} [Field E] [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module E (M i)]
    [∀ i, FiniteDimensional E (M i)]
    (f : ∀ i, M i →ₗ[E] M i) :
    LinearMap.det (LinearMap.id - (Polynomial.X : E[X]) •
        (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)).baseChange E[X]) =
      ∏ i : ι, LinearMap.det (LinearMap.id - (Polynomial.X : E[X]) • (f i).baseChange E[X]) := by
  classical
  let b : ∀ i, Module.Basis (Module.Free.ChooseBasisIndex E (M i)) E (M i) :=
    fun i => Module.Free.chooseBasis E (M i)
  let B : Module.Basis (Σ i, Module.Free.ChooseBasisIndex E (M i)) E (∀ i, M i) :=
    Pi.basis b
  let F : (∀ i, M i) →ₗ[E] (∀ i, M i) := LinearMap.pi fun i => (f i).comp (LinearMap.proj i)
  rw [← LinearMap.det_toMatrix (B.baseChange E[X])]
  let eqv := Fintype.equivFin ι
  let Mmat := LinearMap.toMatrix (B.baseChange E[X]) (B.baseChange E[X])
    (LinearMap.id - (Polynomial.X : E[X]) • F.baseChange E[X])
  have htri : Mmat.BlockTriangular (fun p => eqv p.1) := by
    rintro ⟨i, a⟩ ⟨j, c⟩ hlt
    have hij : j ≠ i := fun h => by subst h; exact lt_irrefl _ hlt
    have hne : i ≠ j := hij.symm
    simp only [Mmat, LinearMap.toMatrix_apply, map_sub, map_smul, LinearMap.id_coe, id_eq,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      Module.Basis.baseChange_apply, B, Pi.basis_apply, F]
    have h1 : (⟨j, c⟩ : Σ i, Module.Free.ChooseBasisIndex E (M i)) ≠ ⟨i, a⟩ :=
      fun h => hij (congrArg Sigma.fst h)
    have h2 : (LinearMap.pi fun k => (f k).comp (LinearMap.proj k))
        (Pi.single j (b j c)) i = 0 := by
      simp [Pi.single_eq_of_ne hne]
    simp [h1, h2]
  rw [htri.det]
  have himg_eq : Finset.univ.image (fun p : (i : ι) × Module.Free.ChooseBasisIndex E (M i) =>
      eqv p.1) = Finset.univ.filter (fun k =>
        Nonempty (Module.Free.ChooseBasisIndex E (M (eqv.symm k)))) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, a⟩, rfl⟩
      refine ⟨cast ?_ a⟩
      exact congrArg (fun t => Module.Free.ChooseBasisIndex E (M t)) (eqv.symm_apply_apply i).symm
    · rintro ⟨a⟩; exact ⟨⟨eqv.symm k, a⟩, eqv.apply_symm_apply k⟩
  rw [himg_eq, Finset.prod_subset (Finset.filter_subset _ _)]
  · refine (Equiv.prod_comp eqv (fun k =>
      (Mmat.toSquareBlock (fun p => eqv p.1) k).det)).symm.trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    let blkEqv : {p : (j : ι) × Module.Free.ChooseBasisIndex E (M j) // eqv p.1 = eqv i} ≃
        Module.Free.ChooseBasisIndex E (M i) :=
      { toFun := fun ⟨⟨j, a⟩, hj⟩ =>
          cast (congrArg (fun t =>
            Module.Free.ChooseBasisIndex E (M t)) (eqv.injective hj)) a
        invFun := fun a => ⟨⟨i, a⟩, rfl⟩
        left_inv := fun ⟨⟨j, a⟩, hj⟩ => by
          have : j = i := eqv.injective hj
          subst this; rfl
        right_inv := fun _ => rfl }
    have hdet : (Mmat.toSquareBlock (fun p => eqv p.1) (eqv i)).det =
        ((Mmat.toSquareBlock (fun p => eqv p.1) (eqv i)).submatrix blkEqv.symm blkEqv.symm).det :=
      (Matrix.det_submatrix_equiv_self blkEqv.symm _).symm
    rw [hdet, ← LinearMap.det_toMatrix ((b i).baseChange E[X])]
    congr 1
    refine Matrix.ext fun a c => ?_
    change Mmat ⟨i, a⟩ ⟨i, c⟩ = _
    have hPi_repr : ∀ v : ∀ j, M j, B.repr v ⟨i, a⟩ = (b i).repr (v i) a := fun v => by
      simp [B, Pi.basis_repr]
    simp only [Mmat, LinearMap.toMatrix_apply, map_sub, map_smul, LinearMap.id_coe, id_eq,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      Module.Basis.baseChange_apply, Module.Basis.baseChange_repr_tmul,
      Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
      B, Pi.basis_apply, F, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      hPi_repr, Pi.single_eq_same, Module.Basis.repr_self, smul_eq_mul]
  · intro k _ hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have : IsEmpty {p : (j : ι) × Module.Free.ChooseBasisIndex E (M j) // eqv p.1 = k} :=
      ⟨fun ⟨⟨j, a⟩, hj⟩ => hk ⟨cast (congrArg
        (fun t => Module.Free.ChooseBasisIndex E (M t))
        (eqv.symm_apply_eq.mpr hj.symm).symm) a⟩⟩
    exact Matrix.det_isEmpty

private structure CosetDecomp {L : Type*} [Field L]
    (K : IntermediateField L (AlgebraicClosure L))
    (p : Ideal (𝓞 L)) (Q₀ : Ideal (𝓞 (AlgebraicClosure L)))
    (g : p.primesOver (𝓞 K) → Gal(AlgebraicClosure L / L))
    (σ₀ : Gal(AlgebraicClosure L / L)) (x : Gal(AlgebraicClosure L / L)) where
  P : p.primesOver (𝓞 K)
  r : Fin (P.1.inertiaDeg (𝓞 L))
  h : K.fixingSubgroup
  u : Gal(AlgebraicClosure L / L)
  hu : u ∈ Q₀.inertia Gal(AlgebraicClosure L / L)
  hx : x = h.1 * g P * σ₀ ^ r.1 * u

private lemma σ₀_pow_conj {L : Type*} [Field L]
    (_p : Ideal (𝓞 L)) (Q₀ : Ideal (𝓞 (AlgebraicClosure L))) [Q₀.IsPrime]
    (σ₀ : Gal(AlgebraicClosure L / L)) (hσ₀ : IsGeomFrob (𝓞 L) σ₀ Q₀) :
    (∀ (k : ℕ) (u : Gal(AlgebraicClosure L / L)),
      u ∈ Q₀.inertia Gal(AlgebraicClosure L / L) →
      (σ₀ ^ k)⁻¹ * u * σ₀ ^ k ∈ Q₀.inertia Gal(AlgebraicClosure L / L)) ∧
    (∀ (k : ℕ) (u : Gal(AlgebraicClosure L / L)),
      u ∈ Q₀.inertia Gal(AlgebraicClosure L / L) →
      σ₀ ^ k * u * (σ₀ ^ k)⁻¹ ∈ Q₀.inertia Gal(AlgebraicClosure L / L)) := by
  have h1 := geomFrob_conj_inertia_local hσ₀
  have hstab : σ₀ ∈ MulAction.stabilizer Gal(AlgebraicClosure L / L) Q₀ :=
    (Subgroup.inv_mem_iff _).mp (IsArithFrobAt.mem_stabilizer hσ₀)
  have h1' : ∀ u ∈ Q₀.inertia Gal(AlgebraicClosure L / L),
      σ₀ * u * σ₀⁻¹ ∈ Q₀.inertia Gal(AlgebraicClosure L / L) := fun u hu x => by
    have heq : (σ₀ * u * σ₀⁻¹) • x - x = σ₀ • (u • (σ₀⁻¹ • x) - σ₀⁻¹ • x) := by
      simp [smul_sub, mul_smul]
    rw [heq]
    have hmem : σ₀ • (u • (σ₀⁻¹ • x) - σ₀⁻¹ • x) ∈ σ₀ • Q₀ :=
      Ideal.smul_mem_pointwise_smul _ _ _ (hu (σ₀⁻¹ • x))
    change σ₀ • (u • (σ₀⁻¹ • x) - σ₀⁻¹ • x) ∈ Q₀
    rwa [hstab] at hmem
  constructor
  · intro k
    induction k with
    | zero => intro u hu; simpa using hu
    | succ k ih =>
      intro u hu
      simpa [pow_succ', mul_inv_rev, mul_assoc] using ih _ (h1 u hu)
  · intro k
    induction k with
    | zero => intro u hu; simpa using hu
    | succ k ih =>
      intro u hu
      simpa [pow_succ, mul_assoc] using ih _ (h1' u hu)

private lemma σ₀_pow_frob_mem {L : Type*} [Field L] [NumberField L]
    (p : Ideal (𝓞 L)) [p.IsMaximal] (Q₀ : Ideal (𝓞 (AlgebraicClosure L))) [Q₀.IsPrime]
    [Q₀.LiesOver p] (σ₀ : Gal(AlgebraicClosure L / L)) (hσ₀ : IsGeomFrob (𝓞 L) σ₀ Q₀)
    (r : ℕ) (x : 𝓞 (AlgebraicClosure L)) :
    (σ₀⁻¹) ^ r • x - x ^ (Nat.card (𝓞 L ⧸ p) ^ r) ∈ Q₀ := by
  let qp := Nat.card (𝓞 L ⧸ p)
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : σ₀⁻¹ • ((σ₀⁻¹) ^ r • x) - ((σ₀⁻¹) ^ r • x) ^ qp ∈ Q₀ := by
      have := hσ₀ ((σ₀⁻¹) ^ r • x)
      have hcard : Nat.card (𝓞 L ⧸ Q₀.under (𝓞 L)) = qp :=
        congrArg (fun I : Ideal (𝓞 L) => Nat.card (𝓞 L ⧸ I)) (Q₀.over_def p).symm
      rwa [hcard] at this
    have hpow : ((σ₀⁻¹) ^ r • x) ^ qp - (x ^ (qp ^ r)) ^ qp ∈ Q₀ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_pow]
      have : Ideal.Quotient.mk Q₀ ((σ₀⁻¹) ^ r • x) = Ideal.Quotient.mk Q₀ (x ^ (qp ^ r)) :=
        Ideal.Quotient.eq.mpr ih
      rw [this, sub_self]
    have hsum := Q₀.add_mem hstep hpow
    rw [sub_add_sub_cancel, ← pow_mul, ← pow_succ] at hsum
    simpa [pow_succ', mul_smul] using hsum

private lemma frob_pow_on_K {L : Type*} [Field L] [NumberField L]
    (K : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L K]
    (p : Ideal (𝓞 L)) [p.IsMaximal] (Q₀ : Ideal (𝓞 (AlgebraicClosure L))) [Q₀.IsPrime]
    [Q₀.LiesOver p] (σ₀ : Gal(AlgebraicClosure L / L)) (hσ₀ : IsGeomFrob (𝓞 L) σ₀ Q₀)
    (_P : p.primesOver (𝓞 K)) (gP : Gal(AlgebraicClosure L / L)) (QP : Ideal
      (𝓞 (AlgebraicClosure L)))
    (hgP : QP = gP • Q₀) (r : ℕ) (y : 𝓞 K) :
    (gP * (σ₀⁻¹) ^ r * gP⁻¹) • algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y -
      (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y) ^ (Nat.card (𝓞 L ⧸ p) ^ r) ∈ QP := by
  rw [hgP, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [smul_sub, mul_smul] using σ₀_pow_frob_mem p Q₀ σ₀ hσ₀ r
    (gP⁻¹ • algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y)

private lemma decomp_uniq {L : Type*} [Field L] [NumberField L]
    (K : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L K]
    (p : Ideal (𝓞 L)) [p.IsMaximal] (Q₀ : Ideal (𝓞 (AlgebraicClosure L))) [Q₀.IsPrime]
    [Q₀.LiesOver p] (σ₀ : Gal(AlgebraicClosure L / L)) (hσ₀ : IsGeomFrob (𝓞 L) σ₀ Q₀)
    (Q' : p.primesOver (𝓞 K) → Ideal (𝓞 (AlgebraicClosure L)))
    (hQ'p : ∀ P, (Q' P).IsPrime) (hQ'o : ∀ P, (Q' P).LiesOver P.1)
    (g : p.primesOver (𝓞 K) → Gal(AlgebraicClosure L / L))
    (hg : ∀ P, Q' P = g P • Q₀)
    {P₁ P₂ : p.primesOver (𝓞 K)} {r₁ : Fin (P₁.1.inertiaDeg (𝓞 L))}
    {r₂ : Fin (P₂.1.inertiaDeg (𝓞 L))} {h₁ h₂ : K.fixingSubgroup}
    {u₁ u₂ : Gal(AlgebraicClosure L / L)}
    (hu₁ : u₁ ∈ Q₀.inertia Gal(AlgebraicClosure L / L))
    (hu₂ : u₂ ∈ Q₀.inertia Gal(AlgebraicClosure L / L))
    (heq : h₁.1 * g P₁ * σ₀ ^ r₁.1 * u₁ = h₂.1 * g P₂ * σ₀ ^ r₂.1 * u₂) :
    P₁ = P₂ ∧ r₁.1 = r₂.1 := by
  let G := Gal(AlgebraicClosure L / L)
  let I₀ := Q₀.inertia G
  have hstabσ : σ₀ ∈ MulAction.stabilizer G Q₀ :=
    (Subgroup.inv_mem_iff _).mp (IsArithFrobAt.mem_stabilizer hσ₀)
  have hsmul_eq : h₁.1 • Q' P₁ = h₂.1 • Q' P₂ := by
    have hact := congrArg (· • Q₀) heq
    have hu1s : u₁ • Q₀ = Q₀ := Ideal.inertia_le_stabilizer Q₀ hu₁
    have hu2s : u₂ • Q₀ = Q₀ := Ideal.inertia_le_stabilizer Q₀ hu₂
    have hr1s : σ₀ ^ r₁.1 • Q₀ = Q₀ := Subgroup.pow_mem _ hstabσ r₁.1
    have hr2s : σ₀ ^ r₂.1 • Q₀ = Q₀ := Subgroup.pow_mem _ hstabσ r₂.1
    simp only [mul_smul, hu1s, hu2s, hr1s, hr2s, ← hg] at hact
    exact hact
  have hPeq : P₁ = P₂ := by
    apply Subtype.ext
    have := hQ'o P₁
    have := hQ'o P₂
    have hfix : ∀ (h : K.fixingSubgroup) (Q : Ideal (𝓞 (AlgebraicClosure L))),
        (h.1 • Q).under (𝓞 K) = Q.under (𝓞 K) := fun h Q => by
      ext y
      change algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y ∈ h.1 • Q ↔
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y ∈ Q
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        show h.1⁻¹ • algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y =
          algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y from smul_algebraMap h⁻¹ y]
    have hu := congrArg (Ideal.under (𝓞 K)) hsmul_eq
    rw [hfix h₁ (Q' P₁), hfix h₂ (Q' P₂), ← (Q' P₁).over_def P₁.1, ← (Q' P₂).over_def P₂.1] at hu
    exact hu
  subst hPeq
  refine ⟨rfl, ?_⟩
  have := hQ'p P₁
  have := hQ'o P₁
  have : P₁.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P₁.1 p
  let : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  let : Field (𝓞 K ⧸ P₁.1) := Ideal.Quotient.field P₁.1
  have hp_ne : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (NumberField.RingOfIntegers.not_isField L)
  have : Finite (𝓞 L ⧸ p) := finite_quot_of_ne_bot hp_ne
  let : Fintype (𝓞 L ⧸ p) := Fintype.ofFinite _
  have : Module.Finite (𝓞 L) (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 K)
  have : Module.Finite (𝓞 L) (𝓞 K ⧸ P₁.1) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (𝓞 L) P₁.1).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Module.Finite (𝓞 L ⧸ p) (𝓞 K ⧸ P₁.1) :=
    Module.Finite.of_restrictScalars_finite (𝓞 L) (𝓞 L ⧸ p) (𝓞 K ⧸ P₁.1)
  have : Finite (𝓞 K ⧸ P₁.1) := Module.finite_of_finite (𝓞 L ⧸ p)
  let : Fintype (𝓞 K ⧸ P₁.1) := Fintype.ofFinite _
  have hmul_eq : h₂.1⁻¹ * h₁.1 =
      g P₁ * (σ₀ ^ r₂.1 * u₂ * u₁⁻¹ * (σ₀ ^ r₁.1)⁻¹) * (g P₁)⁻¹ := by
    calc h₂.1⁻¹ * h₁.1
        = h₂.1⁻¹ * (h₁.1 * g P₁ * σ₀ ^ r₁.1 * u₁) * u₁⁻¹ * (σ₀ ^ r₁.1)⁻¹ * (g P₁)⁻¹ := by group
      _ = h₂.1⁻¹ * (h₂.1 * g P₁ * σ₀ ^ r₂.1 * u₂) * u₁⁻¹ * (σ₀ ^ r₁.1)⁻¹ * (g P₁)⁻¹ := by rw [heq]
      _ = g P₁ * (σ₀ ^ r₂.1 * u₂ * u₁⁻¹ * (σ₀ ^ r₁.1)⁻¹) * (g P₁)⁻¹ := by group
  have hconj_pair := σ₀_pow_conj p Q₀ σ₀ hσ₀
  have hact_id : ∀ y : 𝓞 K,
      (g P₁ * (σ₀ ^ r₁.1 * (σ₀ ^ r₂.1)⁻¹) * (g P₁)⁻¹) •
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y -
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y ∈ Q' P₁ := by
    intro y
    have hfix : (h₂.1⁻¹ * h₁.1) • algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y =
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y := smul_algebraMap (h₂⁻¹ * h₁) y
    have hv_in : g P₁ * (σ₀ ^ r₂.1 * (u₂ * u₁⁻¹) * (σ₀ ^ r₂.1)⁻¹) * (g P₁)⁻¹ ∈
        (Q' P₁).inertia G := by
      rw [hg P₁, mem_inertia_smul_iff]
      simpa [mul_assoc] using hconj_pair.2 r₂.1 (u₂ * u₁⁻¹) (I₀.mul_mem hu₂ (I₀.inv_mem hu₁))
    have hstep : (g P₁ * (σ₀ ^ r₂.1 * (σ₀ ^ r₁.1)⁻¹) * (g P₁)⁻¹) •
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y -
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y ∈ Q' P₁ := by
      let w := g P₁ * (σ₀ ^ r₂.1 * (u₂ * u₁⁻¹) * (σ₀ ^ r₂.1)⁻¹) * (g P₁)⁻¹
      let z := g P₁ * (σ₀ ^ r₂.1 * (σ₀ ^ r₁.1)⁻¹) * (g P₁)⁻¹
      have hprod : w * z = h₂.1⁻¹ * h₁.1 := by rw [hmul_eq]; simp [w, z, mul_assoc]
      have hz_mem := hv_in (z • algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y)
      have h1 : w • (z • algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y) =
          algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y := by
        rw [← mul_smul, hprod, hfix]
      rw [h1] at hz_mem
      simpa [neg_sub] using (Q' P₁).neg_mem hz_mem
    let t := g P₁ * (σ₀ ^ r₁.1 * (σ₀ ^ r₂.1)⁻¹) * (g P₁)⁻¹
    have ht_stab : t ∈ MulAction.stabilizer G (Q' P₁) := by
      rw [hg P₁, MulAction.mem_stabilizer_iff]
      have h1 : σ₀ ^ r₁.1 • Q₀ = Q₀ := Subgroup.pow_mem _ hstabσ r₁.1
      have h2 : (σ₀ ^ r₂.1)⁻¹ • Q₀ = Q₀ := Subgroup.inv_mem _ (Subgroup.pow_mem _ hstabσ r₂.1)
      simp only [t, mul_smul, inv_smul_smul, h2, h1]
    have hsm : t • ((g P₁ * (σ₀ ^ r₂.1 * (σ₀ ^ r₁.1)⁻¹) * (g P₁)⁻¹) •
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y -
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y) ∈ Q' P₁ := by
      have hm := Ideal.smul_mem_pointwise_smul t _ _ hstep
      rwa [ht_stab] at hm
    have hinv_t : t * (g P₁ * (σ₀ ^ r₂.1 * (σ₀ ^ r₁.1)⁻¹) * (g P₁)⁻¹) = 1 := by
      dsimp only [t]; group
    rw [smul_sub, ← mul_smul, hinv_t, one_smul] at hsm
    simpa [t, neg_sub] using (Q' P₁).neg_mem hsm
  let qp := Nat.card (𝓞 L ⧸ p)
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 L ⧸ p) (𝓞 K ⧸ P₁.1)
  have hmod : ∀ (a b : ℕ), a ≤ b →
      (∀ y : 𝓞 K, (g P₁ * (σ₀ ^ a * (σ₀ ^ b)⁻¹) * (g P₁)⁻¹) •
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y -
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y ∈ Q' P₁) →
      P₁.1.inertiaDeg (𝓞 L) ∣ (b - a) := by
    intro a b hab hfix
    have hpow_eq : frob ^ (b - a) = 1 := by
      apply AlgEquiv.ext
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      have h1 : σ₀ ^ a * (σ₀ ^ b)⁻¹ = (σ₀⁻¹) ^ (b - a) := by
        rw [inv_pow, ← zpow_natCast σ₀ a, ← zpow_natCast σ₀ b, ← zpow_neg, ← zpow_add,
          ← zpow_natCast σ₀ (b - a), ← zpow_neg]
        congr 1; omega
      have h2 := hfix x
      rw [h1] at h2
      have h3 := frob_pow_on_K K p Q₀ σ₀ hσ₀ P₁ (g P₁) (Q' P₁) (hg P₁) (b - a) x
      have h4 := (Q' P₁).sub_mem h3 h2
      rw [sub_sub_sub_cancel_left] at h4
      have h5 : algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) (x - x ^ (qp ^ (b - a))) ∈ Q' P₁ := by
        rw [map_sub, map_pow]
        simpa [qp, Nat.card_eq_fintype_card] using h4
      have h6 : x - x ^ (qp ^ (b - a)) ∈ P₁.1 := by
        have hover := (Q' P₁).over_def P₁.1
        rw [hover]
        exact h5
      have h7 : (Ideal.Quotient.mk P₁.1 x) ^ (qp ^ (b - a)) = Ideal.Quotient.mk P₁.1 x := by
        refine (sub_eq_zero.mp ?_).symm
        rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact h6
      have hiter : (frob ^ (b - a)) (Ideal.Quotient.mk P₁.1 x) =
          (Ideal.Quotient.mk P₁.1 x) ^ (Fintype.card (𝓞 L ⧸ p) ^ (b - a)) := by
        rw [AlgEquiv.coe_pow]
        exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate
          (𝓞 L ⧸ p) (𝓞 K ⧸ P₁.1) (b - a)) _
      rw [hiter]
      simpa [qp, Nat.card_eq_fintype_card] using h7
    have hord : orderOf frob = P₁.1.inertiaDeg (𝓞 L) := by
      rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
      rw [← Ideal.inertiaDeg'_eq_inertiaDeg p P₁.1, Ideal.inertiaDeg'_algebraMap]
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hpow_eq
  rcases le_total r₁.1 r₂.1 with hle | hle
  · have hdvd := hmod r₁.1 r₂.1 hle hact_id
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  · have hact_id' : ∀ y : 𝓞 K,
        (g P₁ * (σ₀ ^ r₂.1 * (σ₀ ^ r₁.1)⁻¹) * (g P₁)⁻¹) •
          algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y -
          algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y ∈ Q' P₁ := fun y => by
      let t := g P₁ * (σ₀ ^ r₂.1 * (σ₀ ^ r₁.1)⁻¹) * (g P₁)⁻¹
      have ht_stab : t ∈ MulAction.stabilizer G (Q' P₁) := by
        rw [hg P₁, MulAction.mem_stabilizer_iff]
        have h1 : σ₀ ^ r₂.1 • Q₀ = Q₀ := Subgroup.pow_mem _ hstabσ r₂.1
        have h2 : (σ₀ ^ r₁.1)⁻¹ • Q₀ = Q₀ := Subgroup.inv_mem _ (Subgroup.pow_mem _ hstabσ r₁.1)
        simp only [t, mul_smul, inv_smul_smul, h2, h1]
      have hy' := Ideal.smul_mem_pointwise_smul t _ _ (hact_id y)
      rw [ht_stab] at hy'
      have hinv_t : t * (g P₁ * (σ₀ ^ r₁.1 * (σ₀ ^ r₂.1)⁻¹) * (g P₁)⁻¹) = 1 := by
        dsimp only [t]; group
      rw [smul_sub, ← mul_smul, hinv_t, one_smul] at hy'
      simpa [t, neg_sub] using (Q' P₁).neg_mem hy'
    have hdvd := hmod r₂.1 r₁.1 hle hact_id'
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

private lemma decomp_nonempty {L : Type*} [Field L] [NumberField L]
    (K : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L K]
    (p : Ideal (𝓞 L)) [p.IsMaximal] (Q₀ : Ideal (𝓞 (AlgebraicClosure L))) [Q₀.IsPrime]
    [Q₀.LiesOver p] (σ₀ : Gal(AlgebraicClosure L / L)) (hσ₀ : IsGeomFrob (𝓞 L) σ₀ Q₀)
    (Q' : p.primesOver (𝓞 K) → Ideal (𝓞 (AlgebraicClosure L)))
    (hQ'p : ∀ P, (Q' P).IsPrime) (hQ'o : ∀ P, (Q' P).LiesOver P.1)
    (g : p.primesOver (𝓞 K) → Gal(AlgebraicClosure L / L))
    (hg : ∀ P, Q' P = g P • Q₀) (x : Gal(AlgebraicClosure L / L)) :
    Nonempty (CosetDecomp K p Q₀ g σ₀ x) := by
  let G := Gal(AlgebraicClosure L / L)
  let H := K.fixingSubgroup
  let I₀ := Q₀.inertia G
  have := isInvariant_gal L
  have := isInvariant_fixing L K
  have := compactSpace_fixing L K
  let Pideal : Ideal (𝓞 K) := (x • Q₀).under (𝓞 K)
  have hPprime : Pideal.IsPrime := Ideal.IsPrime.under (𝓞 K) (x • Q₀)
  have hPover : Pideal.LiesOver p := ⟨by
    change p = ((x • Q₀).under (𝓞 K)).under (𝓞 L)
    rw [Ideal.under_under]
    exact (x • Q₀).over_def p⟩
  let P : p.primesOver (𝓞 K) := ⟨Pideal, hPprime, hPover⟩
  have := hQ'p P
  have := hQ'o P
  have : (x • Q₀).LiesOver P.1 := ⟨rfl⟩
  obtain ⟨h₁, hh₁⟩ := exists_smul_primes_over (continuousSMul_fixing_discrete L K)
    (p := P.1) (Q₁ := Q' P) (Q₂ := x • Q₀)
  have : P.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P.1 p
  have : Algebra.IsIntegral (𝓞 L) (𝓞 (AlgebraicClosure L)) := by
    let : TopologicalSpace (𝓞 (AlgebraicClosure L)) := ⊥
    have : DiscreteTopology (𝓞 (AlgebraicClosure L)) := ⟨rfl⟩
    have := continuousSMul_gal_discrete L
    exact Algebra.IsInvariant.isIntegral_of_profinite (A := 𝓞 L)
      (B := 𝓞 (AlgebraicClosure L)) (G := G)
  have : (Q' P).LiesOver p := Ideal.LiesOver.trans (Q' P) P.1 p
  have : (Q' P).IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal (Q' P) p
  let : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  let : Field (𝓞 K ⧸ P.1) := Ideal.Quotient.field P.1
  let : Field (𝓞 (AlgebraicClosure L) ⧸ Q' P) := Ideal.Quotient.field (Q' P)
  have hp_ne : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (NumberField.RingOfIntegers.not_isField L)
  have : Finite (𝓞 L ⧸ p) := finite_quot_of_ne_bot hp_ne
  let : Fintype (𝓞 L ⧸ p) := Fintype.ofFinite _
  have : Module.Finite (𝓞 L) (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 K)
  have : Module.Finite (𝓞 L) (𝓞 K ⧸ P.1) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (𝓞 L) P.1).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Module.Finite (𝓞 L ⧸ p) (𝓞 K ⧸ P.1) :=
    Module.Finite.of_restrictScalars_finite (𝓞 L) (𝓞 L ⧸ p) (𝓞 K ⧸ P.1)
  have : Finite (𝓞 K ⧸ P.1) := Module.finite_of_finite (𝓞 L ⧸ p)
  let : Fintype (𝓞 K ⧸ P.1) := Fintype.ofFinite _
  let dP : MulAction.stabilizer G (Q' P) := ⟨h₁.1⁻¹ * x * (g P)⁻¹, by
    rw [MulAction.mem_stabilizer_iff]
    calc (h₁.1⁻¹ * x * (g P)⁻¹) • Q' P
        = h₁.1⁻¹ • (x • ((g P)⁻¹ • Q' P)) := by simp [mul_smul]
      _ = h₁.1⁻¹ • (x • Q₀) := by rw [hg P, inv_smul_smul]
      _ = h₁.1⁻¹ • (h₁.1 • Q' P) := by rw [show x • Q₀ = h₁.1 • Q' P from hh₁]
      _ = Q' P := inv_smul_smul _ _⟩
  have : IsScalarTower (𝓞 L ⧸ p) (𝓞 K ⧸ P.1) (𝓞 (AlgebraicClosure L) ⧸ Q' P) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
  let α : (𝓞 (AlgebraicClosure L) ⧸ Q' P) ≃ₐ[𝓞 L ⧸ p] (𝓞 (AlgebraicClosure L) ⧸ Q' P) :=
    Ideal.Quotient.stabilizerHom (Q' P) p G dP
  have : Algebra.IsAlgebraic (𝓞 L ⧸ p) (𝓞 (AlgebraicClosure L) ⧸ Q' P) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hi : IsIntegral (𝓞 L) (Ideal.Quotient.mk (Q' P) b) :=
      (Algebra.IsIntegral.isIntegral (R := 𝓞 L) b).map (Ideal.Quotient.mkₐ (𝓞 L) (Q' P))
    have hi' : IsIntegral (𝓞 L ⧸ p) (Ideal.Quotient.mk (Q' P) b) := IsIntegral.tower_top hi
    exact hi'.isAlgebraic
  have : Normal (𝓞 L ⧸ p) (𝓞 K ⧸ P.1) := by
    have : Polynomial.IsSplittingField (𝓞 L ⧸ p) (𝓞 K ⧸ P.1)
        (Polynomial.X ^ Fintype.card (𝓞 K ⧸ P.1) - Polynomial.X) := by
      refine ⟨?_, ?_⟩
      · rw [show Polynomial.map (algebraMap (𝓞 L ⧸ p) (𝓞 K ⧸ P.1))
            (Polynomial.X ^ Fintype.card (𝓞 K ⧸ P.1) - Polynomial.X) =
            Polynomial.X ^ Fintype.card (𝓞 K ⧸ P.1) - Polynomial.X by simp]
        rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X]
        simp [FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]
      · rw [eq_top_iff]
        intro z _
        exact Algebra.subset_adjoin (by
          rw [Polynomial.mem_rootSet_of_ne (FiniteField.X_pow_card_sub_X_ne_zero _
            Fintype.one_lt_card)]
          simp [FiniteField.pow_card])
    exact Normal.of_isSplittingField (Polynomial.X ^ Fintype.card (𝓞 K ⧸ P.1) - Polynomial.X)
  let αres : (𝓞 K ⧸ P.1) ≃ₐ[𝓞 L ⧸ p] (𝓞 K ⧸ P.1) := α.restrictNormal (𝓞 K ⧸ P.1)
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 L ⧸ p) (𝓞 K ⧸ P.1)
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (𝓞 L ⧸ p) (𝓞 K ⧸ P.1)).2 αres⁻¹
  let r : Fin (P.1.inertiaDeg (𝓞 L)) := ⟨n.1, by
    have hdeg : Module.finrank (𝓞 L ⧸ p) (𝓞 K ⧸ P.1) = P.1.inertiaDeg (𝓞 L) := by
      rw [← Ideal.inertiaDeg'_algebraMap, Ideal.inertiaDeg'_eq_inertiaDeg]
    rw [← hdeg]
    exact n.2⟩
  have hstabσ : σ₀ ∈ MulAction.stabilizer G Q₀ :=
    (Subgroup.inv_mem_iff _).mp (IsArithFrobAt.mem_stabilizer hσ₀)
  have hσP_stab : g P * σ₀ ^ r.1 * (g P)⁻¹ ∈ MulAction.stabilizer G (Q' P) := by
    rw [hg P, MulAction.mem_stabilizer_iff]
    have hr_stab : σ₀ ^ r.1 • Q₀ = Q₀ := Subgroup.pow_mem _ hstabσ r.1
    simp only [mul_smul, inv_smul_smul, hr_stab]
  let β := Ideal.Quotient.stabilizerHom (Q' P) p G
    ⟨dP.1 * (g P * σ₀ ^ r.1 * (g P)⁻¹)⁻¹,
      (MulAction.stabilizer G (Q' P)).mul_mem dP.2
        ((MulAction.stabilizer G (Q' P)).inv_mem hσP_stab)⟩
  let qp := Nat.card (𝓞 L ⧸ p)
  have hβ_fixes : ∀ z : 𝓞 K ⧸ P.1,
      β (algebraMap (𝓞 K ⧸ P.1) _ z) = algebraMap (𝓞 K ⧸ P.1) _ z := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hσr : (Ideal.Quotient.stabilizerHom (Q' P) p G
        ⟨g P * σ₀ ^ r.1 * (g P)⁻¹, hσP_stab⟩)⁻¹ (algebraMap _ _ (Ideal.Quotient.mk P.1 y)) =
        algebraMap _ _ (αres⁻¹ (Ideal.Quotient.mk P.1 y)) := by
      rw [← map_inv, ← hn]
      have hinv_eq : (⟨g P * σ₀ ^ r.1 * (g P)⁻¹, hσP_stab⟩ : MulAction.stabilizer G (Q' P))⁻¹.1 =
          g P * (σ₀⁻¹) ^ r.1 * (g P)⁻¹ := by
        change (g P * σ₀ ^ r.1 * (g P)⁻¹)⁻¹ = _
        rw [inv_pow]; group
      have hlhs_eq : Ideal.Quotient.stabilizerHom (Q' P) p G
          (⟨g P * σ₀ ^ r.1 * (g P)⁻¹, hσP_stab⟩)⁻¹
          (algebraMap (𝓞 K ⧸ P.1) _ (Ideal.Quotient.mk P.1 y)) =
          Ideal.Quotient.mk (Q' P) ((g P * (σ₀⁻¹) ^ r.1 * (g P)⁻¹) •
            algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y) := by
        rw [show algebraMap (𝓞 K ⧸ P.1) (𝓞 (AlgebraicClosure L) ⧸ Q' P)
          (Ideal.Quotient.mk P.1 y) =
          Ideal.Quotient.mk (Q' P) (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure L)) y) from rfl,
          Ideal.Quotient.stabilizerHom_apply]
        exact congrArg (fun γ : G =>
          Ideal.Quotient.mk (Q' P) (γ • algebraMap (𝓞 K) _ y)) hinv_eq
      rw [hlhs_eq]
      have hiter : (frob ^ n.1) (Ideal.Quotient.mk P.1 y) =
          (Ideal.Quotient.mk P.1 y) ^ (Fintype.card (𝓞 L ⧸ p) ^ n.1) := by
        rw [AlgEquiv.coe_pow]
        exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate
          (𝓞 L ⧸ p) (𝓞 K ⧸ P.1) n.1) _
      rw [show (fun k : Fin _ => frob ^ k.1) n = frob ^ n.1 from rfl, hiter]
      have hf := frob_pow_on_K K p Q₀ σ₀ hσ₀ P (g P) (Q' P) (hg P) r.1 y
      have heq := Ideal.Quotient.eq.mpr hf
      rw [map_pow] at heq
      exact heq.trans (by simp [r, Nat.card_eq_fintype_card, map_pow])
    have hα_val : α (algebraMap _ _ (αres⁻¹ (Ideal.Quotient.mk P.1 y))) =
        algebraMap _ _ (Ideal.Quotient.mk P.1 y) := by
      have := AlgEquiv.restrictNormal_commutes α (𝓞 K ⧸ P.1) (αres⁻¹ (Ideal.Quotient.mk P.1 y))
      simpa [αres] using this.symm
    change (α * (Ideal.Quotient.stabilizerHom (Q' P) p G
      ⟨g P * σ₀ ^ r.1 * (g P)⁻¹, hσP_stab⟩)⁻¹)
      (algebraMap _ _ (Ideal.Quotient.mk P.1 y)) = _
    rw [AlgEquiv.mul_apply, hσr, hα_val]
  let βK : (𝓞 (AlgebraicClosure L) ⧸ Q' P) ≃ₐ[𝓞 K ⧸ P.1] (𝓞 (AlgebraicClosure L) ⧸ Q' P) :=
    { toRingEquiv := β.toRingEquiv, commutes' := hβ_fixes }
  have hex₂ : ∃ a : MulAction.stabilizer H (Q' P),
      Ideal.Quotient.stabilizerHom (Q' P) P.1 H a = βK := by
    let : TopologicalSpace (𝓞 (AlgebraicClosure L)) := ⊥
    have : DiscreteTopology (𝓞 (AlgebraicClosure L)) := ⟨rfl⟩
    have := continuousSMul_fixing_discrete L K
    exact Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) P.1 (Q' P) βK
  obtain ⟨⟨h₂, h₂stab⟩, hh₂⟩ := hex₂
  have hu_P : h₂.1⁻¹ * (dP.1 * (g P * σ₀ ^ r.1 * (g P)⁻¹)⁻¹) ∈ (Q' P).inertia G := by
    intro y
    have hev1 := DFunLike.congr_fun hh₂ (Ideal.Quotient.mk (Q' P) y)
    change Ideal.Quotient.mk (Q' P) (h₂.1 • y) =
      Ideal.Quotient.mk (Q' P) ((dP.1 * (g P * σ₀ ^ r.1 * (g P)⁻¹)⁻¹) • y) at hev1
    have hmem := Ideal.Quotient.eq.mp hev1.symm
    have hstab2 : h₂.1 • Q' P = Q' P := h₂stab
    have hmem' := (Ideal.mem_pointwise_smul_iff_inv_smul_mem (a := h₂.1) (S := Q' P)).mp
      (by rwa [hstab2])
    simpa [smul_sub, mul_smul] using hmem'
  let u := (σ₀ ^ r.1)⁻¹ * (g P)⁻¹ * (h₂.1⁻¹ * dP.1 * (g P * σ₀ ^ r.1 * (g P)⁻¹)⁻¹) *
    (g P * σ₀ ^ r.1)
  have hu_mem : u ∈ I₀ := by
    have h1 : (g P)⁻¹ * (h₂.1⁻¹ * (dP.1 * (g P * σ₀ ^ r.1 * (g P)⁻¹)⁻¹)) * g P ∈ I₀ := by
      rw [← mem_inertia_smul_iff (g := g P), ← hg P]
      exact hu_P
    have h2 := (σ₀_pow_conj p Q₀ σ₀ hσ₀).1 r.1 _ h1
    change u ∈ I₀
    have hu_eq : u = (σ₀ ^ r.1)⁻¹ *
        ((g P)⁻¹ * (h₂.1⁻¹ * (dP.1 * (g P * σ₀ ^ r.1 * (g P)⁻¹)⁻¹)) * g P)
          * σ₀ ^ r.1 := by
      dsimp only [u]; group
    rw [hu_eq]
    exact h2
  exact ⟨⟨P, r, h₁ * h₂, u, hu_mem, by simp only [u, dP, Subgroup.coe_mul]; group⟩⟩

private lemma localLFactorPoly_ind_eq {L : Type*} [Field L] [NumberField L]
    (K : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L K]
    {E V : Type*} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : K.fixingSubgroup →* (V ≃ₗ[E] V))
    (p : Ideal (𝓞 L)) [p.IsMaximal]
    (Q₀ : Ideal (𝓞 (AlgebraicClosure L))) [Q₀.IsPrime] [Q₀.LiesOver p]
    (σ₀ : Gal(AlgebraicClosure L / L)) (hσ₀ : IsGeomFrob (𝓞 L) σ₀ Q₀)
    (Q' : p.primesOver (𝓞 K) → Ideal (𝓞 (AlgebraicClosure L)))
    (hQ'p : ∀ P, (Q' P).IsPrime) (hQ'o : ∀ P, (Q' P).LiesOver P.1)
    (σ' : p.primesOver (𝓞 K) → K.fixingSubgroup)
    (hσ' : ∀ P, IsGeomFrob (𝓞 K) (σ' P) (Q' P)) :
    letI := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 K)
    letI := (Algebra.QuasiFinite.finite_primesOver (R := 𝓞 L) (S := 𝓞 K) p).fintype
    localLFactorPoly (indAction K ρ) Q₀ σ₀ hσ₀ =
      ∏ P : p.primesOver (𝓞 K),
        (letI := hQ'p P
         localLFactorPoly ρ (Q' P) (σ' P) (hσ' P)).comp
          (Polynomial.X ^ P.1.inertiaDeg (𝓞 L)) := by
  classical
  let := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 K)
  let := (Algebra.QuasiFinite.finite_primesOver (R := 𝓞 L) (S := 𝓞 K) p).fintype
  have := isInvariant_gal L
  let G := Gal(AlgebraicClosure L / L)
  let H := K.fixingSubgroup
  let I₀ := Q₀.inertia G
  let f : p.primesOver (𝓞 K) → ℕ := fun P => P.1.inertiaDeg (𝓞 L)
  have hf_pos : ∀ P, 0 < f P := fun P => Ideal.inertiaDeg_pos P.1 (𝓞 L)
  have hg_exists : ∀ P : p.primesOver (𝓞 K), ∃ g : G, Q' P = g • Q₀ := fun P => by
    have := hQ'p P
    have := hQ'o P
    have : (Q' P).LiesOver p := Ideal.LiesOver.trans (Q' P) P.1 p
    exact exists_smul_primes_over (continuousSMul_gal_discrete L) (p := p)
      (Q₁ := Q₀) (Q₂ := Q' P)
  let g : p.primesOver (𝓞 K) → G := fun P => (hg_exists P).choose
  have hg_eq : ∀ P, Q' P = g P • Q₀ := fun P => (hg_exists P).choose_spec
  have hconj_pair := σ₀_pow_conj p Q₀ σ₀ hσ₀
  have hσ₀_conj : ∀ u ∈ I₀, σ₀⁻¹ * u * σ₀ ∈ I₀ := geomFrob_conj_inertia_local hσ₀
  -- Compare (σ' P).1 with g P * σ₀^(f P) * (g P)⁻¹ modulo inertia.
  have hp_ne : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (NumberField.RingOfIntegers.not_isField L)
  have : Finite (𝓞 L ⧸ p) := finite_quot_of_ne_bot hp_ne
  let qp := Nat.card (𝓞 L ⧸ p)
  have hu_P_mem : ∀ P : p.primesOver (𝓞 K),
      (σ₀ ^ f P)⁻¹ * ((g P)⁻¹ * (σ' P).1 * g P) ∈ I₀ := fun P => by
    have := hQ'p P
    have := hQ'o P
    have : P.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P.1 p
    have hcard : Nat.card (𝓞 K ⧸ P.1) = qp ^ f P := by
      simpa [qp, f, Ideal.absNorm_apply, Submodule.cardQuot_apply] using
        (Ideal.absNorm_pow_inertiaDeg (R := 𝓞 L) (S := 𝓞 K) p P.1).symm
    have hrel : (g P * σ₀ ^ f P * (g P)⁻¹)⁻¹ * (σ' P).1 ∈ (Q' P).inertia G := by
      intro x
      have h1 : (g P * (σ₀⁻¹) ^ f P * (g P)⁻¹) • ((σ' P).1 • x) -
          ((σ' P).1 • x) ^ (qp ^ f P) ∈ Q' P := by
        rw [hg_eq P, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
        simpa [smul_sub, mul_smul] using σ₀_pow_frob_mem p Q₀ σ₀ hσ₀ (f P)
          ((g P)⁻¹ • ((σ' P).1 • x))
      have h2 : (σ' P).1⁻¹ • ((σ' P).1 • x) - ((σ' P).1 • x) ^ (qp ^ f P) ∈ Q' P := by
        have hx := hσ' P ((σ' P).1 • x)
        have hcp : Nat.card (𝓞 K ⧸ (Q' P).under (𝓞 K)) = qp ^ f P :=
          (congrArg (fun I : Ideal (𝓞 K) => Nat.card (𝓞 K ⧸ I))
            ((Q' P).over_def P.1).symm).trans hcard
        rwa [hcp] at hx
      have hdiff := (Q' P).sub_mem h1 h2
      rw [sub_sub_sub_cancel_right, inv_smul_smul] at hdiff
      have hmul : (g P * σ₀ ^ f P * (g P)⁻¹)⁻¹ * (σ' P).1 =
          g P * (σ₀⁻¹) ^ f P * (g P)⁻¹ * (σ' P).1 := by
        rw [inv_pow]; group
      rw [hmul]
      simpa [mul_smul] using hdiff
    rw [hg_eq P, mem_inertia_smul_iff] at hrel
    have hmul : (g P)⁻¹ * ((g P * σ₀ ^ f P * (g P)⁻¹)⁻¹ * (σ' P).1) * g P =
        (σ₀ ^ f P)⁻¹ * ((g P)⁻¹ * (σ' P).1 * g P) := by
      calc (g P)⁻¹ * ((g P * σ₀ ^ f P * (g P)⁻¹)⁻¹ * (σ' P).1) * g P
          = (g P)⁻¹ * (g P * (σ₀ ^ f P)⁻¹ * (g P)⁻¹ * (σ' P).1) * g P := by
              rw [show (g P * σ₀ ^ f P * (g P)⁻¹)⁻¹ =
                  g P * (σ₀ ^ f P)⁻¹ * (g P)⁻¹ from
                (eq_inv_of_mul_eq_one_left (by
                  simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel])).symm]
        _ = (σ₀ ^ f P)⁻¹ * ((g P)⁻¹ * (σ' P).1 * g P) := by group
    rwa [hmul] at hrel
  -- Build decomposition choice function.
  let chooseD : ∀ x : G, CosetDecomp K p Q₀ g σ₀ x := fun x =>
    Classical.choice (decomp_nonempty K p Q₀ σ₀ hσ₀ Q' hQ'p hQ'o g hg_eq x)
  have hwd : ∀ {P₁ P₂ : p.primesOver (𝓞 K)} {r₁ : Fin (f P₁)} {r₂ : Fin (f P₂)}
      {h₁ h₂ : H} {u₁ u₂ : G} {w : ∀ P : p.primesOver (𝓞 K),
        Fin (f P) → invariantSubmodule ρ ((Q' P).inertia H)},
      u₁ ∈ I₀ → u₂ ∈ I₀ →
      h₁.1 * g P₁ * σ₀ ^ r₁.1 * u₁ = h₂.1 * g P₂ * σ₀ ^ r₂.1 * u₂ →
      ρ h₁ (w P₁ r₁).1 = ρ h₂ (w P₂ r₂).1 := by
    intro P₁ P₂ r₁ r₂ h₁ h₂ u₁ u₂ w hu₁ hu₂ heq
    have ⟨hP, hr⟩ := decomp_uniq K p Q₀ σ₀ hσ₀ Q' hQ'p hQ'o g hg_eq hu₁ hu₂ heq
    subst hP
    have hreq : r₁ = r₂ := Fin.ext hr
    subst hreq
    have hmem : h₂⁻¹ * h₁ ∈ (Q' P₁).inertia H := fun z => by
      have hmul : (h₂⁻¹ * h₁).1 =
          g P₁ * (σ₀ ^ r₁.1 * (u₂ * u₁⁻¹) * (σ₀ ^ r₁.1)⁻¹) * (g P₁)⁻¹ := by
        calc h₂.1⁻¹ * h₁.1
            = h₂.1⁻¹ * (h₁.1 * g P₁ * σ₀ ^ r₁.1 * u₁) * u₁⁻¹ * (σ₀ ^ r₁.1)⁻¹ * (g P₁)⁻¹ := by
                group
          _ = h₂.1⁻¹ * (h₂.1 * g P₁ * σ₀ ^ r₁.1 * u₂) * u₁⁻¹ * (σ₀ ^ r₁.1)⁻¹ * (g P₁)⁻¹ := by
                rw [heq]
          _ = g P₁ * (σ₀ ^ r₁.1 * (u₂ * u₁⁻¹) * (σ₀ ^ r₁.1)⁻¹) * (g P₁)⁻¹ := by group
      have hin : (h₂⁻¹ * h₁).1 ∈ (Q' P₁).inertia G := by
        rw [hmul, hg_eq P₁, mem_inertia_smul_iff]
        simpa [mul_assoc] using hconj_pair.2 r₁.1 (u₂ * u₁⁻¹) (I₀.mul_mem hu₂ (I₀.inv_mem hu₁))
      exact hin z
    have hfix := (w P₁ r₁).2 (h₂⁻¹ * h₁) hmem
    have := congrArg (ρ h₂) hfix
    simpa [← LinearEquiv.mul_apply, ← map_mul] using this
  let target := ∀ P : p.primesOver (𝓞 K),
    Fin (f P) → invariantSubmodule ρ ((Q' P).inertia H)
  let Φ : invariantSubmodule (indAction K ρ) I₀ ≃ₗ[E] target :=
    { toFun := fun F P r => ⟨F.1.1 (g P * σ₀ ^ r.1), fun v hv => by
        have h2 : (g P)⁻¹ * v.1 * g P ∈ I₀ := by
          rw [← mem_inertia_smul_iff (g := g P), ← hg_eq P]; exact fun x => hv x
        have h3 := hconj_pair.1 r.1 _ h2
        have hfix := congrArg (fun z => z.1 (g P * σ₀ ^ r.1)) (F.2 _ h3)
        change F.1.1 (g P * σ₀ ^ r.1 *
          ((σ₀ ^ r.1)⁻¹ * ((g P)⁻¹ * v.1 * g P) * σ₀ ^ r.1)) = F.1.1 (g P * σ₀ ^ r.1) at hfix
        have heq : g P * σ₀ ^ r.1 * ((σ₀ ^ r.1)⁻¹ * ((g P)⁻¹ * v.1 * g P) * σ₀ ^ r.1) =
            v.1 * (g P * σ₀ ^ r.1) := by group
        rw [heq] at hfix
        exact (F.1.2 v (g P * σ₀ ^ r.1)).symm.trans hfix⟩
      invFun := fun w =>
        ⟨⟨fun x => let d := chooseD x; ρ d.h (w d.P d.r).1, fun h' x => by
            let d₁ := chooseD (h'.1 * x)
            let d₂ := chooseD x
            have heq : d₁.h.1 * g d₁.P * σ₀ ^ d₁.r.1 * d₁.u =
                (h' * d₂.h).1 * g d₂.P * σ₀ ^ d₂.r.1 * d₂.u := by
              calc d₁.h.1 * g d₁.P * σ₀ ^ d₁.r.1 * d₁.u = h'.1 * x := d₁.hx.symm
                _ = h'.1 * (d₂.h.1 * g d₂.P * σ₀ ^ d₂.r.1 * d₂.u) :=
                    congrArg (h'.1 * ·) d₂.hx
                _ = (h' * d₂.h).1 * g d₂.P * σ₀ ^ d₂.r.1 * d₂.u := by
                    simp only [Subgroup.coe_mul]; group
            simpa [map_mul, LinearEquiv.mul_apply] using hwd d₁.hu d₂.hu heq⟩,
          fun u' hu' => Subtype.ext <| funext fun x => by
            let d₁ := chooseD (x * u')
            let d₂ := chooseD x
            have heq : d₁.h.1 * g d₁.P * σ₀ ^ d₁.r.1 * d₁.u =
                d₂.h.1 * g d₂.P * σ₀ ^ d₂.r.1 * (d₂.u * u') := by
              calc d₁.h.1 * g d₁.P * σ₀ ^ d₁.r.1 * d₁.u = x * u' := d₁.hx.symm
                _ = (d₂.h.1 * g d₂.P * σ₀ ^ d₂.r.1 * d₂.u) * u' :=
                    congrArg (· * u') d₂.hx
                _ = d₂.h.1 * g d₂.P * σ₀ ^ d₂.r.1 * (d₂.u * u') := by group
            exact hwd d₁.hu (I₀.mul_mem d₂.hu hu') heq⟩
      left_inv := fun F => Subtype.ext <| Subtype.ext <| funext fun x => by
        let d := chooseD x
        have hfix := congrArg (fun z => z.1 (g d.P * σ₀ ^ d.r.1)) (F.2 _ d.hu)
        change F.1.1 (g d.P * σ₀ ^ d.r.1 * d.u) = F.1.1 (g d.P * σ₀ ^ d.r.1) at hfix
        change ρ d.h (F.1.1 (g d.P * σ₀ ^ d.r.1)) = F.1.1 x
        conv_rhs => rw [d.hx]
        rw [← hfix, ← F.1.2]
        simp only [mul_assoc]
      right_inv := fun w => funext fun P => funext fun r => Subtype.ext <| by
        let d := chooseD (g P * σ₀ ^ r.1)
        have heq : d.h.1 * g d.P * σ₀ ^ d.r.1 * d.u = (1 : H).1 * g P * σ₀ ^ r.1 * 1 := by
          simpa using d.hx.symm
        simpa using hwd d.hu I₀.one_mem heq
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let hconj_P : ∀ P, ∀ u ∈ (Q' P).inertia H, (σ' P)⁻¹ * u * σ' P ∈ (Q' P).inertia H :=
    fun P u hu x => by
      have := hQ'p P
      have hstab : σ' P ∈ MulAction.stabilizer H (Q' P) :=
        (Subgroup.inv_mem_iff _).mp (IsArithFrobAt.mem_stabilizer (hσ' P))
      have heq : ((σ' P)⁻¹ * u * σ' P) • x - x =
          (σ' P)⁻¹ • (u • ((σ' P) • x) - (σ' P) • x) := by simp [smul_sub, mul_smul]
      rw [heq]
      exact (Ideal.mem_pointwise_smul_iff_inv_smul_mem (a := σ' P) (S := Q' P)).mp
        (hstab.symm ▸ hu ((σ' P) • x))
  let τ : ∀ P, invariantSubmodule ρ ((Q' P).inertia H) →ₗ[E]
      invariantSubmodule ρ ((Q' P).inertia H) :=
    fun P => restrictNormalEnd ρ ((Q' P).inertia H) (σ' P) (hconj_P P)
  have hshift : ∀ F, Φ (restrictNormalEnd (indAction K ρ) I₀ σ₀ hσ₀_conj F) =
      (LinearMap.pi fun P => (cyclicShiftLin (hf_pos P) (τ P)).comp (LinearMap.proj P)) (Φ F) := by
    intro F
    funext P r
    apply Subtype.ext
    change F.1.1 (g P * σ₀ ^ r.1 * σ₀) = _
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, cyclicShiftLin,
      LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hlt
    · change F.1.1 (g P * σ₀ ^ r.1 * σ₀) = F.1.1 (g P * σ₀ ^ (r.1 + 1))
      rw [mul_assoc, ← pow_succ]
    · have heq_f : r.1 + 1 = f P := by omega
      have hmul : g P * σ₀ ^ r.1 * σ₀ =
          (σ' P).1 * g P * ((σ₀ ^ f P)⁻¹ * ((g P)⁻¹ * (σ' P).1 * g P))⁻¹ := by
        rw [mul_assoc, ← pow_succ, heq_f]; group
      have hu_inv := I₀.inv_mem (hu_P_mem P)
      rw [hmul]
      have hfix := congrArg (fun z => z.1 ((σ' P).1 * g P)) (F.2 _ hu_inv)
      change F.1.1 ((σ' P).1 * g P * _) = F.1.1 ((σ' P).1 * g P) at hfix
      rw [hfix, F.1.2 (σ' P) (g P)]
      rfl
  unfold localLFactorPoly
  dsimp only
  refine (localLFactorPoly_congr_end Φ Φ.symm Φ.map_add Φ.map_smul
    Φ.left_inv Φ.right_inv hshift).trans ?_
  rw [det_one_sub_X_pi]
  refine Finset.prod_congr rfl fun P _ => ?_
  exact det_one_sub_X_cyclicShift (hf_pos P) (τ P)

private lemma localLFactor_eval_eq {E : Type*} [Field E]
    {a b f : ℕ} (hb : b = a ^ f)
    (p : E[X]) (ι : E →+* ℂ) (s : ℂ) :
    ((p.comp (Polynomial.X ^ f)).map ι).eval ((a : ℂ) ^ (-s)) =
      (p.map ι).eval ((b : ℂ) ^ (-s)) := by
  rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_comp,
    Polynomial.eval_pow, Polynomial.eval_X, hb, Nat.cast_pow]
  congr 1
  rw [← Complex.cpow_nat_mul, ← Complex.natCast_cpow_natCast_mul]

end MainProof

end OMAProof_mo_295691

theorem OMA.solution : type_of% @OMA.S_mo_295691.main := by
  intro L _ _ K _ l _ E _ _ _ _ _ _ V _ _ _ _ ρ
  have : NumberField K := NumberField.of_module_finite L K
  refine ⟨OMAProof_mo_295691.indModule_finiteDimensional K ρ.action,
    OMAProof_mo_295691.indAction_continuous K ρ, ?_⟩
  intro p _
  have := OMAProof_mo_295691.isInvariant_gal L
  have := OMAProof_mo_295691.isInvariant_fixing L K
  have := OMAProof_mo_295691.compactSpace_fixing L K
  have hQ_ex : ∃ Q : Ideal (𝓞 (AlgebraicClosure L)), Q.IsPrime ∧ Q.LiesOver p :=
    OMAProof_mo_295691.exists_prime_over_ringOfIntegers (E := AlgebraicClosure L) p
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Q, hQp, hQo⟩ := hQ_ex
    have := hQp; have := hQo
    obtain ⟨σ, hσ⟩ := OMAProof_mo_295691.exists_geomFrob_of_profinite
      (OMAProof_mo_295691.continuousSMul_gal_discrete L)
      (NumberField.RingOfIntegers.not_isField L) (p := p) (Q := Q)
    exact ⟨Q, hQp, hQo, σ, hσ⟩
  · intro P
    have : P.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P.1 p
    obtain ⟨Q, hQp, hQo⟩ :=
      OMAProof_mo_295691.exists_prime_over_ringOfIntegers (E := AlgebraicClosure L) P.1
    have := hQp; have := hQo
    obtain ⟨σ, hσ⟩ := OMAProof_mo_295691.exists_geomFrob_of_profinite
      (OMAProof_mo_295691.continuousSMul_fixing_discrete L K)
      (NumberField.RingOfIntegers.not_isField K) (p := P.1) (Q := Q)
    exact ⟨Q, hQp, hQo, σ, hσ⟩
  · intro Q hQp hQo σ hσ Q' hQ'p hQ'o σ' hσ'
    let := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 K)
    let := (Algebra.QuasiFinite.finite_primesOver (R := 𝓞 L) (S := 𝓞 K) p).fintype
    have hpoly := OMAProof_mo_295691.localLFactorPoly_ind_eq K ρ.action p Q σ hσ Q' hQ'p hQ'o σ' hσ'
    refine ⟨hpoly, fun ι s => ?_⟩
    unfold localLFactor
    rw [hpoly, Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun P _ => ?_
    have := hQ'p P
    have habs : Ideal.absNorm P.1 = Ideal.absNorm p ^ P.1.inertiaDeg (𝓞 L) :=
      (Ideal.absNorm_pow_inertiaDeg (R := 𝓞 L) (S := 𝓞 K) p P.1).symm
    exact OMAProof_mo_295691.localLFactor_eval_eq habs _ ι s
