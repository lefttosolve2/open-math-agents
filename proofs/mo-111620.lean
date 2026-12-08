import OMAStatements.S_mo_111620

open OMA.S_mo_111620
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace OMA.P_mo_111620

universe u
variable {k : Type u} [Field k]
variable {F H Q : (SchemeOver k)ᵒᵖ ⥤ AddCommGrpCat.{u+1}} {p : ℕ}

noncomputable def incl (p : ℕ) (F : (SchemeOver k)ᵒᵖ ⥤ AddCommGrpCat.{u+1}) :
    primaryPresheaf p F ⟶ F where
  app T := AddCommGrpCat.ofHom (AddCommGroup.primaryComponent (F.obj T) p).subtype
  naturality := by intros; ext x; rfl

noncomputable def pmap (p : ℕ) (f : F ⟶ Q) :
    primaryPresheaf p F ⟶ primaryPresheaf p Q :=
  factorThroughPrimary (i := incl p F ≫ f) (by
    intro T x
    obtain ⟨n, hn⟩ := x.property
    refine ⟨n, ?_⟩
    change p^n • f.app T x.val = 0
    rw [← map_nsmul, hn, map_zero])

lemma pmap_val (f : F ⟶ Q) (T : (SchemeOver k)ᵒᵖ) (x : primaryPresheaf p F |>.obj T) :
    (pmap p f |>.app T x).val = f.app T x.val := rfl

lemma coker_surj (i : H ⟶ F) (T : (SchemeOver k)ᵒᵖ) :
    Function.Surjective ((cokernel.π i).app T) :=
  (AddCommGrpCat.epi_iff_surjective _).mp (NatTrans.epi_iff_epi_app _ |>.mp inferInstance T)

lemma coker_exact (i : H ⟶ F) (T : (SchemeOver k)ᵒᵖ) (x : F.obj T)
    (hx : (cokernel.π i).app T x = 0) : ∃ y : H.obj T, i.app T y = x := by
  have h := (ShortComplex.cokernelSequence_exact i).map ((evaluation _ _).obj T)
  exact ((ShortComplex.ab_exact_iff _).mp h) x hx

noncomputable def comparison (i : H ⟶ F) (hi : LandsInPrimary p i) :
    cokernel (factorThroughPrimary hi) ⟶ primaryPresheaf p (cokernel i) :=
  cokernel.desc _ (pmap p (cokernel.π i)) (by
    ext T x
    apply Subtype.ext
    change (cokernel.π i).app T (i.app T x) = 0
    have h := congrArg (fun f : H ⟶ cokernel i => f.app T x) (cokernel.condition i)
    exact h)

lemma comparison_apply (i : H ⟶ F) (hi : LandsInPrimary p i)
    (T : (SchemeOver k)ᵒᵖ) (x : (primaryPresheaf p F).obj T) :
    (comparison i hi).app T ((cokernel.π (factorThroughPrimary hi)).app T x) =
      (pmap p (cokernel.π i)).app T x := by
  have hh : cokernel.π (factorThroughPrimary hi) ≫ comparison i hi = pmap p (cokernel.π i) := by
    unfold comparison
    simp
  exact congrArg (fun f : primaryPresheaf p F ⟶ primaryPresheaf p (cokernel i) =>
    f.app T x) hh

set_option maxHeartbeats 800000 in
lemma comparison_iso (i : H ⟶ F) (hi : LandsInPrimary p i) :
    IsIso (comparison i hi) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro T
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := coker_surj (factorThroughPrimary hi) T a
    obtain ⟨y, rfl⟩ := coker_surj (factorThroughPrimary hi) T b
    rw [comparison_apply, comparison_apply] at hab
    have he : (cokernel.π i).app T x.val = (cokernel.π i).app T y.val :=
      congrArg Subtype.val hab
    obtain ⟨z, hz⟩ := coker_exact i T (x.val - y.val) (by rw [map_sub, he, sub_self])
    have hh : (factorThroughPrimary hi).app T z = x - y := Subtype.ext hz
    have hz' := congrArg (fun f : H ⟶ cokernel (factorThroughPrimary hi) =>
      f.app T z) (cokernel.condition (factorThroughPrimary hi))
    change (cokernel.π (factorThroughPrimary hi)).app T ((factorThroughPrimary hi).app T z) = 0 at hz'
    rw [hh, map_sub, sub_eq_zero] at hz'
    exact hz'
  · intro a
    obtain ⟨x, hx⟩ := coker_surj i T a.val
    obtain ⟨n, hn⟩ := a.property
    obtain ⟨z, hz⟩ := coker_exact i T (p^n • x) (by rw [map_nsmul, hx, hn])
    obtain ⟨m, hm⟩ := hi T z
    have hprim : x ∈ AddCommGroup.primaryComponent (F.obj T) p := by
      refine ⟨n+m, ?_⟩
      rw [pow_add, mul_nsmul, ← hz, hm]
    let xx : (primaryPresheaf p F).obj T := ⟨x, hprim⟩
    refine ⟨(cokernel.π (factorThroughPrimary hi)).app T xx, ?_⟩
    exact (comparison_apply i hi T xx).trans (Subtype.ext hx)

set_option maxHeartbeats 800000 in
lemma pmap_local (J : GrothendieckTopology (SchemeOver k))
    (f : F ⟶ Q) [Presheaf.IsLocallyInjective J f] [Presheaf.IsLocallySurjective J f] :
    Presheaf.IsLocallyInjective J (pmap p f) ∧ Presheaf.IsLocallySurjective J (pmap p f) := by
  constructor
  · constructor
    intro T x y h
    have he : f.app T x.val = f.app T y.val := congrArg Subtype.val h
    apply J.superset_covering _ (Presheaf.equalizerSieve_mem J f _ _ he)
    intro Y g hg
    exact Subtype.ext hg
  · constructor
    intro U a
    obtain ⟨n, hn⟩ := a.property
    let S := Presheaf.imageSieve f a.val
    have hS : S ∈ J U := Presheaf.imageSieve_mem J f a.val
    let R : ∀ ⦃Y : SchemeOver k⦄ ⦃g : Y ⟶ U⦄ (h : S g), Sieve Y :=
      fun Y g h => Presheaf.equalizerSieve (p^n • h.choose) (0 : F.obj (op Y))
    apply J.superset_covering _ (J.bind_covering (R := R) hS ?_)
    · rintro Y g ⟨Z, b, c, hb, hc, rfl⟩
      have hp : F.map b.op hb.choose ∈ AddCommGroup.primaryComponent (F.obj (op Y)) p := by
        refine ⟨n, ?_⟩
        change F.map b.op (p^n • hb.choose) = F.map b.op 0 at hc
        rwa [map_nsmul, map_zero] at hc
      refine ⟨⟨F.map b.op hb.choose, hp⟩, ?_⟩
      apply Subtype.ext
      change f.app _ (F.map b.op hb.choose) = Q.map (b ≫ c).op a.val
      rw [NatTrans.naturality_apply, hb.choose_spec, op_comp, Functor.map_comp]
      rfl
    · intro Y g hg
      apply Presheaf.equalizerSieve_mem J f
      rw [map_nsmul, hg.choose_spec, ← map_nsmul, hn, map_zero, map_zero]

end OMA.P_mo_111620

open OMA.P_mo_111620

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_111620.main := by
  intro p _ k _ _ _ A G i ha hg hc hi
  dsimp only
  let J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))
  let q := cokernel (points.map i)
  let f := toSheafify J q
  haveI := comparison_iso (points.map i) hi
  obtain ⟨h₁, h₂⟩ := pmap_local (p := p) J f
  letI := h₁
  letI := h₂
  have hW := J.W_of_isLocallyBijective (pmap p f)
  haveI := (J.W_iff _).mp hW
  exact ⟨(fppfSheafify k).mapIso (asIso (comparison (points.map i) hi)) ≪≫
    asIso ((fppfSheafify k).map (pmap p f))⟩
