import OMAStatements.S_mo_302132
import Mathlib

/-
Disproof. The statement has no separatedness hypothesis, and a quasi-affine scheme is separated.
Counterexample (in every universe): let Z be the integers (lifted to the universe), S = Spec Z,
U = Spec Z[1/2], j : U ⟶ S the open immersion. Let X be the colimit of the wide span
S ⟵ U ⟶ S (two copies of S glued along U, i.e. Spec Z with the prime 2 doubled); Mathlib
provides colimits of such diagrams of open immersions. The two charts i false, i true : S ⟶ X
form a finite affine open cover, so X is Noetherian, and the map f : X ⟶ S that is the
identity on both charts is etale (etale is local on the source). If X were quasi-affine it
would be separated; the two charts agree on the dense open U of the reduced scheme S, so they
would be equal. But a maximal ideal containing 2 is not in the image of j, so the two charts
send it to different points of X.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.Mo302132

universe u

abbrev Z : Type u := ULift.{u} ℤ
abbrev ZL : Type u := Localization.Away (2 : Z.{u})

lemma two_ne_zero' : (2 : Z.{u}) ≠ 0 := by
  intro h
  have := congrArg ULift.down h
  simp at this

lemma two_not_unit : ¬ IsUnit (2 : Z.{u}) := by
  intro h
  have h2 : IsUnit ((ULift.ringEquiv : Z.{u} ≃+* ℤ) 2) := h.map _
  rw [map_ofNat, Int.isUnit_iff] at h2
  omega

instance zDomain : IsDomain Z.{u} := (ULift.ringEquiv : Z.{u} ≃+* ℤ).toMulEquiv.isDomain
instance zNoeth : IsNoetherianRing Z.{u} :=
  isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv : Z.{u} ≃+* ℤ).symm

noncomputable abbrev S : Scheme.{u} := Spec (CommRingCat.of Z.{u})
noncomputable abbrev U : Scheme.{u} := Spec (CommRingCat.of ZL.{u})
noncomputable abbrev j : U.{u} ⟶ S.{u} := Spec.map (CommRingCat.ofHom (algebraMap Z.{u} ZL.{u}))

instance jOpen : IsOpenImmersion j.{u} :=
  IsOpenImmersion.of_isLocalization (R := Z.{u}) (S := ZL.{u}) (2 : Z.{u})

instance jDom : IsDominant j.{u} := by
  constructor
  have h : DenseRange (PrimeSpectrum.comap (algebraMap Z.{u} ZL.{u})) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    have hinj : Function.Injective (algebraMap Z.{u} ZL.{u}) :=
      IsLocalization.injective ZL.{u} (M := Submonoid.powers (2 : Z.{u}))
        (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero')
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  exact h

noncomputable abbrev D : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan U.{u} (fun _ : Bool => S.{u}) (fun _ => j.{u})

instance dOpen {a b : WidePushoutShape Bool} (f : a ⟶ b) : IsOpenImmersion (D.{u}.map f) := by
  change WidePushoutShape.Hom a b at f
  cases f with
  | id a => exact inferInstanceAs (IsOpenImmersion (𝟙 (D.obj a)))
  | init b => exact jOpen

noncomputable abbrev X : Scheme.{u} := colimit D.{u}
noncomputable abbrev i (b : Bool) : S.{u} ⟶ X.{u} := colimit.ι D.{u} (some b)
noncomputable abbrev i₀ : U.{u} ⟶ X.{u} := colimit.ι D.{u} none
lemma ji (b : Bool) : j.{u} ≫ i b = i₀ := colimit.w D.{u} (WidePushoutShape.Hom.init b)

instance iOpen (b : Bool) : IsOpenImmersion (i.{u} b) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι D.{u} (some b)))

noncomputable abbrev charts : X.{u}.OpenCover where
  I₀ := Bool
  X _ := S.{u}
  f := i.{u}
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun b => iOpen.{u} b⟩
    intro x
    obtain ⟨a, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective D.{u} x
    cases a with
    | none => exact ⟨false, j y, (congrArg (fun k : U ⟶ X => k y) (ji false)).trans hy⟩
    | some b => exact ⟨b, y, hy⟩

noncomputable def f : X.{u} ⟶ S.{u} :=
  colimit.desc D.{u} (WidePushoutShape.mkCocone j.{u} (fun _ => 𝟙 S.{u}) (fun _ => Category.comp_id _))

lemma chart_f (b : Bool) : i.{u} b ≫ f = 𝟙 _ := colimit.ι_desc _ _

instance fEtale : Etale f.{u} := by
  have lh : IsZariskiLocalAtSource (@AlgebraicGeometry.Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale.{u}) (f := f) charts).mpr
  intro b
  change Etale (i b ≫ f)
  rw [chart_f]
  infer_instance

instance XNoeth : IsNoetherian X.{u} := by
  rw [isNoetherian_iff_of_finite_affine_openCover (𝒰 := charts)]
  intro b
  change IsNoetherianRing Γ(S, ⊤)
  exact IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩

lemma i_ne : i.{u} false ≠ i true := by
  intro h
  obtain ⟨M, hM, h2⟩ := exists_max_ideal_of_mem_nonunits
    (show (2 : Z.{u}) ∈ nonunits Z from two_not_unit)
  let p : S.{u} := ⟨M, hM.isPrime⟩
  have hp : i false p = i true p := by rw [h]
  obtain ⟨k, fi, fj, x, hx1, hx2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff D.{u}).mp hp
  change WidePushoutShape.Hom k (some false) at fi
  change WidePushoutShape.Hom k (some true) at fj
  cases fi with
  | id _ => cases fj
  | init _ =>
    have hx : j.{u} x = p := hx1
    let y : PrimeSpectrum ZL.{u} := x
    have hmem : algebraMap Z.{u} ZL.{u} 2 ∈ y.asIdeal := by
      have h3 : (2 : Z.{u}) ∈ (j.{u} x).asIdeal := by rw [hx]; exact h2
      exact h3
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (IsLocalization.Away.algebraMap_isUnit (2 : Z.{u})))

lemma not_qa : ¬ Scheme.IsQuasiAffine X.{u} := by
  intro h
  have : X.IsSeparated := inferInstance
  exact i_ne (ext_of_isDominant j ((ji false).trans (ji true).symm))

end OMA.Mo302132

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302132.main) := by
  intro h
  exact OMA.Mo302132.not_qa
    (h OMA.Mo302132.XNoeth inferInstance inferInstance OMA.Mo302132.f OMA.Mo302132.fEtale)
