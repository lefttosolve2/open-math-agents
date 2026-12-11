import OMAStatements.S_mo_466946
import Mathlib

/-!
An ambient motion starting at the identity and ending at a sphere homeomorphism
fixing the knot pointwise traces a homotopy-ribbon annulus. If its trace could
be straightened relative to the end spheres, the resulting composition would
homotope the terminal map of the knot complement to the identity.
-/

namespace OMA.R_mo_466946_R1

open OMA.S_mo_466946 Set CategoryTheory
open scoped unitInterval ContinuousMap

private abbrev productAnnulus (K : Set ThreeSphere) : Set Cylinder :=
  K ×ˢ (univ : Set I)

private def complementMap {K : Set ThreeSphere} (e : ThreeSphere ≃ₜ ThreeSphere)
    (he : ∀ x ∈ K, e x = x) : ↑Kᶜ ≃ₜ ↑Kᶜ :=
  e.subtype (fun x => by
    change (x ∉ K) ↔ e x ∉ K
    constructor
    · intro hx h
      exact hx (e.injective (he _ h) ▸ h)
    · intro hx h
      exact hx ((he x h).symm ▸ h))

private theorem preimage_mem_image {X Y : Type*} {f : X → Y} (hf : Function.Injective f)
    (A : Set X) (x : X) : f x ∈ f '' A ↔ x ∈ A := by
  simp only [mem_image, hf.eq_iff, exists_eq_right]

private def cylinderAt (H : (I × Cylinder) ≃ₜ (I × Cylinder))
    (ht : ∀ t q, (H (t, q)).1 = t) (t : I) : Cylinder ≃ₜ Cylinder where
  toFun q := (H (t, q)).2
  invFun q := (H.symm (t, q)).2
  left_inv q := by
    have h : (t, (H (t, q)).2) = H (t, q) := Prod.ext (ht t q).symm rfl
    change (H.symm (t, (H (t, q)).2)).2 = q
    rw [h, H.symm_apply_apply]
  right_inv q := by
    have h : (H.symm (t, q)).1 = t := by
      have hh := ht (H.symm (t, q)).1 (H.symm (t, q)).2
      rw [Prod.eta, H.apply_symm_apply] at hh
      exact hh.symm
    have hp : (t, (H.symm (t, q)).2) = H.symm (t, q) := Prod.ext h.symm rfl
    change (H (t, (H.symm (t, q)).2)).2 = q
    rw [hp, H.apply_symm_apply]
  continuous_toFun := continuous_snd.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_snd.comp (H.symm.continuous.comp (continuous_const.prodMk continuous_id))

private def sliceEquiv (X : Type*) [TopologicalSpace X] (t : I) : X ≃ₕ (X × I) where
  toFun := ⟨fun x => (x, t), continuous_id.prodMk continuous_const⟩
  invFun := ContinuousMap.fst
  left_inv := ⟨ContinuousMap.Homotopy.refl _⟩
  right_inv := ⟨{
    toFun := fun p => (p.2.1, Set.Icc.convexComb t p.2.2 p.1)
    continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
      (Set.Icc.continuous_convexComb_prod.comp (continuous_const.prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))
    map_zero_left := fun p => by simp
    map_one_left := fun p => by simp }⟩

private theorem groupEquiv_bijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) : Function.Bijective (FundamentalGroup.map e.toFun x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  exact E.fullyFaithfulFunctor.map_bijective (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)

private def imageComplement {K : Set ThreeSphere} (F : Cylinder ≃ₜ Cylinder) :
    (↑Kᶜ × I) ≃ₜ ↑(F '' productAnnulus K)ᶜ := by
  let h : ↑(productAnnulus K)ᶜ ≃ₜ ↑(F '' productAnnulus K)ᶜ :=
    F.subtype (fun q => not_congr (preimage_mem_image F.injective _ q).symm)
  let e : (↑Kᶜ × I) ≃ₜ ↑(productAnnulus K)ᶜ := {
    toFun := fun p => ⟨(p.1, p.2), fun hp => p.1.2 hp.1⟩
    invFun := fun p => (⟨p.1.1, fun hp => p.2 ⟨hp, mem_univ _⟩⟩, p.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).subtype_mk _
    continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val) }
  exact e.trans h

private theorem end_map {K : Set ThreeSphere} {e : ThreeSphere ≃ₜ ThreeSphere}
    (he : ∀ x ∈ K, e x = x) (F : Cylinder ≃ₜ Cylinder) (t : I)
    (hF : ∀ x, F (x, t) = (e x, t))
    (hend : ∀ x, (x, t) ∈ F '' productAnnulus K ↔ x ∈ K) (x : ↑Kᶜ) :
    Function.Bijective (FundamentalGroup.map (endInclusion t hend) x) := by
  let g := (complementMap e he).symm.toHomotopyEquiv.trans
    ((sliceEquiv (↑Kᶜ : Type) t).trans (imageComplement (K := K) F).toHomotopyEquiv)
  have hg : g.toFun = endInclusion t hend := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change F (e.symm z.1, t) = (z.1, t)
    rw [hF, e.apply_symm_apply]
  rw [← hg]
  exact groupEquiv_bijective g x

private theorem image_end {K : Set ThreeSphere} {e : ThreeSphere ≃ₜ ThreeSphere}
    (he : ∀ x ∈ K, e x = x) {F : Cylinder ≃ₜ Cylinder} {t : I}
    (hF : ∀ x, F (x, t) = (e x, t)) (x : ThreeSphere) :
    (x, t) ∈ F '' productAnnulus K ↔ x ∈ K := by
  obtain ⟨z, rfl⟩ := e.surjective x
  rw [← hF, preimage_mem_image F.injective]
  simp only [productAnnulus, mem_prod, mem_univ, and_true]
  exact ⟨fun h => (he z h).symm ▸ h,
    fun h => e.injective (he (e z) h) ▸ h⟩

private theorem transport_flat {k : S_mo_466946.Circle → ThreeSphere} {F : Cylinder ≃ₜ Cylinder}
    (hF : ∀ q, (F q).2 = q.2) (hend : ∀ x t, IsEnd t → F (k x, t) = (k x, t))
    (h : IsLocallyFlatAnnulus k (productAnnulus (range k))) :
    IsLocallyFlatAnnulus k (F '' productAnnulus (range k)) := by
  obtain ⟨⟨f, hf, hr, hends, hproper⟩, hcharts⟩ := h
  refine ⟨⟨F ∘ f, F.isEmbedding.comp hf, by rw [range_comp, hr], ?_, ?_⟩, ?_⟩
  · intro x t ht
    change F (f (x, t)) = (k x, t)
    rw [hends x t ht, hend x t ht]
  · intro q
    change IsEnd (F (f q)).2 ↔ IsEnd q.2
    rw [hF, hproper]
  · rintro _ ⟨q, hq, rfl⟩
    have hmove {Y : Type} [TopologicalSpace Y] {B : Set Y} {y : Y} :
        HasPairChart (productAnnulus (range k)) q B y →
          HasPairChart (F '' productAnnulus (range k)) (F q) B y := by
      rintro ⟨U, V, hU, hV, ho, hv, e, he, hpair⟩
      let eU : U ≃ₜ (F '' U) := F.subtype (fun x => (preimage_mem_image F.injective U x).symm)
      refine ⟨F '' U, V, ⟨q, hU, rfl⟩, hV, F.isOpenMap U ho, hv, eU.symm.trans e, ?_, ?_⟩
      · change e (eU.symm (eU ⟨q, hU⟩)) = ⟨y, hV⟩
        rwa [eU.symm_apply_apply]
      · intro p
        have hval : F (eU.symm p).1 = p.1 := congrArg Subtype.val (eU.apply_symm_apply p)
        rw [← hval, preimage_mem_image F.injective]
        exact hpair (eU.symm p)
    simpa only [hF] using ⟨fun he => hmove ((hcharts q hq).1 he),
      fun he => hmove ((hcharts q hq).2 he)⟩

private theorem nonproduct_of_motion {K : Set ThreeSphere} {e : ThreeSphere ≃ₜ ThreeSphere}
    (he : ∀ x ∈ K, e x = x) {F : Cylinder ≃ₜ Cylinder}
    (h0 : ∀ x, F (x, 0) = (x, 0)) (h1 : ∀ x, F (x, 1) = (e x, 1))
    (hne : ¬ (ContinuousMap.id (↑Kᶜ : Type)).Homotopic (complementMap e he).toHomotopyEquiv.toFun) :
    ¬ IsProductUpToIsotopy K (F '' productAnnulus K) := by
  rintro ⟨H, htime, _, hends, hprod⟩
  let G := cylinderAt H htime 1
  let L := F.trans G
  have hL : L '' productAnnulus K = productAnnulus K := by
    change (G ∘ F) '' productAnnulus K = _
    rw [image_comp]
    exact hprod
  have hfix (q : Cylinder) (ht : IsEnd q.2) : G q = q := congrArg Prod.snd (hends 1 q ht)
  have hmem (p : I × ↑Kᶜ) : (L (p.2, p.1)).1 ∈ Kᶜ := by
    intro hp
    have hprodmem : L (p.2, p.1) ∈ productAnnulus K := ⟨hp, mem_univ _⟩
    rw [← hL, preimage_mem_image L.injective] at hprodmem
    exact p.2.2 hprodmem.1
  apply hne
  refine ⟨{
    toFun := fun p => ⟨(L (p.2, p.1)).1, hmem p⟩
    continuous_toFun := (continuous_fst.comp (L.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))).subtype_mk hmem
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    change (G (F (x, 0))).1 = x
    rw [h0, hfix (x, 0) (Or.inl rfl)]
  · intro x
    apply Subtype.ext
    change (G (F (x, 1))).1 = e x
    rw [h1, hfix (e x, 1) (Or.inr rfl)]

/-- A pointwise knot symmetry supported in the open hemisphere whose action on
its complement is not homotopic to the identity. -/
def H1 : Prop :=
  ∃ (k : S_mo_466946.Circle → ThreeSphere) (e : ThreeSphere ≃ₜ ThreeSphere)
    (he : ∀ x ∈ range k, e x = x),
    IsKnot k ∧ Nonempty ↑(range k)ᶜ ∧ (∀ x : ThreeSphere, x.1 3 ≤ 0 → e x = x) ∧
    ¬ (ContinuousMap.id (↑(range k)ᶜ : Type)).Homotopic (complementMap e he).toHomotopyEquiv.toFun

/-- The ambient Alexander isotopy for a homeomorphism fixed on the closed
hemisphere, written as a homeomorphism preserving the time coordinate. -/
def H2 : Prop :=
  ∀ e : ThreeSphere ≃ₜ ThreeSphere, (∀ x : ThreeSphere, x.1 3 ≤ 0 → e x = x) →
    ∃ F : Cylinder ≃ₜ Cylinder, (∀ q, (F q).2 = q.2) ∧
      (∀ x, F (x, 0) = (x, 0)) ∧ ∀ x, F (x, 1) = (e x, 1)

/-- The cylinder on a locally flat knot is locally flat, including at the ends. -/
def H3 : Prop :=
  ∀ k : S_mo_466946.Circle → ThreeSphere, IsKnot k → IsLocallyFlatAnnulus k (productAnnulus (range k))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_466946.main := by
  rintro ⟨k, e, he, hk, ⟨x⟩, hfix, hne⟩ hmotion hflat
  obtain ⟨F, htime, h0, h1⟩ := hmotion e hfix
  let K := range k
  let A := F '' productAnnulus K
  have h0' : ∀ z, F (z, (0 : I)) = (Homeomorph.refl ThreeSphere z, 0) := h0
  have hfix0 : ∀ z ∈ K, Homeomorph.refl ThreeSphere z = z := fun _ _ => rfl
  let hbot := image_end hfix0 h0'
  let htop := image_end he h1
  refine ⟨k, A, hk, transport_flat htime ?_ (hflat k hk),
    ⟨hbot, htop, x, x, (end_map hfix0 F 0 h0' hbot x).1, (end_map he F 1 h1 htop x).2⟩,
    nonproduct_of_motion he h0 h1 hne⟩
  rintro z _ (rfl | rfl)
  · exact h0 (k z)
  · rw [h1, he _ ⟨z, rfl⟩]

end OMA.R_mo_466946_R1
