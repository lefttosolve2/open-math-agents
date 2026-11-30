import OMAStatements.S_mo_13136

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Polynomial

namespace OpenSubfunctorCounterexample

open OMA.S_mo_13136

abbrev opens (k : CommRingCat) : Presheaf k where
  obj X := X.unop.left.Opens
  map g := TypeCat.ofHom (fun U => g.unop.left ⁻¹ᵁ U)
  map_id _ := rfl
  map_comp _ _ := rfl

def fullOpens (k : CommRingCat) : Subfunctor (opens k) where
  obj X := {U | U = (⊤ : X.unop.left.Opens)}
  map g := by
    intro U hU
    change U = ⊤ at hU
    change g.unop.left ⁻¹ᵁ U = ⊤
    rw [hU, Scheme.Hom.preimage_top]

lemma fullOpens_isOpen (k : CommRingCat) : IsOpenSubfunctor (fullOpens k) := by
  intro X U
  change X.left.Opens at U
  let V := Over.mk (U.ι ≫ X.hom)
  let i : V ⟶ X := Over.homMk U.ι rfl
  refine ⟨V, i, inferInstanceAs (IsOpenImmersion U.ι), ?_⟩
  intro Y g
  change g.left ⁻¹ᵁ U = ⊤ ↔ ∃ h : Y ⟶ V, h ≫ i = g
  constructor
  · intro hg
    have hincl : Set.range g.left ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact (show y ∈ g.left ⁻¹ᵁ U by rw [hg]; trivial)
    let l := IsOpenImmersion.lift U.ι g.left hincl
    have hl : l ≫ U.ι = g.left := IsOpenImmersion.lift_fac U.ι g.left hincl
    refine ⟨Over.homMk l ?_, ?_⟩
    · change l ≫ U.ι ≫ X.hom = Y.hom
      rw [← Category.assoc, hl, Over.w]
    · apply Over.OverMorphism.ext
      exact hl
  · rintro ⟨h, hh⟩
    have hg : h.left ≫ U.ι = g.left := congrArg Over.Hom.left hh
    rw [← hg, Scheme.Hom.comp_preimage]
    have htop : U.ι ⁻¹ᵁ U = ⊤ := by
      rw [← top_le_iff]
      intro y _
      exact y.property
    rw [htop, Scheme.Hom.preimage_top]

abbrev base := CommRingCat.of ℚ

abbrev P := CommRingCat.of ℚ[X]

abbrev line : OverField base :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* ℚ[X])))

abbrev point : OverField base := Over.mk (𝟙 (Spec base))

def coordinateOpen : line.left.Opens := PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X])

def evaluate (b : ℚ) : point ⟶ line :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom b))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp [Polynomial.evalRingHom])

lemma preimage_coordinate (R : CommRingCat) (f : P ⟶ R) :
    (Spec.map f) ⁻¹ᵁ coordinateOpen = PrimeSpectrum.basicOpen (f Polynomial.X) := by
  ext x
  rfl

lemma at_zero : (evaluate 0).left ⁻¹ᵁ coordinateOpen = ⊥ := by
  rw [evaluate]
  change (Spec.map _) ⁻¹ᵁ coordinateOpen = ⊥
  rw [preimage_coordinate]
  change PrimeSpectrum.basicOpen (Polynomial.eval 0 Polynomial.X : ℚ) = ⊥
  simp

lemma at_one : (evaluate 1).left ⁻¹ᵁ coordinateOpen = ⊤ := by
  rw [evaluate]
  change (Spec.map _) ⁻¹ᵁ coordinateOpen = ⊤
  rw [preimage_coordinate]
  change PrimeSpectrum.basicOpen (Polynomial.eval 1 Polynomial.X : ℚ) = ⊤
  simp

abbrev thickIdeal (n : ℕ) : Ideal ℚ[X] := Ideal.span ({(Polynomial.X : ℚ[X]) ^ n} : Set ℚ[X])

abbrev thick (n : ℕ) : OverField base :=
  Over.mk (Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (thickIdeal n)).comp Polynomial.C)))

def thickInclusion (n : ℕ) : thick n ⟶ line :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (thickIdeal n))))
    (by change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp]; rfl)

def toPoint (n : ℕ) : thick n ⟶ point :=
  Over.homMk (thick n).hom (by simp)

lemma thick_pullback (n : ℕ) : (thickInclusion n).left ⁻¹ᵁ coordinateOpen = ⊥ := by
  change (Spec.map _) ⁻¹ᵁ coordinateOpen = ⊥
  rw [preimage_coordinate]
  change PrimeSpectrum.basicOpen (Ideal.Quotient.mk (thickIdeal n) Polynomial.X) = ⊥
  rw [PrimeSpectrum.basicOpen_eq_bot_iff]
  refine ⟨n, ?_⟩
  change (Ideal.Quotient.mk (thickIdeal n) Polynomial.X) ^ n = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

lemma ideal_vanishes {V : OverField base} {i : V ⟶ line}
    (I : Ideal ℚ[X]) (e : V.left ≅ Spec (CommRingCat.of (ℚ[X] ⧸ I)))
    (he : i.left = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (hthick : ∀ n : ℕ, ∃ h : thick n ⟶ V, h ≫ i = thickInclusion n) : I = ⊥ := by
  apply eq_bot_iff.mpr
  intro p hp
  change p = 0
  apply Polynomial.ext
  intro d
  obtain ⟨h, hh⟩ := hthick (d + 1)
  let m := Spec.preimage (h.left ≫ e.hom)
  have hcomp : (thickInclusion (d + 1)).left =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ m) := by
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc, ← he]
    exact (congrArg Over.Hom.left hh).symm
  have hr := Spec.map_injective hcomp
  have hz : Ideal.Quotient.mk (thickIdeal (d + 1)) p = 0 := by
    have hcoeff := congrArg (fun f : P ⟶ CommRingCat.of (ℚ[X] ⧸ thickIdeal (d + 1)) => f p) hr
    simpa [m, Ideal.Quotient.eq_zero_iff_mem.mpr hp] using hcoeff
  have hdvd : (Polynomial.X : ℚ[X]) ^ (d + 1) ∣ p :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  rw [Polynomial.coeff_zero]
  exact (Polynomial.X_pow_dvd_iff.mp hdvd) d (Nat.lt_succ_self d)

end OpenSubfunctorCounterexample

open OMA.S_mo_13136 OpenSubfunctorCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_13136.main) := by
  intro H
  obtain ⟨Z, hZ, hfield⟩ := H base (Field.toIsField ℚ) (opens base) (fullOpens base)
    (fullOpens_isOpen base)
  obtain ⟨V, i, hi, hrepr⟩ := hZ line coordinateOpen
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp hi
  have hzero : (⊥ : point.left.Opens) ∈ Z.obj (op point) := by
    apply (hfield base (Field.toIsField ℚ) (𝟙 _) _).mpr
    change (⊥ : point.left.Opens) ≠ ⊤
    intro h
    let x : point.left := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ)
    have ht : x ∈ (⊤ : point.left.Opens) := trivial
    rw [← h] at ht
    exact ht
  have hthick (n : ℕ) : ∃ h : thick n ⟶ V, h ≫ i = thickInclusion n := by
    apply (hrepr (thick n) (thickInclusion n)).mp
    change (thickInclusion n).left ⁻¹ᵁ coordinateOpen ∈ Z.obj (op (thick n))
    rw [thick_pullback]
    have hz := Z.map (toPoint n).op hzero
    exact hz
  have hI := ideal_vanishes I e he hthick
  let j : ℚ[X] ⧸ I →+* ℚ := Ideal.Quotient.lift I (Polynomial.evalRingHom 1) (by
    intro p hp
    rw [hI] at hp
    change p = 0 at hp
    rw [hp, map_zero])
  have hj : Spec.map (CommRingCat.ofHom j) ≫ e.inv ≫ i.left = (evaluate 1).left := by
    rw [he, Iso.inv_hom_id_assoc, ← Spec.map_comp]
    rfl
  have hone : (⊤ : point.left.Opens) ∈ Z.obj (op point) := by
    have ht := (hrepr point (evaluate 1)).mpr
      ⟨Over.homMk (Spec.map (CommRingCat.ofHom j) ≫ e.inv) (by
        change (Spec.map (CommRingCat.ofHom j) ≫ e.inv) ≫ V.hom = point.hom
        rw [← Over.w i]
        calc
          _ = (Spec.map (CommRingCat.ofHom j) ≫ e.inv ≫ i.left) ≫ line.hom := by
            simp only [Category.assoc]
          _ = _ := by rw [hj, Over.w]), by
        apply Over.OverMorphism.ext
        change (Spec.map (CommRingCat.ofHom j) ≫ e.inv) ≫ i.left = (evaluate 1).left
        rw [Category.assoc, hj]⟩
    change (evaluate 1).left ⁻¹ᵁ coordinateOpen ∈ Z.obj (op point) at ht
    rwa [at_one] at ht
  exact ((hfield base (Field.toIsField ℚ) (𝟙 _) _).mp hone) rfl
