import OMAStatements.S_mo_232072
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

noncomputable section

namespace D8AffineChevalley
open Set Topology TopologicalSpace
open MvPolynomial

abbrev A (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev pt {n : ℕ} (x : Fin n → ℂ) : PrimeSpectrum (A n) :=
  MvPolynomial.pointToPoint x

def AffineConstructible {n : ℕ} (s : Set (Fin n → ℂ)) : Prop :=
  s ∈ BooleanSubalgebra.closure
    {Z : Set (Fin n → ℂ) | ∃ I : Ideal (A n), Z = MvPolynomial.zeroLocus ℂ I}

theorem preimage_zero {n : ℕ} (I : Ideal (A n)) :
    pt ⁻¹' PrimeSpectrum.zeroLocus (I : Set (A n)) = MvPolynomial.zeroLocus ℂ I := by
  ext x
  change (∀ p ∈ I, p ∈ MvPolynomial.vanishingIdeal ℂ {x}) ↔
    (∀ p ∈ I, aeval x p = 0)
  simp only [MvPolynomial.mem_vanishingIdeal_singleton_iff]

theorem closed_constructible {n : ℕ} {t : Set (PrimeSpectrum (A n))}
    (ht : IsClosed t) : IsConstructible t := by
  have ho : IsConstructible tᶜ :=
    (NoetherianSpace.isCompact tᶜ).isConstructible ht.isOpen_compl
  simpa using ho.compl

theorem affine_lift {n : ℕ} {s : Set (Fin n → ℂ)} (hs : AffineConstructible s) :
    ∃ t : Set (PrimeSpectrum (A n)), IsConstructible t ∧ pt ⁻¹' t = s := by
  induction hs using BooleanSubalgebra.closure_bot_sup_induction with
  | mem z hz =>
    obtain ⟨I, rfl⟩ := hz
    exact ⟨_, closed_constructible (PrimeSpectrum.isClosed_zeroLocus _), preimage_zero I⟩
  | bot => exact ⟨∅, .empty, rfl⟩
  | sup s hs t ht ihs iht =>
    obtain ⟨s', hs', rfl⟩ := ihs
    obtain ⟨t', ht', rfl⟩ := iht
    exact ⟨s' ∪ t', hs'.union ht', rfl⟩
  | compl s hs ih =>
    obtain ⟨s', hs', rfl⟩ := ih
    exact ⟨s'ᶜ, hs'.compl, rfl⟩

theorem affine_preimage {n : ℕ} {t : Set (PrimeSpectrum (A n))}
    (ht : IsConstructible t) : AffineConstructible (pt ⁻¹' t) := by
  induction ht using IsConstructible.empty_union_induction with
  | open_retrocompact U hU hUc =>
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hU.isClosed_compl
    have hi : AffineConstructible (MvPolynomial.zeroLocus ℂ I) :=
      BooleanSubalgebra.subset_closure ⟨I, rfl⟩
    have he : U = (PrimeSpectrum.zeroLocus (I : Set (A n)))ᶜ := by
      rw [← hI, compl_compl]
    rw [he, preimage_compl, preimage_zero]
    exact BooleanSubalgebra.compl_mem hi
  | union s hs t ht ihs iht => exact BooleanSubalgebra.sup_mem ihs iht
  | compl s hs ih => exact BooleanSubalgebra.compl_mem ih

theorem closed_point_of_constructible {n : ℕ} {t : Set (PrimeSpectrum (A n))}
    (ht : IsConstructible t) (hne : t.Nonempty) : ∃ x : Fin n → ℂ, pt x ∈ t := by
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr ht
  obtain ⟨z, hz⟩ := hne
  obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hz
  have hloc : IsLocallyClosed C.toSet := by
    unfold PrimeSpectrum.BasicConstructibleSetData.toSet
    rw [Set.sdiff_eq]
    exact (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl.isLocallyClosed
  obtain ⟨y, hy, hclosed⟩ := nonempty_inter_closedPoints ⟨z, hzC⟩ hloc
  have hmax : y.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hclosed
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hmax
  have hxy : pt x = y := PrimeSpectrum.ext hx.symm
  refine ⟨x, ?_⟩
  rw [hxy]
  exact Set.mem_iUnion₂.mpr ⟨C, hC, hy⟩

theorem pt_injective {n : ℕ} : Function.Injective (@pt n) := by
  intro x y h
  funext i
  have hx : X i - C (x i) ∈ (pt x).asIdeal := by
    simp [pt, MvPolynomial.pointToPoint, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  rw [h] at hx
  have he : y i - x i = 0 := by
    simpa [pt, MvPolynomial.pointToPoint,
      MvPolynomial.mem_vanishingIdeal_singleton_iff] using hx
  exact (sub_eq_zero.mp he).symm

def substitution {n m : ℕ} (P : Fin m → A n) : A m →ₐ[ℂ] A n := aeval P

theorem substitution_finitePresentation {n m : ℕ} (P : Fin m → A n) :
    (substitution P).toRingHom.FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := MvPolynomial.C)
  have he : (substitution P).toRingHom.comp MvPolynomial.C =
      algebraMap ℂ (A n) := by ext; simp [substitution]
  rw [he]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem point_natural {n m : ℕ} (P : Fin m → A n) (x : Fin n → ℂ) :
    PrimeSpectrum.comap (substitution P).toRingHom (pt x) =
      pt (fun j => MvPolynomial.eval x (P j)) := by
  have he : (aeval x).comp (substitution P) =
      aeval (fun j => MvPolynomial.eval x (P j)) := by
    ext j
    simp [substitution]
  apply PrimeSpectrum.ext
  ext f
  change ((substitution P) f ∈ MvPolynomial.vanishingIdeal ℂ {x}) ↔
    (f ∈ MvPolynomial.vanishingIdeal ℂ {fun j => MvPolynomial.eval x (P j)})
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff,
    MvPolynomial.mem_vanishingIdeal_singleton_iff]
  rw [← he]
  rfl

theorem image_on_points {n m : ℕ} (P : Fin m → A n)
    {t : Set (PrimeSpectrum (A n))} (ht : IsConstructible t) :
    (fun x j => MvPolynomial.eval x (P j)) '' (pt ⁻¹' t) =
      pt ⁻¹' (PrimeSpectrum.comap (substitution P).toRingHom '' t) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨pt x, hx, point_natural P x⟩
  · rintro ⟨z, hz, hzy⟩
    let F : Set (PrimeSpectrum (A n)) :=
      PrimeSpectrum.comap (substitution P).toRingHom ⁻¹' {pt y}
    have hmy : (pt y).asIdeal.IsMaximal :=
      MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨y, rfl⟩
    have hF : IsClosed F :=
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hmy).preimage
          (PrimeSpectrum.continuous_comap _)
    have hne : (t ∩ F).Nonempty := ⟨z, hz, hzy⟩
    obtain ⟨x, hx, hxf⟩ := closed_point_of_constructible
      (ht.inter (closed_constructible hF)) hne
    refine ⟨x, hx, pt_injective ?_⟩
    rw [← point_natural]
    exact hxf

theorem affine_image {n m : ℕ} (P : Fin m → A n) {s : Set (Fin n → ℂ)}
    (hs : AffineConstructible s) :
    AffineConstructible ((fun x j => MvPolynomial.eval x (P j)) '' s) := by
  obtain ⟨t, ht, rfl⟩ := affine_lift hs
  rw [image_on_points P ht]
  exact affine_preimage (PrimeSpectrum.isConstructible_comap_image
    (substitution_finitePresentation P) ht)

end D8AffineChevalley

/-- The complex affine-space version, via the independently proved closed-point bridge. -/
theorem OMA.solution : type_of% @OMA.S_mo_232072.main := by
  intro n m P S hs
  exact D8AffineChevalley.affine_image P hs
