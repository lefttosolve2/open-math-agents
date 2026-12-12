import OMAStatements.S_mo_327876
import Mathlib

-- Problem: mo-327876
-- Upstream: https://mathoverflow.net/questions/327876
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


namespace OMA.Aux_mo_327876

open Polynomial PrimeSpectrum OMA.S_mo_327876

private theorem stage_cover (D K : Type*) [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (p : iv D K) :
    ∃ s, p ∈ stage D K s := by
  let f := IsLocalization.integerNormalization (nonZeroDivisors D) p.val
  obtain ⟨d, hd, he⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors D) p.val
  have he' : f.map (algebraMap D K) = C (algebraMap D K d) * p.val := by
    change f.map (algebraMap D K) = d • p.val at he
    rw [he, ← algebraMap_smul K d p.val, Polynomial.smul_eq_C_mul]
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hdiv (a : D) : d ∣ f.eval a := by
    have hp : ∃ b : D, p.val.eval (algebraMap D K a) = algebraMap D K b := p.property a
    obtain ⟨b, hb⟩ := hp
    refine ⟨b, (IsFractionRing.injective D K) ?_⟩
    rw [← eval_map_apply, he', eval_mul, eval_C, hb, map_mul]
  let t : Test D := ⟨f, d, hn, hdiv⟩
  have ht : gen D K t = p := by
    apply Subtype.ext
    change C (algebraMap D K d)⁻¹ * f.map (algebraMap D K) = p.val
    rw [he', ← mul_assoc, ← C_mul, inv_mul_cancel₀, C_1, one_mul]
    exact (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr hn
  refine ⟨{t}, ?_⟩
  rw [← ht]
  exact Algebra.subset_adjoin ⟨t, Finset.mem_singleton_self t, rfl⟩

section

variable {R A I : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {B : Finset I → Subalgebra R A} (mono : Monotone B)

private theorem inclusion_mem (P : Families B mono) {s t : Finset I} (h : s ⊆ t) (x : B s) :
    Subalgebra.inclusion (mono h) x ∈ (P.val t).asIdeal ↔ x ∈ (P.val s).asIdeal := by
  change x ∈ (comap (Subalgebra.inclusion (mono h)).toRingHom (P.val t)).asIdeal ↔ _
  rw [P.property s t h]

private def contract (p : PrimeSpectrum A) : Families B mono :=
  ⟨fun s => comap (B s).val.toRingHom p, fun _ _ _ => rfl⟩

private def CompatibleMem (P : Families B mono) (x : A) : Prop :=
  ∃ (s : Finset I) (hx : x ∈ B s), (⟨x, hx⟩ : B s) ∈ (P.val s).asIdeal

private theorem compatibleMem_iff (P : Families B mono) {s : Finset I} (x : B s) :
    CompatibleMem mono P x.val ↔ x ∈ (P.val s).asIdeal := by
  classical
  refine ⟨?_, fun hx => ⟨s, x.property, hx⟩⟩
  rintro ⟨t, ht, hxt⟩
  have htu : t ⊆ s ∪ t := Finset.subset_union_right
  have hsu : s ⊆ s ∪ t := Finset.subset_union_left
  apply (inclusion_mem mono P hsu x).mp
  have h := (inclusion_mem mono P htu ⟨x.val, ht⟩).mpr hxt
  exact h

variable (cover : ∀ x : A, ∃ s, x ∈ B s)

private def gluedIdeal (P : Families B mono) : Ideal A where
  carrier := {x | CompatibleMem mono P x}
  zero_mem' := ⟨∅, (B ∅).zero_mem, (P.val ∅).asIdeal.zero_mem⟩
  add_mem' := by
    classical
    intro x y hx hy
    obtain ⟨s, hxs, hpx⟩ := hx
    obtain ⟨t, hyt, hpy⟩ := hy
    let x' : B (s ∪ t) := ⟨x, mono Finset.subset_union_left hxs⟩
    let y' : B (s ∪ t) := ⟨y, mono Finset.subset_union_right hyt⟩
    exact (compatibleMem_iff mono P (x' + y')).mpr <|
      (P.val (s ∪ t)).asIdeal.add_mem
        ((inclusion_mem mono P Finset.subset_union_left ⟨x, hxs⟩).mpr hpx)
        ((inclusion_mem mono P Finset.subset_union_right ⟨y, hyt⟩).mpr hpy)
  smul_mem' := by
    classical
    intro a x hx
    obtain ⟨s, has⟩ := cover a
    obtain ⟨t, hxt, hpx⟩ := hx
    let a' : B (s ∪ t) := ⟨a, mono Finset.subset_union_left has⟩
    let x' : B (s ∪ t) := ⟨x, mono Finset.subset_union_right hxt⟩
    exact (compatibleMem_iff mono P (a' * x')).mpr <|
      (P.val (s ∪ t)).asIdeal.mul_mem_left a' ((inclusion_mem mono P Finset.subset_union_right ⟨x, hxt⟩).mpr hpx)

private def glue (P : Families B mono) : PrimeSpectrum A := by
  classical
  refine ⟨gluedIdeal mono cover P, Ideal.isPrime_iff.mpr ⟨?_, ?_⟩⟩
  · intro h
    have hm : (1 : A) ∈ gluedIdeal mono cover P := h.symm ▸ Submodule.mem_top
    exact (P.val ∅).isPrime.one_notMem <|
      (compatibleMem_iff mono P (1 : B ∅)).mp hm
  · intro x y hxy
    obtain ⟨s, hxs⟩ := cover x
    obtain ⟨t, hyt⟩ := cover y
    let x' : B (s ∪ t) := ⟨x, mono Finset.subset_union_left hxs⟩
    let y' : B (s ∪ t) := ⟨y, mono Finset.subset_union_right hyt⟩
    exact ((P.val (s ∪ t)).isPrime.mem_or_mem
      ((compatibleMem_iff mono P (x' * y')).mp hxy)).imp
        (compatibleMem_iff mono P x').mpr (compatibleMem_iff mono P y').mpr

private theorem glue_mem (P : Families B mono) {s : Finset I} (x : B s) :
    x.val ∈ (glue mono cover P).asIdeal ↔ x ∈ (P.val s).asIdeal :=
  compatibleMem_iff mono P x

private def spectrumHomeomorph : PrimeSpectrum A ≃ₜ Families B mono where
  toFun := contract mono
  invFun := glue mono cover
  left_inv p := by
    apply PrimeSpectrum.ext
    ext x
    obtain ⟨s, hx⟩ := cover x
    exact glue_mem mono cover (contract mono p) (⟨x, hx⟩ : B s)
  right_inv P := by
    apply Subtype.ext
    funext s
    apply PrimeSpectrum.ext
    ext x
    exact glue_mem mono cover P x
  continuous_toFun := by
    exact (continuous_pi fun s => continuous_comap (B s).val.toRingHom).subtype_mk _
  continuous_invFun := by
    apply isTopologicalBasis_basic_opens.continuous_iff.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨s, hx⟩ := cover x
    let x' : B s := ⟨x, hx⟩
    have hc : Continuous (fun P : Families B mono => P.val s) :=
      (continuous_apply s).comp continuous_subtype_val
    convert isOpen_basicOpen.preimage hc using 1
    ext P
    exact (glue_mem mono cover P x').not

end

end OMA.Aux_mo_327876

theorem OMA.solution : type_of% @OMA.S_mo_327876.main := by
  intro D K _ _ _ _ _
  exact ⟨OMA.Aux_mo_327876.spectrumHomeomorph
    (fun _ _ h => Algebra.adjoin_mono (Set.image_mono h))
    (OMA.Aux_mo_327876.stage_cover D K), fun _ _ => rfl⟩
