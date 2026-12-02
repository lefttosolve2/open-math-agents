import OMAStatements.S_mo_235577
import Mathlib

open OMA.S_mo_235577 IsLocalRing

namespace WeakFiniteExample

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem prime_cases {I : Ideal R} (h : I.IsPrime) :
    I = ⊥ ∨ I = maximalIdeal R := by
  by_cases e : I = ⊥
  · exact Or.inl e
  · exact Or.inr (eq_maximalIdeal (h.isMaximal e))

private theorem ass_fin (M : ModuleCat.{u} R) : (associatedPrimes R M).Finite := by
  apply (Set.toFinite ({⊥, maximalIdeal R} : Set (Ideal R))).subset
  intro I h
  simpa using prime_cases h.1

private theorem dim_zero (M : ModuleCat.{u} R) [Nontrivial M] {r : R} (hr : r ≠ 0)
    (kill : ∀ x : M, r • x = 0) : Module.supportDim R M = 0 := by
  have hh (p : Module.support R M) : p.val.asIdeal = maximalIdeal R := by
    have h := Module.annihilator_le_of_mem_support p.property
    have hr' : r ∈ p.val.asIdeal := h ((Module.mem_annihilator).2 kill)
    rcases prime_cases p.val.isPrime with h' | h'
    · exact False.elim (hr (by simpa [h'] using hr'))
    · exact h'
  letI : Subsingleton (Module.support R M) := ⟨fun a b => Subtype.ext
    (PrimeSpectrum.ext (by rw [hh a, hh b]))⟩
  letI : Nonempty (Module.support R M) := (Module.nonempty_support_of_nontrivial (R := R) (M := M)).to_subtype
  exact Order.krullDim_eq_zero

private theorem fracSurj {r : R} (hr : r ≠ 0) :
    Function.Surjective (fun x : K => r • x) := by
  intro y
  refine ⟨y / algebraMap R K r, ?_⟩
  change r • (y / algebraMap R K r) = y
  rw [Algebra.smul_def]
  field_simp [(map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr]

private theorem regkill (M : ModuleCat.{u} R) (r : R) (x : regularQuot R M r) : r • x = 0 := by
  obtain ⟨y, rfl⟩ := (times R M r).mkQ_surjective x
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩

private def family (R K : Type u) [CommRing R] [Field K] [Algebra R K] (t : R) :
    Set (ModuleCat.{u} R) :=
  {M | (Module.Finite R M ∧ ∃ n : ℕ, ∀ x : M, t ^ n • x = 0) ∨
    Nonempty (M ≃ₗ[R] R × K)}

private theorem fam_ok {t : R} (ht : Irreducible t) : admissible R (family R K t) := by
  classical
  have htmem : t ∈ maximalIdeal R := ht.not_isUnit
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).1 ht
  intro M hm
  rcases hm with ⟨hfin,n,hn⟩ | ⟨e⟩
  · letI := hfin
    refine ⟨inferInstance, ?_, ass_fin M, Or.inl ⟨Module.Finite.of_surjective _ (Ideal.primaryComponent M (maximalIdeal R)).mkQ_surjective, n, ?_⟩⟩
    · intro r hr hM hinj
      letI := hM
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (hmax ▸ hr)
      obtain ⟨x,hx⟩ := exists_ne (0 : M)
      have hi : Function.Injective (fun z : M => (t * a) ^ n • z) := by
        clear hn
        induction n with
        | zero => intro x y h; simpa only [pow_zero, one_smul] using h
        | succ n ih => simpa only [pow_succ', mul_smul, Function.comp_def] using hinj.comp ih
      exact (hx (hi (by simp [mul_pow, mul_smul, hn]))).elim
    · intro x
      obtain ⟨y,rfl⟩ := (Ideal.primaryComponent M (maximalIdeal R)).mkQ_surjective x
      change t ^ n • (Ideal.primaryComponent M (maximalIdeal R)).mkQ y = 0
      rw [← LinearMap.map_smul, hn, map_zero]
  · obtain ⟨e⟩ := e
    have inject (r : R) (hr : r ≠ 0) : Function.Injective (fun x : M => r • x) := by
      intro x y h
      apply e.injective
      have he : r • e x = r • e y := by simpa only [← map_smul] using congrArg e h
      apply Prod.ext
      · exact mul_left_cancel₀ hr (congrArg Prod.fst he)
      · have hs : r • (e x).2 = r • (e y).2 := congrArg Prod.snd he
        exact mul_left_cancel₀ ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr)
          (by simpa only [Algebra.smul_def] using hs)
    have soc : Subsingleton (ResidueField R →ₗ[R] M) := by
      refine ⟨fun f g => LinearMap.ext fun y => inject t ht.ne_zero ?_⟩
      have hy : t • y = 0 := by
        rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq, (residue_eq_zero_iff t).mpr htmem, zero_mul]
      simp [← LinearMap.map_smul, hy]
    letI := soc
    refine ⟨inferInstance, ?_, ass_fin M, ?_⟩
    · intro r hr hM hi
      letI := hM
      have hr0 : r ≠ 0 := by
        rintro rfl
        obtain ⟨x,hx⟩ := exists_ne (0 : M)
        exact hx (hi (by simp))
      let q := (times R M r).mkQ
      let g := q.comp (e.symm.toLinearMap.comp (LinearMap.inl R R K))
      have hg : Function.Surjective g := by
        intro z
        obtain ⟨y,rfl⟩ := (times R M r).mkQ_surjective z
        obtain ⟨k,hk⟩ := fracSurj (K := K) hr0 (e y).2
        refine ⟨(e y).1, ?_⟩
        apply (Submodule.Quotient.eq _).mpr
        refine ⟨e.symm (0,-k), ?_⟩
        apply e.injective
        change e (r • e.symm (0,-k)) = e (e.symm ((e y).1,0) - y)
        simp [map_smul, hk, Prod.ext_iff]
      have hfin := Module.Finite.of_surjective g hg
      have hntr : Nontrivial (regularQuot R M r) := by
        apply nontrivial_of_ne (q (e.symm (1,0))) 0
        intro he
        obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
        have h : r * (e y).1 = 1 := by
          change r • y = e.symm (1,0) at hy
          simpa using congrArg Prod.fst (congrArg e hy)
        exact (show ¬ IsUnit r from hr) (isUnit_iff_exists_inv.mpr ⟨_, h⟩)
      letI := hntr
      obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 ht
      refine ⟨Or.inl ⟨hfin,n,fun x => ?_⟩, hntr, ?_⟩
      · have h := regkill M r x
        have h := (congrArg (fun a : R => a • x) hu.symm).trans h
        rw [mul_smul] at h
        exact u.isUnit.smul_left_cancel.mp (h.trans (smul_zero (↑u : R)).symm)
      · have hdim := IsPrincipalIdealRing.ringKrullDim_eq_one R (IsDiscreteValuationRing.not_isField R)
        rw [dim_zero _ hr0 (regkill M r), zero_add]
        apply le_antisymm ((Module.supportDim_le_ringKrullDim R M).trans hdim.le)
        rw [← hdim, ← Module.supportDim_self_eq_ringKrullDim]
        exact Module.supportDim_le_of_injective
          (e.symm.toLinearMap.comp (LinearMap.inl R R K))
          (e.symm.injective.comp (fun _ _ h => congrArg Prod.fst h))
    · have ht0 : Ideal.primaryComponent M (maximalIdeal R) = ⊥ := by
        apply le_antisymm _ bot_le
        intro x hx
        obtain ⟨n,hn⟩ := (Ideal.primaryComponent_mem _ _ _).mp hx
        have hk := (Submodule.mem_torsionBySet_iff _ _).mp hn
          ⟨t^n, Ideal.pow_mem_pow htmem n⟩
        change x = 0
        apply inject (t ^ n) (pow_ne_zero n ht.ne_zero)
        change t ^ n • x = t ^ n • (0 : M)
        rw [smul_zero]
        exact hk
      exact Or.inr ⟨((Ideal.primaryComponent M (maximalIdeal R)).quotEquivOfEqBot ht0).trans e⟩

end WeakFiniteExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235577.main) := by
  intro H
  let R := PowerSeries (ULift.{_} (ZMod 2))
  let K := FractionRing R
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h : weak R (ModuleCat.of R (R × K)) :=
    ⟨WeakFiniteExample.family R K t, WeakFiniteExample.fam_ok ht, Or.inr ⟨LinearEquiv.refl _ _⟩⟩
  obtain ⟨S,hS,hK⟩ := ((H R (ModuleCat.of R K) (ModuleCat.of R (R × K)) (ModuleCat.of R R)
    (LinearMap.inr R R K) (LinearMap.fst R R K)
    (fun _ _ h => congrArg Prod.snd h) (fun x => ⟨(x,0),rfl⟩) Function.Exact.inr_fst).mp h).1
  have hinj : Function.Injective (fun x : K => t • x) := fun _ _ h =>
    mul_left_cancel₀ ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ht.ne_zero) (by simpa only [Algebra.smul_def] using h)
  have hn := ((hS _ hK).2.1 t ht.not_isUnit inferInstance hinj).2.1
  have hall : times R (ModuleCat.of R K) t = ⊤ := LinearMap.range_eq_top.mpr
    (WeakFiniteExample.fracSurj (K := K) ht.ne_zero)
  haveI : Subsingleton (regularQuot R (ModuleCat.of R K) t) :=
    Submodule.Quotient.subsingleton_iff.mpr hall
  exact (not_nontrivial_iff_subsingleton.mpr inferInstance) hn
