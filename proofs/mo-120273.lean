import OMAStatements.S_mo_120273
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped TensorProduct

namespace OMA.S_mo_120273

universe u

section LocalResidueHelpers

variable {k : Type u} [Field k]

lemma residue_eq_zero_iff {A : Type u} [CommRing A] [IsLocalRing A] (x : A) :
    IsLocalRing.residue A x = 0 ↔ x ∈ IsLocalRing.maximalIdeal A :=
  Ideal.Quotient.eq_zero_iff_mem

lemma residue_surjective {A : Type u} [CommRing A] [IsLocalRing A] :
    Function.Surjective (IsLocalRing.residue A) :=
  Ideal.Quotient.mk_surjective

lemma residue_ne_zero_iff_isUnit {A : Type u} [CommRing A] [IsLocalRing A] (x : A) :
    IsLocalRing.residue A x ≠ 0 ↔ IsUnit x := by
  rw [ne_eq, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

lemma exists_sub_algebraMap_mem_maximalIdeal {A : Type u} [CommRing A] [Algebra k A]
    [IsLocalRing A]
    (hA : Function.Surjective ((IsLocalRing.residue A).comp (algebraMap k A))) (x : A) :
    ∃ c : k, x - algebraMap k A c ∈ IsLocalRing.maximalIdeal A := by
  obtain ⟨c, hc⟩ := hA (IsLocalRing.residue A x)
  refine ⟨c, ?_⟩
  rw [← residue_eq_zero_iff, map_sub]
  exact sub_eq_zero.mpr hc.symm

lemma isLocalHom_of_residueSurjective {A B : Type u} [CommRing A] [Algebra k A] [IsLocalRing A]
    [CommRing B] [Algebra k B] [IsLocalRing B]
    (hB : Function.Surjective ((IsLocalRing.residue B).comp (algebraMap k B)))
    (f : A →ₐ[k] B) : IsLocalHom f.toRingHom := by
  have hsurj : Function.Surjective ((IsLocalRing.residue B).comp f.toRingHom) := by
    intro y
    obtain ⟨c, hc⟩ := hB y
    refine ⟨algebraMap k A c, ?_⟩
    simpa [RingHom.comp_apply, f.commutes] using hc
  have hmax : (RingHom.ker ((IsLocalRing.residue B).comp f.toRingHom)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hsurj
  have hker : RingHom.ker ((IsLocalRing.residue B).comp f.toRingHom) =
      IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal hmax
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hmem : a ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal a).mpr hna
  rw [← hker, RingHom.mem_ker, RingHom.comp_apply] at hmem
  exact ((residue_ne_zero_iff_isUnit (f a)).mpr ha) hmem

/-- The canonical `k`-algebra homomorphism `A →ₐ[k] k` for a local `k`-algebra with residue field `k`. -/
noncomputable def toField {A : Type u} [CommRing A] [Algebra k A] [IsLocalRing A]
    (hA : Function.Surjective ((IsLocalRing.residue A).comp (algebraMap k A))) : A →ₐ[k] k :=
  let e : k ≃+* IsLocalRing.ResidueField A :=
    RingEquiv.ofBijective ((IsLocalRing.residue A).comp (algebraMap k A))
      ⟨RingHom.injective _, hA⟩
  { toRingHom := e.symm.toRingHom.comp (IsLocalRing.residue A)
    commutes' := fun c => by
      change e.symm ((IsLocalRing.residue A).comp (algebraMap k A) c) = c
      exact e.symm_apply_apply c }

lemma ker_toField {A : Type u} [CommRing A] [Algebra k A] [IsLocalRing A]
    (hA : Function.Surjective ((IsLocalRing.residue A).comp (algebraMap k A))) :
    RingHom.ker (toField hA).toRingHom = IsLocalRing.maximalIdeal A := by
  ext x
  change (toField hA) x = 0 ↔ x ∈ IsLocalRing.maximalIdeal A
  simp only [toField, AlgHom.coe_mk, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.map_eq_zero_iff]
  exact residue_eq_zero_iff x

lemma toField_eq_of_algHom_field {A : Type u} [CommRing A] [Algebra k A] [IsLocalRing A]
    (hA : Function.Surjective ((IsLocalRing.residue A).comp (algebraMap k A)))
    (f : A →ₐ[k] k) : f = toField hA := by
  have hsurj : Function.Surjective f.toRingHom := fun c => ⟨algebraMap k A c, f.commutes c⟩
  have hker : RingHom.ker f.toRingHom = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hsurj)
  ext x
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_maximalIdeal hA x
  have hfx : f (x - algebraMap k A c) = 0 := by
    rw [← hker, RingHom.mem_ker] at hc
    exact hc
  have htx : toField hA (x - algebraMap k A c) = 0 := by
    rw [← ker_toField hA, RingHom.mem_ker] at hc
    exact hc
  rw [map_sub, f.commutes, sub_eq_zero] at hfx
  rw [map_sub, (toField hA).commutes, sub_eq_zero] at htx
  rw [hfx, htx]

lemma isLocalRing_of_algHom_field_nilpotent {B : Type u} [CommRing B] [Algebra k B]
    (ψ : B →ₐ[k] k) (hnil : ∀ x : B, ψ x = 0 → IsNilpotent x) :
    IsLocalRing B := by
  have : Nontrivial B := ⟨⟨1, 0, fun h => by
    have h1 := congrArg ψ h
    simp only [map_one, map_zero, one_ne_zero] at h1⟩⟩
  have hunit : ∀ x : B, ψ x ≠ 0 → IsUnit x := by
    intro x hx
    have hzero : ψ (algebraMap k B (ψ x)⁻¹ * x - 1) = 0 := by
      simp [ψ.commutes, inv_mul_cancel₀ hx]
    have hnu : IsUnit (1 + (algebraMap k B (ψ x)⁻¹ * x - 1)) :=
      (hnil _ hzero).isUnit_one_add
    rw [add_sub_cancel] at hnu
    exact isUnit_of_mul_isUnit_right hnu
  exact IsLocalRing.of_nonunits_add fun {x y} hx hy => by
    have hpx : ψ x = 0 := by
      by_contra h
      exact hx (hunit x h)
    have hpy : ψ y = 0 := by
      by_contra h
      exact hy (hunit y h)
    intro hxy
    have h1 : ψ (x + y) ≠ 0 := by
      obtain ⟨u, hu⟩ := hxy
      rw [← hu]
      exact (u.map ψ.toRingHom.toMonoidHom).ne_zero
    rw [map_add, hpx, hpy, add_zero] at h1
    exact h1 rfl

lemma residueSurjective_of_algHom_field_nilpotent {B : Type u} [CommRing B] [Algebra k B]
    [IsLocalRing B] (ψ : B →ₐ[k] k) :
    Function.Surjective ((IsLocalRing.residue B).comp (algebraMap k B)) := by
  intro y
  obtain ⟨b, rfl⟩ := residue_surjective y
  refine ⟨ψ b, ?_⟩
  change IsLocalRing.residue B (algebraMap k B (ψ b)) = IsLocalRing.residue B b
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
  intro hu
  have hne : ψ (algebraMap k B (ψ b) - b) ≠ 0 := by
    obtain ⟨u, hu'⟩ := hu
    rw [← hu']
    exact (u.map ψ.toRingHom.toMonoidHom).ne_zero
  rw [map_sub, ψ.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self] at hne
  exact hne rfl

end LocalResidueHelpers

section ArtinianBaseChange

variable {k : Type u} [Field k]

lemma module_finite_of_surjective_of_ker_fg {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (q : M →ₗ[k] N) (hq : Function.Surjective q)
    (hker : (LinearMap.ker q).FG) [Module.Finite k N] :
    Module.Finite k M := by
  obtain ⟨s, hs⟩ := hker
  obtain ⟨t, ht⟩ := (Module.finite_def (R := k) (M := N)).mp inferInstance
  choose u hu using fun y : N => hq y
  classical
  refine Module.finite_def.mpr ⟨s ∪ t.image u, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hqx : q x ∈ Submodule.span k (t : Set N) := ht.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_finset] at hqx
  obtain ⟨f, hf⟩ := hqx
  let x₀ : M := ∑ y ∈ t, f y • u y
  have hdiff : x - x₀ ∈ LinearMap.ker q := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [x₀, map_sum, map_smul, hu, hf]
  rw [← hs] at hdiff
  have hx₀ : x₀ ∈ Submodule.span k ((s ∪ t.image u : Finset M) : Set M) := by
    refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ (f y) ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right s (Finset.mem_image_of_mem u hy)))
  have hdiff' : x - x₀ ∈ Submodule.span k ((s ∪ t.image u : Finset M) : Set M) :=
    Submodule.span_mono (by intro z hz; simp [hz]) hdiff
  have hx_eq : x = (x - x₀) + x₀ := (sub_add_cancel x x₀).symm
  rw [hx_eq]
  exact Submodule.add_mem _ hdiff' hx₀

lemma finite_quotient_maximalIdeal_pow {S : Type u} [CommRing S] [Algebra k S]
    [IsNoetherianRing S] [IsLocalRing S]
    (hS : Function.Surjective ((IsLocalRing.residue S).comp (algebraMap k S))) (n : ℕ) :
    Module.Finite k (S ⧸ IsLocalRing.maximalIdeal S ^ (n + 1)) := by
  induction n with
  | zero =>
    rw [pow_one]
    have hsurj : Function.Surjective (algebraMap k (S ⧸ IsLocalRing.maximalIdeal S)) := hS
    exact Module.Finite.of_surjective (Algebra.linearMap k (S ⧸ IsLocalRing.maximalIdeal S)) hsurj
  | succ n ih =>
    let I : Ideal S := IsLocalRing.maximalIdeal S ^ (n + 1)
    let J : Ideal S := IsLocalRing.maximalIdeal S ^ (n + 2)
    have hle : J ≤ I := Ideal.pow_le_pow_right (Nat.le_succ _)
    let q : (S ⧸ J) →ₗ[k] (S ⧸ I) :=
      { toFun := Ideal.Quotient.factor hle
        map_add' := map_add _
        map_smul' := fun c x => by
          induction x using Quotient.inductionOn' with
          | h s =>
            change Ideal.Quotient.factor hle (Ideal.Quotient.mk J (c • s)) =
              c • Ideal.Quotient.factor hle (Ideal.Quotient.mk J s)
            rw [Ideal.Quotient.factor_mk, Algebra.smul_def, Algebra.smul_def, map_mul,
              Ideal.Quotient.factor_mk]
            rfl }
    have hq_surj : Function.Surjective q := Ideal.Quotient.factor_surjective hle
    have hI_fg : I.FG := IsNoetherian.noetherian I
    obtain ⟨t, ht⟩ := hI_fg
    classical
    have hker_fg : (LinearMap.ker q).FG := by
      refine ⟨t.image (Ideal.Quotient.mk J), ?_⟩
      apply le_antisymm
      · rw [Submodule.span_le, Finset.coe_image]
        rintro _ ⟨x, hx, rfl⟩
        change Ideal.Quotient.factor hle (Ideal.Quotient.mk J x) = 0
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
        rw [← ht]
        exact Ideal.subset_span hx
      · intro z hz
        induction z using Quotient.inductionOn' with
        | h s =>
          have hsI : s ∈ I := by
            have h0 : Ideal.Quotient.factor hle (Ideal.Quotient.mk J s) = 0 := hz
            rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
            exact h0
          rw [← ht, Submodule.mem_span_finset] at hsI
          obtain ⟨f, -, hf⟩ := hsI
          choose c hc using fun x => exists_sub_algebraMap_mem_maximalIdeal hS (f x)
          have hdiff : s - ∑ x ∈ t, c x • x ∈ J := by
            rw [← hf, ← Finset.sum_sub_distrib]
            refine Ideal.sum_mem J fun x hx => ?_
            have hsub : f x • x - c x • x = (f x - algebraMap k S (c x)) * x := by
              rw [smul_eq_mul, Algebra.smul_def, sub_mul]
            rw [hsub]
            have hxI : x ∈ I := by
              rw [← ht]
              exact Ideal.subset_span hx
            have hpow : J = IsLocalRing.maximalIdeal S * I := by
              change IsLocalRing.maximalIdeal S ^ (n + 2) =
                IsLocalRing.maximalIdeal S * IsLocalRing.maximalIdeal S ^ (n + 1)
              rw [pow_succ']
            rw [hpow]
            exact Ideal.mul_mem_mul (hc x) hxI
          have hmk : Ideal.Quotient.mk J s = ∑ x ∈ t, c x • Ideal.Quotient.mk J x := by
            rw [← sub_eq_zero]
            have hsum_eq : Ideal.Quotient.mk J s - ∑ x ∈ t, c x • Ideal.Quotient.mk J x =
                Ideal.Quotient.mk J (s - ∑ x ∈ t, c x • x) := by
              rw [map_sub, map_sum]
              congr 1
            rw [hsum_eq, Ideal.Quotient.eq_zero_iff_mem]
            exact hdiff
          change Ideal.Quotient.mk J s ∈ Submodule.span k (t.image (Ideal.Quotient.mk J) : Set (S ⧸ J))
          rw [hmk]
          refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ (c x) ?_
          exact Submodule.subset_span (Finset.mem_image_of_mem _ hx)
    have : Module.Finite k (S ⧸ I) := ih
    exact module_finite_of_surjective_of_ker_fg q hq_surj hker_fg

lemma isLocalRing_quotient_maximalIdeal_pow {S : Type u} [CommRing S] [IsLocalRing S] (n : ℕ) :
    IsLocalRing (S ⧸ IsLocalRing.maximalIdeal S ^ (n + 1)) := by
  let I : Ideal S := IsLocalRing.maximalIdeal S ^ (n + 1)
  have hIne : I ≠ ⊤ := fun htop =>
    (IsLocalRing.maximalIdeal.isMaximal S).ne_top
      (top_le_iff.mp (htop ▸ Ideal.pow_le_self (Nat.succ_ne_zero n)))
  have : Nontrivial (S ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hIne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

lemma isArtinianRing_quotient_maximalIdeal_pow {S : Type u} [CommRing S] [Algebra k S]
    [IsNoetherianRing S] [IsLocalRing S]
    (hS : Function.Surjective ((IsLocalRing.residue S).comp (algebraMap k S))) (n : ℕ) :
    IsArtinianRing (S ⧸ IsLocalRing.maximalIdeal S ^ (n + 1)) := by
  have : Module.Finite k (S ⧸ IsLocalRing.maximalIdeal S ^ (n + 1)) :=
    finite_quotient_maximalIdeal_pow hS n
  exact isArtinian_of_tower k (inferInstance : IsArtinian k (S ⧸ IsLocalRing.maximalIdeal S ^ (n + 1)))

lemma residueSurjective_quotient_maximalIdeal_pow {S : Type u} [CommRing S] [Algebra k S]
    [IsLocalRing S]
    (hS : Function.Surjective ((IsLocalRing.residue S).comp (algebraMap k S))) (n : ℕ) :
    letI : IsLocalRing (S ⧸ IsLocalRing.maximalIdeal S ^ (n + 1)) :=
      isLocalRing_quotient_maximalIdeal_pow n
    Function.Surjective ((IsLocalRing.residue (S ⧸ IsLocalRing.maximalIdeal S ^ (n + 1))).comp
      (algebraMap k (S ⧸ IsLocalRing.maximalIdeal S ^ (n + 1)))) := by
  let I : Ideal S := IsLocalRing.maximalIdeal S ^ (n + 1)
  let _ : IsLocalRing (S ⧸ I) := isLocalRing_quotient_maximalIdeal_pow n
  intro y
  obtain ⟨q, rfl⟩ := residue_surjective y
  induction q using Quotient.inductionOn' with
  | h s =>
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_maximalIdeal hS s
    refine ⟨c, ?_⟩
    change IsLocalRing.residue (S ⧸ I) (Ideal.Quotient.mk I (algebraMap k S c)) =
      IsLocalRing.residue (S ⧸ I) (Ideal.Quotient.mk I s)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
    intro hu
    have : IsLocalHom (Ideal.Quotient.mk I) :=
      IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hu' : IsUnit (algebraMap k S c - s) := isUnit_of_map_unit (Ideal.Quotient.mk I) _ hu
    have hneg : algebraMap k S c - s ∈ IsLocalRing.maximalIdeal S := by
      simpa [neg_sub] using (IsLocalRing.maximalIdeal S).neg_mem hc
    exact ((IsLocalRing.mem_maximalIdeal _).mp hneg) hu'

/-- Build `S ⧸ m^(n+1)` as an object of `Art_k` with definitionally transparent `carrier`. -/
noncomputable def artQuotient {S : Type u} [CommRing S] [Algebra k S]
    [IsNoetherianRing S] [IsLocalRing S]
    (hS : Function.Surjective ((IsLocalRing.residue S).comp (algebraMap k S))) (n : ℕ) :
    ArtLocalAlg k where
  carrier := S ⧸ IsLocalRing.maximalIdeal S ^ (n + 1)
  isLocalRing := isLocalRing_quotient_maximalIdeal_pow n
  isArtinianRing := isArtinianRing_quotient_maximalIdeal_pow hS n
  residueSurjective := residueSurjective_quotient_maximalIdeal_pow hS n

lemma artTensor_props {S R : Type u} [CommRing S] [Algebra k S] [IsLocalRing S]
    [CommRing R] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
    [IsLocalRing R] [Module.Finite S R]
    (hS : Function.Surjective ((IsLocalRing.residue S).comp (algebraMap k S)))
    (hR : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)))
    (A : ArtLocalAlg k) (ξ : S →ₐ[k] A.carrier) :
    letI : Algebra S A.carrier := ξ.toRingHom.toAlgebra
    haveI : IsScalarTower k S A.carrier :=
      IsScalarTower.of_algebraMap_eq (fun c => (ξ.commutes c).symm)
    IsArtinianRing (A.carrier ⊗[S] R) ∧
    ∃ (_ : IsLocalRing (A.carrier ⊗[S] R)),
      Function.Surjective ((IsLocalRing.residue (A.carrier ⊗[S] R)).comp
        (algebraMap k (A.carrier ⊗[S] R))) := by
  let _ : Algebra S A.carrier := ξ.toRingHom.toAlgebra
  have _ : IsScalarTower k S A.carrier :=
    IsScalarTower.of_algebraMap_eq (fun c => (ξ.commutes c).symm)
  let B := A.carrier ⊗[S] R
  have hArtB : IsArtinianRing B :=
    isArtinian_of_tower A.carrier (inferInstance : IsArtinian A.carrier B)
  let _ : Algebra S k := (toField hS).toRingHom.toAlgebra
  have _ : IsScalarTower k S k :=
    IsScalarTower.of_algebraMap_eq (fun c => ((toField hS).commutes c).symm)
  have hA_S : (toField A.residueSurjective).comp ξ = toField hS :=
    toField_eq_of_algHom_field hS _
  have hR_S : (toField hR).comp (IsScalarTower.toAlgHom k S R) = toField hS :=
    toField_eq_of_algHom_field hS _
  let fA : A.carrier →ₐ[S] k :=
    { toRingHom := (toField A.residueSurjective).toRingHom
      commutes' := fun s => by
        change (toField A.residueSurjective) (ξ s) = toField hS s
        exact AlgHom.congr_fun hA_S s }
  let fR : R →ₐ[S] k :=
    { toRingHom := (toField hR).toRingHom
      commutes' := fun s => by
        change (toField hR) (algebraMap S R s) = toField hS s
        exact AlgHom.congr_fun hR_S s }
  let ψS : B →ₐ[S] k := Algebra.TensorProduct.lift fA fR (fun _ _ => Commute.all _ _)
  let ψ : B →ₐ[k] k := ψS.restrictScalars k
  have hmA_nil : ∀ y ∈ IsLocalRing.maximalIdeal A.carrier, IsNilpotent y := by
    intro y hy
    obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A.carrier)
    have hjac : IsLocalRing.maximalIdeal A.carrier = Ideal.jacobson (⊥ : Ideal A.carrier) :=
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
    rw [hjac] at hy
    refine ⟨m, ?_⟩
    have hpow : y ^ m ∈ Ideal.jacobson (⊥ : Ideal A.carrier) ^ m := Ideal.pow_mem_pow hy m
    rw [hm] at hpow
    exact hpow
  have hmR_pow : ∀ x ∈ IsLocalRing.maximalIdeal R,
      ∃ N : ℕ, x ^ N ∈ Ideal.map (algebraMap S R) (IsLocalRing.maximalIdeal S) := by
    let J : Ideal R := Ideal.map (algebraMap S R) (IsLocalRing.maximalIdeal S)
    have hJ_le : J ≤ IsLocalRing.maximalIdeal R := by
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      have _ : IsLocalHom (algebraMap S R) :=
        isLocalHom_of_residueSurjective hR (IsScalarTower.toAlgHom k S R)
      exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
        ((IsLocalRing.mem_maximalIdeal _).mp hs) (isUnit_of_map_unit (algebraMap S R) s hu)
    have hJ_ne : J ≠ ⊤ := fun htop =>
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (htop ▸ hJ_le))
    have _ : Nontrivial (R ⧸ J) := Submodule.Quotient.nontrivial_iff.mpr hJ_ne
    have _ : IsLocalRing (R ⧸ J) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have _ : Module.Finite k (R ⧸ J) := by
      obtain ⟨t, ht⟩ := (Module.finite_def (R := S) (M := R)).mp inferInstance
      classical
      refine Module.finite_def.mpr ⟨t.image (Ideal.Quotient.mk J), ?_⟩
      rw [eq_top_iff]
      intro z _
      induction z using Quotient.inductionOn' with
      | h r =>
        have hr : r ∈ Submodule.span S (t : Set R) := ht.symm ▸ Submodule.mem_top
        rw [Submodule.mem_span_finset] at hr
        obtain ⟨f, -, hf⟩ := hr
        choose c hc using fun x => exists_sub_algebraMap_mem_maximalIdeal hS (f x)
        have hdiff : r - ∑ x ∈ t, c x • x ∈ J := by
          rw [← hf, ← Finset.sum_sub_distrib]
          refine Ideal.sum_mem J fun x _ => ?_
          have hsub : f x • x - c x • x = algebraMap S R (f x - algebraMap k S (c x)) * x := by
            rw [Algebra.smul_def, Algebra.smul_def, map_sub, sub_mul, ← IsScalarTower.algebraMap_apply]
          rw [hsub]
          exact Ideal.mul_mem_right x J (Ideal.mem_map_of_mem (algebraMap S R) (hc x))
        have hmk : Ideal.Quotient.mk J r = ∑ x ∈ t, c x • Ideal.Quotient.mk J x := by
          rw [← sub_eq_zero]
          have hsum_eq : Ideal.Quotient.mk J r - ∑ x ∈ t, c x • Ideal.Quotient.mk J x =
              Ideal.Quotient.mk J (r - ∑ x ∈ t, c x • x) := by
            rw [map_sub, map_sum]
            congr 1
          rw [hsum_eq, Ideal.Quotient.eq_zero_iff_mem]
          exact hdiff
        change Ideal.Quotient.mk J r ∈ Submodule.span k (t.image (Ideal.Quotient.mk J) : Set (R ⧸ J))
        rw [hmk]
        refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ (c x) ?_
        exact Submodule.subset_span (Finset.mem_image_of_mem _ hx)
    have _ : IsArtinianRing (R ⧸ J) :=
      isArtinian_of_tower k (inferInstance : IsArtinian k (R ⧸ J))
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R ⧸ J)
    intro x hx
    refine ⟨N, ?_⟩
    have _ : IsLocalHom (Ideal.Quotient.mk J) :=
      IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have hmem : Ideal.Quotient.mk J x ∈ IsLocalRing.maximalIdeal (R ⧸ J) := by
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      exact ((IsLocalRing.mem_maximalIdeal x).mp hx) (isUnit_of_map_unit (Ideal.Quotient.mk J) x hu)
    rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hmem
    have hpow : Ideal.Quotient.mk J x ^ N ∈ Ideal.jacobson (⊥ : Ideal (R ⧸ J)) ^ N :=
      Ideal.pow_mem_pow hmem N
    rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at hpow
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact hpow
  have hnil_left : ∀ y ∈ IsLocalRing.maximalIdeal A.carrier,
      IsNilpotent ((y ⊗ₜ[S] (1 : R)) : B) := by
    intro y hy
    obtain ⟨m, hm⟩ := hmA_nil y hy
    refine ⟨m, ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, hm, TensorProduct.zero_tmul]
  have hnil_right : ∀ x ∈ IsLocalRing.maximalIdeal R,
      IsNilpotent (((1 : A.carrier) ⊗ₜ[S] x) : B) := by
    intro x hx
    obtain ⟨N, hN⟩ := hmR_pow x hx
    have hpow_nil : ((1 : A.carrier) ⊗ₜ[S] (x ^ N) : B) ∈ nilradical B := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hN
      · rintro _ ⟨s, hs, rfl⟩
        have _ : IsLocalHom ξ.toRingHom := isLocalHom_of_residueSurjective A.residueSurjective ξ
        have hξs : ξ s ∈ IsLocalRing.maximalIdeal A.carrier := by
          rw [IsLocalRing.mem_maximalIdeal]
          intro hu
          exact ((IsLocalRing.mem_maximalIdeal s).mp hs) (isUnit_of_map_unit ξ.toRingHom s hu)
        have hteq : ((1 : A.carrier) ⊗ₜ[S] algebraMap S R s : B) = (ξ s ⊗ₜ[S] (1 : R) : B) := by
          have : algebraMap S R s = s • (1 : R) := by rw [Algebra.smul_def, mul_one]
          rw [this, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          congr 1
          change ξ s * 1 = ξ s
          rw [mul_one]
        rw [hteq]
        exact hnil_left (ξ s) hξs
      · rw [TensorProduct.tmul_zero]
        exact Ideal.zero_mem _
      · intro r₁ r₂ _ _ h₁ h₂
        rw [TensorProduct.tmul_add]
        exact Ideal.add_mem _ h₁ h₂
      · intro r₁ r₂ _ h₂
        have hmul : ((1 : A.carrier) ⊗ₜ[S] (r₁ • r₂) : B) =
            ((1 : A.carrier) ⊗ₜ[S] r₁ : B) * ((1 : A.carrier) ⊗ₜ[S] r₂ : B) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rfl
        rw [hmul]
        exact Ideal.mul_mem_left _ _ h₂
    obtain ⟨m, hm⟩ := hpow_nil
    refine ⟨N * m, ?_⟩
    rw [pow_mul, Algebra.TensorProduct.tmul_pow, one_pow]
    exact hm
  have hsub_nil : ∀ z : B, z - algebraMap k B (ψ z) ∈ nilradical B := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero, sub_self]
      exact Ideal.zero_mem _
    | tmul a r =>
      obtain ⟨ca, hca⟩ := exists_sub_algebraMap_mem_maximalIdeal A.residueSurjective a
      obtain ⟨cr, hcr⟩ := exists_sub_algebraMap_mem_maximalIdeal hR r
      have hψa : toField A.residueSurjective a = ca := by
        have h0 : toField A.residueSurjective (a - algebraMap k A.carrier ca) = 0 := by
          rw [← ker_toField A.residueSurjective, RingHom.mem_ker] at hca
          exact hca
        rw [map_sub, (toField A.residueSurjective).commutes, sub_eq_zero] at h0
        exact h0
      have hψr : toField hR r = cr := by
        have h0 : toField hR (r - algebraMap k R cr) = 0 := by
          rw [← ker_toField hR, RingHom.mem_ker] at hcr
          exact hcr
        rw [map_sub, (toField hR).commutes, sub_eq_zero] at h0
        exact h0
      have hψar : ψ (a ⊗ₜ[S] r) = ca * cr := by
        change fA a * fR r = ca * cr
        exact congrArg₂ (· * ·) hψa hψr
      rw [hψar]
      let ya := a - algebraMap k A.carrier ca
      let xr := r - algebraMap k R cr
      have ha_eq : a = algebraMap k A.carrier ca + ya := (add_sub_cancel _ _).symm
      have hr_eq : r = algebraMap k R cr + xr := (add_sub_cancel _ _).symm
      have hcr_eq : (algebraMap k B cr : B) = ((1 : A.carrier) ⊗ₜ[S] algebraMap k R cr : B) := by
        change (algebraMap k A.carrier cr ⊗ₜ[S] (1 : R) : B) = _
        rw [IsScalarTower.algebraMap_apply k S A.carrier,
          IsScalarTower.algebraMap_apply k S R]
        have hL : algebraMap S A.carrier (algebraMap k S cr) =
            (algebraMap k S cr) • (1 : A.carrier) := by rw [Algebra.smul_def, mul_one]
        have hR' : algebraMap S R (algebraMap k S cr) =
            (algebraMap k S cr) • (1 : R) := by rw [Algebra.smul_def, mul_one]
        rw [hL, hR', TensorProduct.smul_tmul]
      have hexpand : (a ⊗ₜ[S] r : B) - algebraMap k B (ca * cr) =
          (algebraMap k B ca) * ((1 : A.carrier) ⊗ₜ[S] xr) +
          (ya ⊗ₜ[S] (1 : R)) * (algebraMap k B cr) +
          (ya ⊗ₜ[S] (1 : R)) * ((1 : A.carrier) ⊗ₜ[S] xr) := by
        have h1 : (algebraMap k B ca) * ((1 : A.carrier) ⊗ₜ[S] xr) =
            (algebraMap k A.carrier ca ⊗ₜ[S] xr : B) := by
          change (algebraMap k A.carrier ca ⊗ₜ[S] (1 : R) : B) * ((1 : A.carrier) ⊗ₜ[S] xr) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have h2 : (ya ⊗ₜ[S] (1 : R) : B) * (algebraMap k B cr) =
            (ya ⊗ₜ[S] algebraMap k R cr : B) := by
          rw [hcr_eq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have h3 : (ya ⊗ₜ[S] (1 : R) : B) * ((1 : A.carrier) ⊗ₜ[S] xr) = (ya ⊗ₜ[S] xr : B) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have h4 : (algebraMap k B (ca * cr) : B) =
            (algebraMap k A.carrier ca ⊗ₜ[S] algebraMap k R cr : B) := by
          rw [map_mul, hcr_eq]
          change (algebraMap k A.carrier ca ⊗ₜ[S] (1 : R) : B) *
            ((1 : A.carrier) ⊗ₜ[S] algebraMap k R cr) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [h1, h2, h3, h4]
        conv_lhs => rw [ha_eq, hr_eq]
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
        abel
      rw [hexpand]
      exact Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (hnil_right xr hcr))
        (Ideal.mul_mem_right _ _ (hnil_left ya hca)))
        (Ideal.mul_mem_right _ _ (hnil_left ya hca))
    | add x y hx hy =>
      have h : (x + y) - algebraMap k B (ψ (x + y)) =
          (x - algebraMap k B (ψ x)) + (y - algebraMap k B (ψ y)) := by
        rw [map_add, map_add]; abel
      rw [h]
      exact Ideal.add_mem _ hx hy
  have hloc : IsLocalRing B := isLocalRing_of_algHom_field_nilpotent ψ fun z hz => by
    have h := hsub_nil z
    rw [hz, map_zero, sub_zero] at h
    exact h
  exact ⟨hArtB, hloc, residueSurjective_of_algHom_field_nilpotent ψ⟩

/-- For any `A ∈ Art_k` and `ξ : S →ₐ[k] A`, the base change `A ⊗[S] R` as an `ArtLocalAlg k`
with definitionally transparent `carrier = A.carrier ⊗[S] R`. -/
noncomputable def artTensor {S R : Type u} [CommRing S] [Algebra k S] [IsLocalRing S]
    [CommRing R] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
    [IsLocalRing R] [Module.Finite S R]
    (hS : Function.Surjective ((IsLocalRing.residue S).comp (algebraMap k S)))
    (hR : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)))
    (A : ArtLocalAlg k) (ξ : S →ₐ[k] A.carrier)
    [Algebra S A.carrier] [IsScalarTower k S A.carrier]
    (hξ : algebraMap S A.carrier = ξ.toRingHom) :
    ArtLocalAlg k :=
  have hAlgEq : (inferInstance : Algebra S A.carrier) = ξ.toRingHom.toAlgebra :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun hξ)
  have hprops : IsArtinianRing (A.carrier ⊗[S] R) ∧
      ∃ (_ : IsLocalRing (A.carrier ⊗[S] R)),
        Function.Surjective ((IsLocalRing.residue (A.carrier ⊗[S] R)).comp
          (algebraMap k (A.carrier ⊗[S] R))) := by
    cases hAlgEq
    exact artTensor_props hS hR A ξ
  { carrier := A.carrier ⊗[S] R
    isLocalRing := hprops.2.choose
    isArtinianRing := hprops.1
    residueSurjective := hprops.2.choose_spec }

end ArtinianBaseChange

section InfinitesimalFlatness

variable {k : Type u} [Field k]

/-- Over a local ring `A`, a surjective linear map `π : (Fin r → A) →ₗ[A] N` onto a flat `A`-module
that is injective modulo `m_A` is injective. -/
lemma injective_of_flat_of_mod_maximalIdeal {A : Type u} [CommRing A] [IsLocalRing A]
    {N : Type u} [AddCommGroup N] [Module A N] [Module.Flat A N]
    {V : Type u} [AddCommGroup V] [Module A V]
    {r : ℕ} (π : (Fin r → A) →ₗ[A] N) (hsurj : Function.Surjective π)
    (q : N →ₗ[A] V)
    (hind : ∀ c : Fin r → A, q (π c) = 0 → ∀ i, c i ∈ IsLocalRing.maximalIdeal A) :
    Function.Injective π := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨m, a, y, hfac, hav⟩ := Module.Flat.exists_factorization_of_apply_eq_zero_of_free hv
  choose w hw using fun j : Fin m => hsurj (y (Finsupp.single j 1))
  let c : (Fin m →₀ A) →ₗ[A] (Fin r → A) := Finsupp.linearCombination A w
  have hπc : π.comp c = y := by
    apply Finsupp.lhom_ext'
    intro j
    apply LinearMap.ext_ring
    simp [c, hw]
  let d : (Fin r → A) →ₗ[A] (Fin r → A) := c.comp a
  have hπd : π.comp d = π := by
    rw [show d = c.comp a from rfl, ← LinearMap.comp_assoc, hπc, ← hfac]
  have hdv : d v = 0 := by
    change c (a v) = 0
    rw [hav, map_zero]
  let M : Matrix (Fin r) (Fin r) A := LinearMap.toMatrix' d
  have hM_mod : ∀ i j : Fin r,
      IsLocalRing.residue A (M i j) = (1 : Matrix (Fin r) (Fin r) (IsLocalRing.ResidueField A)) i j := by
    intro i j
    let ej : Fin r → A := Pi.single j 1
    have hdiff : π (d ej - ej) = 0 := by
      rw [map_sub]
      have h1 : π (d ej) = π ej := LinearMap.congr_fun hπd ej
      rw [h1, sub_self]
    have hmem : (d ej - ej) i ∈ IsLocalRing.maximalIdeal A :=
      hind (d ej - ej) (by rw [hdiff, map_zero]) i
    rw [Pi.sub_apply, ← residue_eq_zero_iff, map_sub, sub_eq_zero] at hmem
    have hMij : M i j = d ej i := rfl
    rw [hMij, hmem]
    by_cases hij : i = j
    · subst hij
      simp [ej, Matrix.one_apply_eq]
    · simp [ej, Pi.single_eq_of_ne hij, Matrix.one_apply_ne hij]
  have hdet_unit : IsUnit M.det := by
    rw [← residue_ne_zero_iff_isUnit]
    have hmap : (IsLocalRing.residue A).mapMatrix M = 1 := by
      ext i j
      exact hM_mod i j
    rw [RingHom.map_det, hmap, Matrix.det_one]
    exact one_ne_zero
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet_unit
  obtain ⟨U, hU⟩ := hM_unit
  have hMv : M.mulVec v = 0 := by
    rw [LinearMap.toMatrix'_mulVec]
    exact hdv
  have h1 : (↑U⁻¹ : Matrix (Fin r) (Fin r) A).mulVec (M.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, ← hU, Units.inv_mul, Matrix.one_mulVec]
  rw [hMv, Matrix.mulVec_zero] at h1
  exact h1.symm

/-- Infinitesimal criterion of flatness for a finite module over a Noetherian local `k`-algebra
with residue field `k`: if `(S ⧸ m^(n+1)) ⊗[S] R` is flat over `S ⧸ m^(n+1)` for every `n`,
then `R` is flat over `S`. -/
lemma flat_of_tensor_quotient_pow_flat {S R : Type u}
    [CommRing S] [Algebra k S] [IsNoetherianRing S] [IsLocalRing S]
    [CommRing R] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
    [Module.Finite S R]
    (hS : Function.Surjective ((IsLocalRing.residue S).comp (algebraMap k S)))
    (hflat : ∀ n : ℕ,
      let A := S ⧸ IsLocalRing.maximalIdeal S ^ (n + 1)
      Module.Flat A (A ⊗[S] R)) :
    Module.Flat S R := by
  let m : Ideal S := IsLocalRing.maximalIdeal S
  let V := R ⧸ (m • (⊤ : Submodule S R))
  have _ : Module.Finite k V := by
    obtain ⟨t, ht⟩ := (Module.finite_def (R := S) (M := R)).mp inferInstance
    classical
    refine Module.finite_def.mpr ⟨t.image (Submodule.mkQ (m • (⊤ : Submodule S R))), ?_⟩
    rw [eq_top_iff]
    intro z _
    induction z using Quotient.inductionOn' with
    | h r =>
      have hr : r ∈ Submodule.span S (t : Set R) := ht.symm ▸ Submodule.mem_top
      rw [Submodule.mem_span_finset] at hr
      obtain ⟨f, -, hf⟩ := hr
      choose c hc using fun x => exists_sub_algebraMap_mem_maximalIdeal hS (f x)
      have hdiff : r - ∑ x ∈ t, c x • x ∈ m • (⊤ : Submodule S R) := by
        rw [← hf, ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ fun x _ => ?_
        have hsub : f x • x - c x • x = (f x - algebraMap k S (c x)) • x := by
          rw [sub_smul, algebraMap_smul]
        rw [hsub]
        exact Submodule.smul_mem_smul (hc x) Submodule.mem_top
      have hmk : Submodule.mkQ (m • (⊤ : Submodule S R)) r =
          ∑ x ∈ t, c x • Submodule.mkQ (m • (⊤ : Submodule S R)) x := by
        rw [← sub_eq_zero]
        have hsub' : Submodule.mkQ (m • (⊤ : Submodule S R)) r -
            ∑ x ∈ t, c x • Submodule.mkQ (m • (⊤ : Submodule S R)) x =
            Submodule.mkQ (m • (⊤ : Submodule S R)) (r - ∑ x ∈ t, c x • x) := by
          rw [map_sub, map_sum]
          congr 1
        rw [hsub', Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hdiff
      change Submodule.mkQ (m • (⊤ : Submodule S R)) r ∈
        Submodule.span k (t.image (Submodule.mkQ (m • (⊤ : Submodule S R))) : Set V)
      rw [hmk]
      refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ (c x) ?_
      exact Submodule.subset_span (Finset.mem_image_of_mem _ hx)
  let b := Module.Free.chooseBasis k V
  let r : ℕ := Fintype.card (Module.Free.ChooseBasisIndex k V)
  let eIdx : Module.Free.ChooseBasisIndex k V ≃ Fin r := Fintype.equivFin _
  let bFin : Module.Basis (Fin r) k V := b.reindex eIdx
  choose e he using fun i : Fin r => Submodule.mkQ_surjective (m • (⊤ : Submodule S R)) (bFin i)
  let π : (Fin r → S) →ₗ[S] R :=
    { toFun := fun v => ∑ i : Fin r, v i • e i
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hπ_surj : Function.Surjective π := by
    have hcomp_surj : Function.Surjective ((Submodule.mkQ (m • (⊤ : Submodule S R))).comp π) := by
      intro z
      refine ⟨fun i => algebraMap k S (bFin.repr z i), ?_⟩
      change Submodule.mkQ (m • (⊤ : Submodule S R)) (∑ i : Fin r, algebraMap k S (bFin.repr z i) • e i) = z
      rw [map_sum]
      conv_rhs => rw [← bFin.sum_repr z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, he i, algebraMap_smul]
    exact LinearMap.surjective_of_surjective_comp_mkQ π m
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge hcomp_surj
  have hπ_ker : ∀ v : Fin r → S, π v = 0 → ∀ n : ℕ, ∀ i : Fin r, v i ∈ m ^ (n + 1) := by
    intro v hv n
    let A := S ⧸ m ^ (n + 1)
    have _ : IsLocalRing A := isLocalRing_quotient_maximalIdeal_pow n
    have _ : Module.Flat A (A ⊗[S] R) := hflat n
    let πn : (Fin r → A) →ₗ[A] (A ⊗[S] R) :=
      { toFun := fun a => ∑ i : Fin r, a i ⊗ₜ[S] e i
        map_add' := fun a₁ a₂ => by
          simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, RingHom.id_apply,
            TensorProduct.smul_tmul'] }
    have hπn_surj : Function.Surjective πn := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | tmul a x =>
        obtain ⟨u, rfl⟩ := hπ_surj x
        refine ⟨fun i => a * Ideal.Quotient.mk (m ^ (n + 1)) (u i), ?_⟩
        change ∑ i : Fin r, (a * Ideal.Quotient.mk (m ^ (n + 1)) (u i)) ⊗ₜ[S] e i =
          a ⊗ₜ[S] ∑ i : Fin r, u i • e i
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.smul_tmul]
        congr 1
        rw [mul_comm, Algebra.smul_def]
        rfl
      | add z₁ z₂ h₁ h₂ =>
        obtain ⟨a₁, rfl⟩ := h₁
        obtain ⟨a₂, rfl⟩ := h₂
        exact ⟨a₁ + a₂, map_add _ _ _⟩
    have hann : ∀ s ∈ m ^ (n + 1), ∀ z : V, s • z = 0 := by
      intro s hs z
      induction z using Quotient.inductionOn' with
      | h x =>
        change Submodule.mkQ (m • (⊤ : Submodule S R)) (s • x) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul (Ideal.pow_le_self (Nat.succ_ne_zero n) hs) Submodule.mem_top
    let smulAV : SMul A V :=
      ⟨fun a z => Quotient.liftOn' a (fun s => s • z) fun s₁ s₂ h => by
        have hmem : s₁ - s₂ ∈ m ^ (n + 1) := (Submodule.quotientRel_def (m ^ (n + 1))).mp h
        rw [← sub_eq_zero, ← sub_smul]
        exact hann (s₁ - s₂) hmem z⟩
    let _ : Module A V :=
      { smul := smulAV.smul
        one_smul := fun z => one_smul S z
        mul_smul := fun a b z => by
          induction a using Quotient.inductionOn' with
          | h s₁ =>
            induction b using Quotient.inductionOn' with
            | h s₂ => exact mul_smul s₁ s₂ z
        smul_zero := fun a => by
          induction a using Quotient.inductionOn' with
          | h s => exact smul_zero s
        smul_add := fun a z₁ z₂ => by
          induction a using Quotient.inductionOn' with
          | h s => exact smul_add s z₁ z₂
        add_smul := fun a b z => by
          induction a using Quotient.inductionOn' with
          | h s₁ =>
            induction b using Quotient.inductionOn' with
            | h s₂ => exact add_smul s₁ s₂ z
        zero_smul := fun z => zero_smul S z }
    have _ : IsScalarTower S A V :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let qS : (A ⊗[S] R) →ₗ[S] V :=
      TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun x => a • Submodule.mkQ (m • (⊤ : Submodule S R)) x
              map_add' := fun x₁ x₂ => by rw [map_add, smul_add]
              map_smul' := fun s x => by
                rw [map_smul, smul_comm, RingHom.id_apply] }
          map_add' := fun a₁ a₂ => by ext x; exact add_smul a₁ a₂ _
          map_smul' := fun s a => by
            ext x
            change (s • a) • Submodule.mkQ (m • (⊤ : Submodule S R)) x =
              s • (a • Submodule.mkQ (m • (⊤ : Submodule S R)) x)
            rw [smul_assoc] }
    let q : (A ⊗[S] R) →ₗ[A] V :=
      { toFun := qS
        map_add' := qS.map_add
        map_smul' := fun a z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul a' x =>
            change (a * a') • Submodule.mkQ (m • (⊤ : Submodule S R)) x =
              a • (a' • Submodule.mkQ (m • (⊤ : Submodule S R)) x)
            rw [mul_smul]
          | add z₁ z₂ h₁ h₂ =>
            rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
    have hind : ∀ a : Fin r → A, q (πn a) = 0 → ∀ i, a i ∈ IsLocalRing.maximalIdeal A := by
      intro a ha i
      choose s hs using fun j => Ideal.Quotient.mk_surjective (I := m ^ (n + 1)) (a j)
      choose c hc using fun j => exists_sub_algebraMap_mem_maximalIdeal hS (s j)
      have hq_eq : q (πn a) = ∑ j : Fin r, c j • bFin j := by
        change qS (∑ j : Fin r, a j ⊗ₜ[S] e j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change a j • Submodule.mkQ (m • (⊤ : Submodule S R)) (e j) = c j • bFin j
        rw [he j, ← hs j]
        change s j • bFin j = c j • bFin j
        rw [← sub_eq_zero, ← algebraMap_smul S (c j) (bFin j), ← sub_smul, ← he j]
        change Submodule.mkQ (m • (⊤ : Submodule S R)) ((s j - algebraMap k S (c j)) • e j) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul (hc j) Submodule.mem_top
      rw [hq_eq] at ha
      have hc0 : c i = 0 := Fintype.linearIndependent_iff.mp bFin.linearIndependent c ha i
      have hsi : s i ∈ m := by
        have h := hc i
        rw [hc0, map_zero, sub_zero] at h
        exact h
      rw [← hs i, IsLocalRing.mem_maximalIdeal]
      intro hu
      have _ : IsLocalHom (Ideal.Quotient.mk (m ^ (n + 1))) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      exact ((IsLocalRing.mem_maximalIdeal (s i)).mp hsi)
        (isUnit_of_map_unit (Ideal.Quotient.mk (m ^ (n + 1))) (s i) hu)
    have hπn_inj : Function.Injective πn :=
      injective_of_flat_of_mod_maximalIdeal πn hπn_surj q hind
    have hzero : πn (fun i => Ideal.Quotient.mk (m ^ (n + 1)) (v i)) = 0 := by
      change ∑ i : Fin r, Ideal.Quotient.mk (m ^ (n + 1)) (v i) ⊗ₜ[S] e i = 0
      have hsum : ∑ i : Fin r, Ideal.Quotient.mk (m ^ (n + 1)) (v i) ⊗ₜ[S] e i =
          (1 : A) ⊗ₜ[S] (∑ i : Fin r, v i • e i) := by
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.smul_tmul]
        congr 1
        change Ideal.Quotient.mk (m ^ (n + 1)) (v i) = v i • (1 : A)
        rw [Algebra.smul_def, mul_one]
        rfl
      rw [hsum]
      change (1 : A) ⊗ₜ[S] (π v) = 0
      rw [hv, TensorProduct.tmul_zero]
    have hvi0 : (fun i => Ideal.Quotient.mk (m ^ (n + 1)) (v i)) = 0 :=
      hπn_inj (hzero.trans (map_zero πn).symm)
    intro i
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hvi0 i)
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext i
    have hmem : v i ∈ (⨅ n : ℕ, m ^ n • (⊤ : Submodule S S)) := by
      rw [Submodule.mem_iInf]
      intro n
      cases n with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top, Ideal.smul_eq_mul, Ideal.top_mul]
        exact Submodule.mem_top
      | succ n =>
        rw [Ideal.smul_eq_mul, Ideal.mul_top]
        exact hπ_ker v hv n i
    have hbot : (⨅ n : ℕ, m ^ n • (⊤ : Submodule S S)) = ⊥ :=
      Ideal.iInf_pow_smul_eq_bot_of_le_jacobson m
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  let eEquiv : (Fin r → S) ≃ₗ[S] R := LinearEquiv.ofBijective π ⟨hπ_inj, hπ_surj⟩
  exact Module.Flat.of_linearEquiv eEquiv.symm

end InfinitesimalFlatness

section MainProof

theorem main_proof :
    ∀ {k : Type u} [Field k] {S R : Type u}
      [CommRing S] [Algebra k S] [IsNoetherianRing S] [IsLocalRing S]
      [CommRing R] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
      [IsLocalRing R] [IsLocalHom (algebraMap S R)] [Module.Finite S R],
      Function.Surjective ((IsLocalRing.residue S).comp (algebraMap k S)) →
      Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)) →
      (Module.Flat S R ↔ HasFiniteFlatArtinianFibers (IsScalarTower.toAlgHom k S R)) := by
  intro k _ S R _ _ _ _ _ _ _ _ _ _ _ hS hR
  let φ : S →ₐ[k] R := IsScalarTower.toAlgHom k S R
  constructor
  · intro hFlat A ξ
    let _ : Algebra S A.carrier := ξ.toRingHom.toAlgebra
    have _ : IsScalarTower k S A.carrier :=
      IsScalarTower.of_algebraMap_eq (fun c => (ξ.commutes c).symm)
    let B : ArtLocalAlg k := artTensor hS hR A ξ rfl
    let ι : A.carrier →ₐ[k] B.carrier :=
      (Algebra.TensorProduct.includeLeft (R := S) (S := A.carrier) (A := A.carrier) (B := R)).restrictScalars k
    have hsmul_eq : ∀ (a : A.carrier) (z : A.carrier ⊗[S] R),
        ι.toRingHom.toAlgebra.toModule.smul a z = a • z := fun a z => by
      change (a ⊗ₜ[S] (1 : R)) * z = a • z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a' r =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
      | add x y hx hy =>
        rw [mul_add, smul_add, hx, hy]
    refine ⟨B, ι, ?_, ?_, ?_⟩
    · let _ : Algebra A.carrier B.carrier := ι.toRingHom.toAlgebra
      let eId : (A.carrier ⊗[S] R) ≃ₗ[A.carrier] B.carrier :=
        { toFun := id
          invFun := id
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun a z => (hsmul_eq a z).symm }
      exact Module.Finite.equiv eId
    · let _ : Algebra A.carrier B.carrier := ι.toRingHom.toAlgebra
      let eId : (A.carrier ⊗[S] R) ≃ₗ[A.carrier] B.carrier :=
        { toFun := id
          invFun := id
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun a z => (hsmul_eq a z).symm }
      have _ : Module.Flat A.carrier (A.carrier ⊗[S] R) :=
        Module.Flat.baseChange S A.carrier R
      exact Module.Flat.of_linearEquiv eId.symm
    · let jR : R →ₐ[k] B.carrier :=
        (Algebra.TensorProduct.includeRight (R := S) (A := A.carrier) (B := R)).restrictScalars k
      have hjR_comp : jR.comp φ = ι.comp ξ := by
        ext s
        change (1 : A.carrier) ⊗ₜ[S] algebraMap S R s = ξ s ⊗ₜ[S] (1 : R)
        have h1 : algebraMap S R s = s • (1 : R) := by rw [Algebra.smul_def, mul_one]
        rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1
        change ξ s * 1 = ξ s
        rw [mul_one]
      let αInv : ∀ (C : ArtLocalAlg k) (g : A.carrier →ₐ[k] C.carrier),
          Fiber k φ ξ C g → { f : B.carrier →ₐ[k] C.carrier // f.comp ι = g } := fun C g η =>
        let _ : Algebra S C.carrier := (g.comp ξ).toRingHom.toAlgebra
        have _ : IsScalarTower k S C.carrier :=
          IsScalarTower.of_algebraMap_eq (fun c => ((g.comp ξ).commutes c).symm)
        let gS : A.carrier →ₐ[S] C.carrier :=
          { toRingHom := g.toRingHom
            commutes' := fun _ => rfl }
        let ηS : R →ₐ[S] C.carrier :=
          { toRingHom := η.1.toRingHom
            commutes' := fun s => AlgHom.congr_fun η.2 s }
        let lS : (A.carrier ⊗[S] R) →ₐ[S] C.carrier :=
          Algebra.TensorProduct.lift gS ηS (fun _ _ => Commute.all _ _)
        ⟨lS.restrictScalars k, by
          ext a
          change lS (a ⊗ₜ[S] (1 : R)) = g a
          simp [lS, gS]⟩
      have hαInv_tmul : ∀ (C : ArtLocalAlg k) (g : A.carrier →ₐ[k] C.carrier)
          (η : Fiber k φ ξ C g) (a : A.carrier) (r : R),
          (αInv C g η).1 (a ⊗ₜ[S] r) = g a * η.1 r := fun _ _ _ _ _ => rfl
      let αTo : ∀ (C : ArtLocalAlg k) (g : A.carrier →ₐ[k] C.carrier),
          { f : B.carrier →ₐ[k] C.carrier // f.comp ι = g } → Fiber k φ ξ C g := fun C g f =>
        ⟨f.1.comp jR, by
          change (f.1.comp jR).comp φ = g.comp ξ
          rw [AlgHom.comp_assoc, hjR_comp, ← AlgHom.comp_assoc, f.2]⟩
      let α : ∀ (C : ArtLocalAlg k) (g : A.carrier →ₐ[k] C.carrier),
          { f : B.carrier →ₐ[k] C.carrier // f.comp ι = g } ≃ Fiber k φ ξ C g := fun C g =>
        { toFun := αTo C g
          invFun := αInv C g
          left_inv := fun f => by
            apply Subtype.ext
            let hL : B.carrier →ₐ[k] C.carrier := (αInv C g (αTo C g f)).1
            change hL = f.1
            ext z
            induction z using TensorProduct.induction_on with
            | zero => exact (map_zero hL).trans (map_zero f.1).symm
            | tmul a r =>
              have hL_tmul : hL (a ⊗ₜ[S] r) = g a * f.1 (jR r) := hαInv_tmul C g (αTo C g f) a r
              have hmul : (a ⊗ₜ[S] r : A.carrier ⊗[S] R) = ι a * jR r := by
                change a ⊗ₜ[S] r = (a ⊗ₜ[S] (1 : R)) * ((1 : A.carrier) ⊗ₜ[S] r)
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
              change hL (a ⊗ₜ[S] r) = f.1 (a ⊗ₜ[S] r)
              rw [hL_tmul, hmul, map_mul, show f.1 (ι a) = g a from AlgHom.congr_fun f.2 a]
            | add x y hx hy =>
              exact ((map_add hL x y).trans (congrArg₂ (· + ·) hx hy)).trans (map_add f.1 x y).symm
          right_inv := fun η => by
            apply Subtype.ext
            ext r
            change (αInv C g η).1 ((1 : A.carrier) ⊗ₜ[S] r) = η.1 r
            rw [hαInv_tmul, map_one, one_mul] }
      refine ⟨α, fun C D g h f => ?_⟩
      change (h.comp f.1).comp jR = h.comp (f.1.comp jR)
      exact AlgHom.comp_assoc h f.1 jR
  · intro hFib
    refine flat_of_tensor_quotient_pow_flat hS fun n => ?_
    let A : ArtLocalAlg k := artQuotient hS n
    let ξ : S →ₐ[k] A.carrier := Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal S ^ (n + 1))
    obtain ⟨B, ι, _, hFlatB, α, hnat⟩ := hFib A ξ
    let _ : Algebra S A.carrier := Ideal.Quotient.algebra S
    have _ : IsScalarTower k S A.carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hξ : algebraMap S A.carrier = ξ.toRingHom := rfl
    let B₀ : ArtLocalAlg k := artTensor hS hR A ξ hξ
    let ι₀ : A.carrier →ₐ[k] B₀.carrier :=
      (Algebra.TensorProduct.includeLeft (R := S) (S := A.carrier) (A := A.carrier) (B := R)).restrictScalars k
    let jR : R →ₐ[k] B₀.carrier :=
      (Algebra.TensorProduct.includeRight (R := S) (A := A.carrier) (B := R)).restrictScalars k
    have hjR_comp : jR.comp φ = ι₀.comp ξ := by
      ext s
      change (1 : A.carrier) ⊗ₜ[S] algebraMap S R s = ξ s ⊗ₜ[S] (1 : R)
      have h1 : algebraMap S R s = s • (1 : R) := by rw [Algebra.smul_def, mul_one]
      rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      change ξ s * 1 = ξ s
      rw [mul_one]
    let uSub : { f : B.carrier →ₐ[k] B₀.carrier // f.comp ι = ι₀ } :=
      (α B₀ ι₀).symm ⟨jR, hjR_comp⟩
    let u : B.carrier →ₐ[k] B₀.carrier := uSub.1
    have hu_comp : u.comp ι = ι₀ := uSub.2
    have hαu : (α B₀ ι₀ uSub).1 = jR :=
      congrArg Subtype.val ((α B₀ ι₀).apply_symm_apply ⟨jR, hjR_comp⟩)
    let idSub : { f : B.carrier →ₐ[k] B.carrier // f.comp ι = ι } :=
      ⟨AlgHom.id k B.carrier, AlgHom.id_comp ι⟩
    let ηB : Fiber k φ ξ B ι := α B ι idSub
    let _ : Algebra S B.carrier := (ι.comp ξ).toRingHom.toAlgebra
    have _ : IsScalarTower k S B.carrier :=
      IsScalarTower.of_algebraMap_eq (fun c => ((ι.comp ξ).commutes c).symm)
    let ιS : A.carrier →ₐ[S] B.carrier :=
      { toRingHom := ι.toRingHom
        commutes' := fun _ => rfl }
    let ηBS : R →ₐ[S] B.carrier :=
      { toRingHom := ηB.1.toRingHom
        commutes' := fun s => AlgHom.congr_fun ηB.2 s }
    let v : B₀.carrier →ₐ[k] B.carrier :=
      (Algebra.TensorProduct.lift ιS ηBS (fun _ _ => Commute.all _ _)).restrictScalars k
    have hv_comp : v.comp ι₀ = ι := by
      ext a
      change Algebra.TensorProduct.lift ιS ηBS (fun _ _ => Commute.all _ _) (a ⊗ₜ[S] (1 : R)) = ι a
      simp [ιS]
    have hv_jR : v.comp jR = ηB.1 := by
      ext r
      change Algebra.TensorProduct.lift ιS ηBS (fun _ _ => Commute.all _ _) ((1 : A.carrier) ⊗ₜ[S] r) = ηB.1 r
      simp [ηBS]
    have hnat_eq : ∀ {C D : ArtLocalAlg k} {g₁ : A.carrier →ₐ[k] C.carrier}
        {g₂ : A.carrier →ₐ[k] D.carrier} (h : C.carrier →ₐ[k] D.carrier)
        (hg : h.comp g₁ = g₂)
        (f : { f : B.carrier →ₐ[k] C.carrier // f.comp ι = g₁ }),
        (α D g₂ ⟨h.comp f.1, by rw [AlgHom.comp_assoc, f.2, hg]⟩).1 = h.comp (α C g₁ f).1 := by
      intro C D g₁ g₂ h hg f
      subst hg
      exact hnat C D g₁ h f
    have hvu : v.comp u = AlgHom.id k B.carrier := by
      have hvu_comp : (v.comp u).comp ι = ι := by
        rw [AlgHom.comp_assoc, hu_comp, hv_comp]
      have hα_vu : α B ι ⟨v.comp u, hvu_comp⟩ = α B ι idSub := by
        apply Subtype.ext
        change (α B ι ⟨v.comp uSub.1, hvu_comp⟩).1 = ηB.1
        rw [hnat_eq v hv_comp uSub, hαu, hv_jR]
      exact congrArg Subtype.val ((α B ι).injective hα_vu)
    have huv : u.comp v = AlgHom.id k B₀.carrier := by
      have huη : u.comp ηB.1 = jR := by
        have h2 := hnat_eq u hu_comp idSub
        have hsub : (⟨u.comp idSub.1, by rw [AlgHom.comp_assoc, idSub.2, hu_comp]⟩ :
            { f : B.carrier →ₐ[k] B₀.carrier // f.comp ι = ι₀ }) = uSub := by
          apply Subtype.ext
          exact AlgHom.comp_id u
        rw [hsub, hαu] at h2
        exact h2.symm
      ext z
      induction z using TensorProduct.induction_on with
      | zero => exact (map_zero (u.comp v)).trans (map_zero (AlgHom.id k B₀.carrier)).symm
      | tmul a r =>
        have hmul : (a ⊗ₜ[S] r : A.carrier ⊗[S] R) = ι₀ a * jR r := by
          change a ⊗ₜ[S] r = (a ⊗ₜ[S] (1 : R)) * ((1 : A.carrier) ⊗ₜ[S] r)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        change (u.comp v) (a ⊗ₜ[S] r) = a ⊗ₜ[S] r
        rw [hmul, map_mul, AlgHom.comp_apply, AlgHom.comp_apply]
        have h1 : u (v (ι₀ a)) = ι₀ a := by
          have := AlgHom.congr_fun hv_comp a
          rw [AlgHom.comp_apply] at this
          rw [this]
          exact AlgHom.congr_fun hu_comp a
        have h2 : u (v (jR r)) = jR r := by
          have := AlgHom.congr_fun hv_jR r
          rw [AlgHom.comp_apply] at this
          rw [this]
          exact AlgHom.congr_fun huη r
        rw [h1, h2]
      | add x y hx hy =>
        exact ((map_add (u.comp v) x y).trans (congrArg₂ (· + ·) hx hy)).trans
          (map_add (AlgHom.id k B₀.carrier) x y).symm
    let _ : Algebra A.carrier B.carrier := ι.toRingHom.toAlgebra
    let e : B.carrier ≃ₗ[A.carrier] (A.carrier ⊗[S] R) :=
      { toFun := u
        invFun := v
        left_inv := fun b => AlgHom.congr_fun hvu b
        right_inv := fun b₀ => AlgHom.congr_fun huv b₀
        map_add' := map_add u
        map_smul' := fun a b => by
          let z : A.carrier ⊗[S] R := u b
          change u (ι a * b) = a • z
          rw [map_mul, show u (ι a) = ι₀ a from AlgHom.congr_fun hu_comp a]
          change (a ⊗ₜ[S] (1 : R)) * z = a • z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul a' r =>
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
          | add x y hx hy =>
            rw [mul_add, smul_add, hx, hy] }
    have _ : Module.Flat A.carrier B.carrier := hFlatB
    exact Module.Flat.of_linearEquiv (R := A.carrier) (M := B.carrier) (N := A.carrier ⊗[S] R) e.symm

end MainProof

end OMA.S_mo_120273

theorem OMA.solution : type_of% @OMA.S_mo_120273.main := @OMA.S_mo_120273.main_proof
