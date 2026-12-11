import OMAStatements.S_mo_483478
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite

open OMA.S_mo_483478
open MonoidAlgebra

namespace OMA.P_mo_483478

variable {R G : Type} [CommRing R] [Group G] [Fintype G]

lemma norm_coeff (g : G) : (normElement R G).coeff g = 1 := by
  classical
  simp [normElement, MonoidAlgebra.coeff_sum, Finsupp.sum_apply, coeff_single_apply]

lemma single_norm (g : G) : single g (1 : R) * normElement R G = normElement R G := by
  ext h
  simp [norm_coeff]

lemma norm_single (r : R) : normElement R G * single (1 : G) r = r • normElement R G := by
  ext h
  simp [norm_coeff]

lemma reg (x : MonoidAlgebra R G) (hx : ∀ g : G, single g (1 : R) * x = x) :
    normElement R G * single 1 (x.coeff 1) = x := by
  ext h
  have hh := congrArg (fun a : MonoidAlgebra R G => a.coeff h) (hx h)
  simp at hh
  rw [norm_single]
  simpa [norm_coeff] using hh

lemma trivial_of_norm {M : Type} [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    (h : ∀ x : M, (∀ g : G, single g (1 : R) • x = x) → ∃ y : M, normElement R G • y = x) :
    Subsingleton (tateZero R G M) := by
  change Subsingleton (invariants R G M ⧸ _)
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  have hz (z : invariants R G M) :
      (z : invariants R G M ⧸ (normRange R G M).comap (invariants R G M).subtype) = 0 :=
    (QuotientAddGroup.eq_zero_iff z).2 (h z.1 z.2)
  rw [hz, hz]

lemma proj {P : Type} [AddCommGroup P] [Module (MonoidAlgebra R G) P]
    [Module.Projective (MonoidAlgebra R G) P] : Subsingleton (tateZero R G P) := by
  classical
  apply trivial_of_norm
  intro x hx
  obtain ⟨s, hs⟩ := (Module.projective_def.mp (inferInstance : Module.Projective (MonoidAlgebra R G) P))
  let z := s x
  have hz (g : G) : single g (1 : R) • z = z := by
    dsimp [z]
    rw [← map_smul, hx]
  let y := Finsupp.mapRange (fun a : MonoidAlgebra R G => single (1 : G) (a.coeff 1)) (by simp) z
  have he : normElement R G • y = z := by
    apply Finsupp.ext
    intro i
    change normElement R G * single 1 ((z i).coeff 1) = z i
    apply reg
    intro g
    exact congrArg (fun a : P →₀ MonoidAlgebra R G => a i) (hz g)
  refine ⟨Finsupp.linearCombination (MonoidAlgebra R G) id y, ?_⟩
  rw [← map_smul, he, hs]

lemma act {Q : Type} [AddCommGroup Q] [Module (MonoidAlgebra R G) Q]
    (q : Q) (hq : ∀ g : G, single g (1 : R) • q = q) (a : MonoidAlgebra R G) :
    a • q = single (1 : G) ((a * normElement R G).coeff 1) • q := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change single g (1 : R) • q = single 1 ((single g (1 : R) * normElement R G).coeff 1) • q
    rw [hq, single_norm, norm_coeff]
    exact (hq 1).symm
  | add a b ha hb =>
    rw [add_smul, ha, hb, add_mul]
    simp [← add_smul, ← MonoidAlgebra.single_add]
  | smul r a ha =>
    have he : r • a = single (1 : G) r * a := by
      ext g
      simp [MonoidAlgebra.coeff_single_one_mul]
    rw [he, mul_smul, ha, mul_assoc]
    simp [MonoidAlgebra.coeff_single_one_mul, ← mul_smul]

lemma inj {Q : Type} [AddCommGroup Q] [Module (MonoidAlgebra R G) Q]
    [Module.Injective (MonoidAlgebra R G) Q] : Subsingleton (tateZero R G Q) := by
  apply trivial_of_norm
  intro q hq
  let S := MonoidAlgebra R G
  let f : S →ₗ[S] S := LinearMap.mulRight S (normElement R G)
  let k : S →ₗ[S] Q := (LinearMap.id : S →ₗ[S] S).smulRight q
  have hk : LinearMap.ker f ≤ LinearMap.ker k := by
    intro a ha
    change a • q = 0
    change a * normElement R G = 0 at ha
    rw [act q hq, ha]
    simp
  let l : LinearMap.range f →ₗ[S] Q :=
    ((LinearMap.ker f).liftQ k hk).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨m, hm⟩ := Module.Injective.extension_property S Q _ _ (LinearMap.range f).subtype Subtype.val_injective l
  have hh := DFunLike.congr_fun hm (f.rangeRestrict 1)
  change m (f 1) = l (f.rangeRestrict 1) at hh
  have he : m (normElement R G) = q := by
    change m (f 1) = ((LinearMap.ker f).liftQ k hk) (f.quotKerEquivRange.symm ⟨f 1, _⟩) at hh
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at hh
    simpa [k, f] using hh
  refine ⟨m 1, ?_⟩
  rw [← map_smul]
  simpa using he

lemma nontriv {M : Type} [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    (x : M) (hx : ∀ g : G, single g (1 : R) • x = x)
    (hn : ∀ y : M, normElement R G • y ≠ x) : Nontrivial (tateZero R G M) := by
  let a : invariants R G M := ⟨x, hx⟩
  refine nontrivial_of_ne (α := tateZero R G M) (QuotientAddGroup.mk a) 0 ?_
  intro h
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff a).1 h
  exact hn y hy

end OMA.P_mo_483478

open OMA.P_mo_483478

theorem OMA.solution : type_of% @OMA.S_mo_483478.main := by
  classical
  refine ⟨fun R G P _ _ _ _ _ _ => proj, fun R G Q _ _ _ _ _ _ => inj, ?_⟩
  let R := ZMod 2
  let G := Multiplicative (ZMod 2)
  let S := MonoidAlgebra R G
  let n := normElement R G
  let f : S →ₗ[S] S := LinearMap.mulRight S n
  have hn : n ≠ 0 := by
    intro h
    have hh := congrArg (fun a : S => a.coeff 1) h
    simpa [n, norm_coeff] using hh
  have hnn : n * n = 0 := by
    have hsum : n * n = ∑ g : G, single g (1 : R) * n := by
      rw [← Finset.sum_mul]
      rfl
    rw [hsum]
    have hterm (g : G) : single g (1 : R) * n = n := single_norm g
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card G = 2 := by simp [G, ZMod.card]
    rw [hcard]
    ext g
    change ((2 • n).coeff g) = 0
    rw [two_nsmul]
    simp [n, norm_coeff, R]
    decide
  let a : LinearMap.ker f := ⟨n, hnn⟩
  let c : LinearMap.range f := ⟨n, 1, one_mul n⟩
  have ha : Nontrivial (tateZero R G (LinearMap.ker f)) := by
    apply nontriv a
    · intro g
      apply Subtype.ext
      exact single_norm g
    · intro y hy
      have hh := congrArg Subtype.val hy
      change n * y.val = n at hh
      have hy' : y.val * n = 0 := y.property
      rw [mul_comm, hy'] at hh
      exact hn hh.symm
  have hc : Nontrivial (tateZero R G (LinearMap.range f)) := by
    apply nontriv c
    · intro g
      apply Subtype.ext
      exact single_norm g
    · intro y hy
      obtain ⟨z, hz⟩ := y.property
      have hh := congrArg Subtype.val hy
      change n * y.val = n at hh
      change z * n = y.val at hz
      rw [← hz, ← mul_assoc, mul_comm n z, mul_assoc, hnn, mul_zero] at hh
      exact hn hh.symm
  haveI : Subsingleton (tateZero R G S) := proj
  have hi : Function.Injective (LinearMap.ker f).subtype := Subtype.val_injective
  have hs := f.surjective_rangeRestrict
  have he : LinearMap.ker f.rangeRestrict = LinearMap.range (LinearMap.ker f).subtype := by
    simp [LinearMap.ker_rangeRestrict]

  have hl : ¬ Function.Injective (tateZeroMap (R := R) (G := G) (LinearMap.ker f).subtype) := by
    intro h
    exact (not_nontrivial_iff_subsingleton.mpr h.subsingleton) ha
  have hr : ¬ Function.Surjective (tateZeroMap (R := R) (G := G) f.rangeRestrict) := by
    intro h
    exact (not_nontrivial_iff_subsingleton.mpr h.subsingleton) hc
  refine ⟨⟨R, G, LinearMap.ker f, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ha⟩, ?_, ?_⟩
  · refine ⟨R, G, LinearMap.ker f, S, LinearMap.range f, ?_⟩
    refine ⟨(inferInstance : CommRing R), (inferInstance : Group G), (inferInstance : Fintype G), ?_⟩
    refine ⟨(inferInstance : AddCommGroup (LinearMap.ker f)), (inferInstance : Module S (LinearMap.ker f)), ?_⟩
    refine ⟨(inferInstance : AddCommGroup S), (inferInstance : Module S S), ?_⟩
    refine ⟨(inferInstance : AddCommGroup (LinearMap.range f)), (inferInstance : Module S (LinearMap.range f)), ?_⟩
    exact ⟨(LinearMap.ker f).subtype, f.rangeRestrict, hi, hs, he, hl⟩
  · refine ⟨R, G, LinearMap.ker f, S, LinearMap.range f, ?_⟩
    refine ⟨(inferInstance : CommRing R), (inferInstance : Group G), (inferInstance : Fintype G), ?_⟩
    refine ⟨(inferInstance : AddCommGroup (LinearMap.ker f)), (inferInstance : Module S (LinearMap.ker f)), ?_⟩
    refine ⟨(inferInstance : AddCommGroup S), (inferInstance : Module S S), ?_⟩
    refine ⟨(inferInstance : AddCommGroup (LinearMap.range f)), (inferInstance : Module S (LinearMap.range f)), ?_⟩
    exact ⟨(LinearMap.ker f).subtype, f.rangeRestrict, hi, hs, he, hr⟩
