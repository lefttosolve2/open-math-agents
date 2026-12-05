import OMAStatements.S_mo_250396
import Mathlib

open TrivSqZeroExt DualNumber

namespace OMA.Aux250396

lemma eps_ne_zero : (DualNumber.eps : DualNumber ℚ) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

lemma eps_mul_eq_zero {c : DualNumber ℚ} (h : (DualNumber.eps : DualNumber ℚ) * c = 0) :
    c.fst = 0 := by
  have := congrArg TrivSqZeroExt.snd h
  simpa using this

lemma fin_dim : FiniteDimensional ℚ (DualNumber ℚ) := by
  have : Module.Finite ℚ (ℚ × ℚ) := inferInstance
  exact this

lemma baer : Module.Baer (DualNumber ℚ) (DualNumber ℚ) := by
  intro I g
  rcases DualNumber.ideal_trichotomy I with rfl | h | rfl
  · refine ⟨0, fun x mem => ?_⟩
    have hx : x = 0 := by simpa using mem
    subst hx
    have : (⟨0, mem⟩ : (⊥ : Ideal (DualNumber ℚ))) = 0 := rfl
    rw [this, map_zero, map_zero]
  · subst h
    have hmem : (DualNumber.eps : DualNumber ℚ) ∈ Ideal.span {(DualNumber.eps : DualNumber ℚ)} :=
      Ideal.subset_span rfl
    set c : DualNumber ℚ := g ⟨DualNumber.eps, hmem⟩ with hc
    have h0 : (DualNumber.eps : DualNumber ℚ) * c = 0 := by
      have h1 : (DualNumber.eps : DualNumber ℚ) • (⟨DualNumber.eps, hmem⟩ :
          (Ideal.span {(DualNumber.eps : DualNumber ℚ)} : Ideal (DualNumber ℚ))) = 0 := by
        apply Subtype.ext
        simp
      have h2 := congrArg g h1
      rw [map_smul, map_zero] at h2
      simpa using h2
    have hfst : c.fst = 0 := eps_mul_eq_zero h0
    have hc2 : (DualNumber.eps : DualNumber ℚ) * TrivSqZeroExt.inl c.snd = c := by
      ext <;> simp [hfst]
    refine ⟨LinearMap.toSpanSingleton (DualNumber ℚ) (DualNumber ℚ) (TrivSqZeroExt.inl c.snd),
      fun x mem => ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp mem
    have h3 : (⟨r * DualNumber.eps, mem⟩ :
        (Ideal.span {(DualNumber.eps : DualNumber ℚ)} : Ideal (DualNumber ℚ))) =
        r • ⟨DualNumber.eps, hmem⟩ := by
      apply Subtype.ext
      simp
    rw [h3, map_smul, ← hc, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, mul_assoc,
      hc2]
  · refine ⟨g.comp (LinearMap.codRestrict ⊤ LinearMap.id (fun _ => trivial)), fun x mem => ?_⟩
    rfl

lemma not_semisimple : ¬ IsSemisimpleRing (DualNumber ℚ) := by
  intro h
  have hr : IsReduced (DualNumber ℚ) := inferInstance
  exact eps_ne_zero (hr.eq_zero _ DualNumber.isNilpotent_eps)

lemma finite_aux : letI : Algebra (DualNumber ℚ) ℚ := TrivSqZeroExt.algebraBase ℚ ℚ
    Module.Finite (DualNumber ℚ) ℚ := by
  let _ : Algebra (DualNumber ℚ) ℚ := TrivSqZeroExt.algebraBase ℚ ℚ
  exact Module.Finite.of_surjective (Algebra.linearMap (DualNumber ℚ) ℚ)
    (fun q => ⟨TrivSqZeroExt.inl q, rfl⟩)

lemma not_proj : letI : Algebra (DualNumber ℚ) ℚ := TrivSqZeroExt.algebraBase ℚ ℚ
    ¬ Module.Projective (DualNumber ℚ) ℚ := by
  let _ : Algebra (DualNumber ℚ) ℚ := TrivSqZeroExt.algebraBase ℚ ℚ
  intro h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Algebra.linearMap (DualNumber ℚ) ℚ)
    (LinearMap.id : ℚ →ₗ[DualNumber ℚ] ℚ) (fun q => ⟨TrivSqZeroExt.inl q, rfl⟩)
  have h1 : (s 1).fst = 1 := by
    have := congrArg (fun f => f (1 : ℚ)) hs
    exact this
  have h2 : (DualNumber.eps : DualNumber ℚ) • (1 : ℚ) = 0 := by
    change (DualNumber.eps : DualNumber ℚ).fst * 1 = 0
    simp
  have h3 := congrArg s h2
  rw [map_smul, map_zero, smul_eq_mul] at h3
  have h4 := eps_mul_eq_zero h3
  rw [h1] at h4
  exact one_ne_zero h4

def der : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ) where
  toLinearMap := (TrivSqZeroExt.inrHom ℚ ℚ).comp (TrivSqZeroExt.sndHom ℚ ℚ)
  map_one_eq_zero' := by
    ext <;> simp
  leibniz' a b := by
    ext <;> simp [mul_comm]

lemma der_ne : der ≠ 0 := by
  intro h
  have := congrArg (fun d : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ) =>
    (d DualNumber.eps).snd) h
  simp [der] at this

lemma der_fst (d : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ)) (a : DualNumber ℚ) :
    (d a).fst = 0 := by
  have he : (d DualNumber.eps).fst = 0 := by
    have h1 := d.leibniz (DualNumber.eps : DualNumber ℚ) DualNumber.eps
    rw [DualNumber.eps_mul_eps, map_zero] at h1
    have h2 := congrArg TrivSqZeroExt.snd h1
    simp at h2
    linarith
  have ha : a = a.fst • (1 : DualNumber ℚ) + a.snd • DualNumber.eps := by
    ext <;> simp
  rw [ha, d.map_add, d.map_smul, d.map_one_eq_zero, smul_zero, zero_add, d.map_smul]
  simp [he]

end OMA.Aux250396

theorem OMA.solution : type_of% @OMA.S_mo_250396.main := by
  refine ⟨inferInstance, OMA.Aux250396.fin_dim, Module.Baer.injective OMA.Aux250396.baer,
    OMA.Aux250396.not_semisimple, OMA.Aux250396.finite_aux, OMA.Aux250396.not_proj,
    ⟨OMA.Aux250396.der, OMA.Aux250396.der_ne⟩, OMA.Aux250396.der_fst⟩
