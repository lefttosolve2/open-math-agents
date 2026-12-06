import OMAStatements.S_mo_250396
import Mathlib

namespace OMA.X_mo_250396

open OMA.S_mo_250396 TrivSqZeroExt DualNumber

/-- The dual number `ε`. -/
noncomputable def e : A := DualNumber.eps

theorem e_fst : (e : A).fst = 0 := DualNumber.fst_eps

theorem e_snd : (e : A).snd = 1 := DualNumber.snd_eps

theorem e_mul (w : A) : e * w = inr w.fst := by
  apply TrivSqZeroExt.ext <;> simp [e_fst, e_snd]

theorem e_mul_self : e * e = (0 : A) := by
  rw [e_mul, e_fst]; simp

/-- Baer's criterion for the regular module of the dual numbers. -/
theorem baer : Module.Baer A A := by
  intro I g
  have hsm : ∀ (c y : A) (hy : y ∈ I) (hcy : c * y ∈ I), g ⟨c * y, hcy⟩ = c * g ⟨y, hy⟩ := by
    intro c y hy hcy
    have h : (⟨c * y, hcy⟩ : I) = c • (⟨y, hy⟩ : I) := rfl
    rw [h, map_smul, smul_eq_mul]
  have hzero : ∀ (h0 : (0 : A) ∈ I), g ⟨0, h0⟩ = 0 := by
    intro h0
    have h : (⟨0, h0⟩ : I) = 0 := rfl
    rw [h, map_zero]
  rcases DualNumber.ideal_trichotomy I with hI | hI | hI
  · refine ⟨0, fun x mem => ?_⟩
    have hx : x = 0 := by
      have : x ∈ (⊥ : Ideal A) := hI ▸ mem
      simpa using this
    subst hx
    rw [hzero mem]; simp
  · have he : e ∈ I := by rw [hI]; exact Ideal.subset_span (by simp [e])
    have hw : e * g ⟨e, he⟩ = 0 := by
      have h0 : e * e ∈ I := I.mul_mem_left e he
      rw [← hsm e e he h0]
      have h1 : (⟨e * e, h0⟩ : I) = 0 := Subtype.ext e_mul_self
      rw [h1, map_zero]
    have hfst : (g ⟨e, he⟩).fst = 0 := by
      rw [e_mul] at hw
      have := congrArg TrivSqZeroExt.snd hw
      simpa using this
    have hwe : g ⟨e, he⟩ = e * inl (g ⟨e, he⟩).snd := by
      rw [e_mul]
      apply TrivSqZeroExt.ext <;> simp [hfst]
    refine ⟨LinearMap.toSpanSingleton A A (inl (g ⟨e, he⟩).snd), fun x mem => ?_⟩
    have hx : x ∈ Ideal.span {e} := by have : x ∈ Ideal.span {(DualNumber.eps : A)} := hI ▸ mem; exact this
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hx
    subst hc
    rw [hsm c e he mem, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc, ← hwe]
  · have h1 : (1 : A) ∈ I := by rw [hI]; trivial
    refine ⟨LinearMap.toSpanSingleton A A (g ⟨1, h1⟩), fun x mem => ?_⟩
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hx : x * 1 ∈ I := by rw [mul_one]; exact mem
    rw [← hsm x 1 h1 hx]
    congr 1
    exact Subtype.ext (mul_one x)

/-- The Euler derivation sending `ε` to `ε`. -/
noncomputable def euler : Derivation ℚ A A :=
  Derivation.mk' ((TrivSqZeroExt.inrHom ℚ ℚ).comp (TrivSqZeroExt.sndHom ℚ ℚ)) (by
    intro x y
    apply TrivSqZeroExt.ext <;> simp [mul_comm])

theorem deriv_fst (d : Derivation ℚ A A) (a : A) : (d a).fst = 0 := by
  have he : (d e).fst = 0 := by
    have h := d.leibniz e e
    rw [e_mul_self, map_zero, smul_eq_mul, e_mul] at h
    have h' := congrArg TrivSqZeroExt.snd h
    simp at h'
    linarith
  have ha : a = algebraMap ℚ A a.fst + a.snd • e := by
    apply TrivSqZeroExt.ext <;> simp [e_fst, e_snd, TrivSqZeroExt.algebraMap_eq_inl]
  rw [ha, map_add, d.map_algebraMap, d.map_smul]
  simp [he]

end OMA.X_mo_250396

open OMA.S_mo_250396 OMA.X_mo_250396 TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_250396.main := by
  letI : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ
  have hnp : ¬ Module.Projective A ℚ := by
    intro hp
    have hsurj : Function.Surjective (Algebra.linearMap A ℚ) := fun q => ⟨inl q, by
      show (inl q : A).fst = q
      simp⟩
    obtain ⟨h, hh⟩ := Module.projective_lifting_property (Algebra.linearMap A ℚ)
      (LinearMap.id : ℚ →ₗ[A] ℚ) hsurj
    have h1 : e • (1 : ℚ) = 0 := by
      show e.fst * 1 = 0
      rw [e_fst]; simp
    have h2 : e * h 1 = 0 := by
      rw [← smul_eq_mul, ← map_smul, h1, map_zero]
    have h3 : (h 1).fst = 0 := by
      rw [e_mul] at h2
      have := congrArg TrivSqZeroExt.snd h2
      simpa using this
    have h4 : (h 1).fst = 1 := by
      have := congrArg (fun f : ℚ →ₗ[A] ℚ => f 1) hh
      exact this
    rw [h3] at h4
    exact zero_ne_one h4
  refine ⟨inferInstance, ?_, baer.injective, ?_, ?_, hnp, ⟨euler, ?_⟩, deriv_fst⟩
  · exact inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
  · intro hss
    exact hnp (Module.projective_of_isSemisimpleRing A ℚ)
  · refine Module.Finite.of_surjective (Algebra.linearMap A ℚ) (fun q => ⟨inl q, ?_⟩)
    show (inl q : A).fst = q
    simp
  · intro h
    have := congrArg (fun d : Derivation ℚ A A => (d e).snd) h
    simp [euler, e_snd] at this
