import OMAStatements.S_mo_250396

namespace Sol250396

open OMA.S_mo_250396 TrivSqZeroExt DualNumber

local instance : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ

theorem surj : Function.Surjective (Algebra.linearMap A ℚ) := by
  intro q
  exact ⟨inl q, rfl⟩

theorem notProj : ¬ Module.Projective A ℚ := by
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Algebra.linearMap A ℚ) LinearMap.id surj
  have h1 : (s 1).fst = 1 := by
    have := congrArg (fun f => f 1) hs
    simp at this
    exact this
  have h2 : (ε : A) • (1 : ℚ) = 0 := by
    show (ε : A).fst * 1 = 0
    simp
  have h3 : (ε : A) * s 1 = 0 := by
    have := s.map_smul (ε : A) (1 : ℚ)
    rw [h2, map_zero] at this
    exact this.symm
  have h4 := congrArg TrivSqZeroExt.snd h3
  simp [h1] at h4

def D : Derivation ℚ A A :=
  Derivation.mk' ((inrHom ℚ ℚ) ∘ₗ (sndHom ℚ ℚ)) (by
    intro a b
    ext <;> simp [mul_comm])

theorem D_ne : D ≠ 0 := by
  intro h
  have := congrArg (fun f : Derivation ℚ A A => (f ε).snd) h
  simp [D] at this

theorem fst_zero (d : Derivation ℚ A A) (a : A) : (d a).fst = 0 := by
  have he : (d ε).fst = 0 := by
    have h := d.leibniz (ε : A) (ε : A)
    rw [eps_mul_eps, map_zero] at h
    have := congrArg TrivSqZeroExt.snd h
    simp at this
    linarith
  have ha : a = algebraMap ℚ A a.fst + a.snd • (ε : A) := by
    ext <;> simp [algebraMap_eq_inl]
  rw [ha, map_add, d.map_algebraMap, Derivation.map_smul]
  simp [he]

theorem baer : Module.Baer A A := by
  intro I g
  rcases ideal_trichotomy I with rfl | rfl | rfl
  · exact ⟨0, fun x hx => by simp at hx; subst hx; exact g.map_zero.symm⟩
  · set y := g ⟨ε, Ideal.mem_span_singleton_self ε⟩ with hy
    have hy0 : y.fst = 0 := by
      have h := g.map_smul (ε : A) ⟨ε, Ideal.mem_span_singleton_self ε⟩
      have h' : (ε : A) • (⟨ε, Ideal.mem_span_singleton_self ε⟩ : Ideal.span {(ε:A)}) = 0 := by
        apply Subtype.ext
        show (ε : A) * ε = 0
        exact eps_mul_eps
      rw [h', map_zero] at h
      have := congrArg TrivSqZeroExt.snd h
      simpa using this.symm
    refine ⟨LinearMap.toSpanSingleton A A (inl y.snd), fun x hx => ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    have : (⟨r * ε, hx⟩ : Ideal.span {(ε:A)}) = r • ⟨ε, Ideal.mem_span_singleton_self ε⟩ := rfl
    rw [this, map_smul, ← hy]
    simp
    ext <;> simp [hy0]
  · refine ⟨g.comp (LinearMap.codRestrict _ LinearMap.id (fun _ => Submodule.mem_top)), fun x hx => ?_⟩
    rfl

theorem sol : type_of% @OMA.S_mo_250396.main := by
  refine ⟨inferInstance, ?_, baer.injective, ?_, ?_, notProj, ⟨D, D_ne⟩, fst_zero⟩
  · refine Module.Finite.of_surjective ((Algebra.linearMap ℚ A).coprod (inrHom ℚ ℚ)) ?_
    intro x
    refine ⟨(x.fst, x.snd), ?_⟩
    ext <;> simp [algebraMap_eq_inl]
  · intro h
    exact notProj (Module.projective_of_isSemisimpleRing A ℚ)
  · exact Module.Finite.of_surjective _ surj

end Sol250396

theorem OMA.solution : type_of% @OMA.S_mo_250396.main := Sol250396.sol
