import OMAStatements.S_mo_250396

namespace OMA.S_mo_250396
open TrivSqZeroExt DualNumber

local instance : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ

lemma t1 : IsLocalRing A := inferInstance
lemma t2 : FiniteDimensional ℚ A := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))

lemma hmap (x : A) : algebraMap A ℚ x = x.fst := rfl

lemma t5 : Module.Finite A ℚ := by
  refine ⟨⟨{1}, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have : x = (inl x : A) • (1:ℚ) := by
    show x = algebraMap A ℚ (inl x) * 1
    simp [hmap]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma t6 : ¬ Module.Projective A ℚ := by
  intro h
  have hs : Function.Surjective (Algebra.linearMap A ℚ) := by
    intro x; exact ⟨inl x, rfl⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (Algebra.linearMap A ℚ) LinearMap.id hs
  have h1 := LinearMap.congr_fun hg 1
  have h2 := g.map_smul (eps : A) 1
  have h3 : (eps : A) • (1:ℚ) = 0 := by
    show algebraMap A ℚ eps * 1 = 0
    simp [hmap]
  rw [h3, map_zero] at h2
  have h4 := congrArg snd h2
  simp [hmap] at h1 h4
  rw [← h4] at h1
  exact zero_ne_one h1

lemma t7 : ∃ d : Derivation ℚ A A, d ≠ 0 := by
  refine ⟨Derivation.mk' ((inrHom ℚ ℚ).comp (sndHom ℚ ℚ)) ?_, ?_⟩
  · intro a b
    ext <;> simp
    ring
  · intro h
    have := congrArg (fun d : Derivation ℚ A A => d eps) h
    simp at this
    have h2 := congrArg snd this
    simp at h2

lemma t8 : ∀ (d : Derivation ℚ A A) (a : A), (d a).fst = 0 := by
  intro d a
  have hε : (d eps).fst = 0 := by
    have := d.leibniz (eps : A) eps
    have h := congrArg snd this
    simp at h
    linarith
  have ha : a = algebraMap ℚ A a.fst + a.snd • (eps : A) := by
    ext <;> simp [algebraMap_eq_inl]
  rw [ha, map_add, d.map_algebraMap, Derivation.map_smul]
  simp [hε]

lemma t3 : Module.Injective A A := by
  apply Module.Baer.injective
  intro I g
  by_cases h1 : ∃ u ∈ I, u.fst ≠ 0
  · obtain ⟨u, hu, hu0⟩ := h1
    have hU : IsUnit u := (isUnit_iff_isUnit_fst).2 (isUnit_iff_ne_zero.2 hu0)
    have h1I : (1:A) ∈ I := by
      obtain ⟨v, hv⟩ := hU.exists_left_inv
      rw [← hv]; exact I.mul_mem_left _ hu
    refine ⟨LinearMap.toSpanSingleton A A (g ⟨1, h1I⟩), fun x hx => ?_⟩
    simp only [LinearMap.toSpanSingleton_apply]
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    simp
  · push Not at h1
    by_cases h2 : ∃ u ∈ I, u ≠ 0
    · obtain ⟨u, hu, hu0⟩ := h2
      have hf := h1 u hu
      have hs : u.snd ≠ 0 := by
        intro hs; apply hu0; ext <;> simp [hf, hs]
      have hε : (eps : A) ∈ I := by
        have : (eps : A) = inl (u.snd)⁻¹ * u := by
          ext <;> simp [hf, hs]
        rw [this]; exact I.mul_mem_left _ hu
      set v := g ⟨eps, hε⟩ with hv
      refine ⟨LinearMap.toSpanSingleton A A (inl v.snd), fun x hx => ?_⟩
      have hvf : v.fst = 0 := by
        have := g.map_smul (eps : A) ⟨eps, hε⟩
        have e0 : (eps : A) • (⟨eps, hε⟩ : I) = 0 := Subtype.ext (by simp)
        rw [e0, map_zero] at this
        have := congrArg snd this
        simp at this
        rw [hv]; exact this.symm
      have hx' : (⟨x, hx⟩ : I) = (inl x.snd : A) • ⟨eps, hε⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_smul, smul_eq_mul]
        ext <;> simp [h1 x hx]
      rw [hx', map_smul, ← hv]
      simp only [LinearMap.toSpanSingleton_apply]
      ext <;> simp [h1 x hx, hvf]
    · push Not at h2
      refine ⟨0, fun x hx => ?_⟩
      have := h2 x hx
      subst this
      show (0 : A →ₗ[A] A) 0 = g ⟨0, hx⟩
      rw [show (⟨0, hx⟩ : I) = 0 from rfl, map_zero, map_zero]

lemma t4 : ¬ IsSemisimpleRing A := fun _ => t6 (Module.projective_of_isSemisimpleRing _ _)

end OMA.S_mo_250396

theorem OMA.solution : type_of% @OMA.S_mo_250396.main := by
  exact ⟨OMA.S_mo_250396.t1, OMA.S_mo_250396.t2, OMA.S_mo_250396.t3,
    OMA.S_mo_250396.t4,
    OMA.S_mo_250396.t5, OMA.S_mo_250396.t6, OMA.S_mo_250396.t7, OMA.S_mo_250396.t8⟩
