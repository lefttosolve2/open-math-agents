import OMAStatements.S_mo_250396
import Mathlib

open OMA.S_mo_250396 TrivSqZeroExt

theorem S250396_baer : Module.Baer (DualNumber ℚ) (DualNumber ℚ) := by
  intro I g
  rcases DualNumber.ideal_trichotomy I with rfl | rfl | rfl
  · refine ⟨0, fun x hx => ?_⟩
    have h0 : (⟨x, hx⟩ : (⊥ : Ideal (DualNumber ℚ))) = 0 := Subtype.ext (by simpa using hx)
    rw [h0, map_zero]
    rfl
  · have hmem : (DualNumber.eps : DualNumber ℚ) ∈ Ideal.span {(DualNumber.eps : DualNumber ℚ)} :=
      Ideal.subset_span rfl
    obtain ⟨w, hw⟩ : ∃ w, w = g ⟨DualNumber.eps, hmem⟩ := ⟨_, rfl⟩
    have h1 : (DualNumber.eps : DualNumber ℚ) * w = 0 := by
      have h2 := g.map_smul (DualNumber.eps : DualNumber ℚ) ⟨DualNumber.eps, hmem⟩
      have h3 : (DualNumber.eps : DualNumber ℚ) • (⟨DualNumber.eps, hmem⟩ :
          (Ideal.span {(DualNumber.eps : DualNumber ℚ)})) = 0 :=
        Subtype.ext (by simp [DualNumber.eps_mul_eps])
      rw [h3, map_zero, ← hw] at h2
      exact h2.symm
    have hfst : w.fst = 0 := by
      have h4 := congrArg TrivSqZeroExt.snd h1
      simpa [DualNumber.snd_mul] using h4
    have hw2 : w = DualNumber.eps * inl w.snd := by
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [hfst]
      · simp [DualNumber.snd_mul]
    refine ⟨LinearMap.toSpanSingleton (DualNumber ℚ) (DualNumber ℚ) (inl w.snd), fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    have h5 : (⟨c * DualNumber.eps, hx⟩ : (Ideal.span {(DualNumber.eps : DualNumber ℚ)}))
        = c • ⟨DualNumber.eps, hmem⟩ := Subtype.ext (by simp)
    rw [h5, map_smul, ← hw, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, mul_assoc,
      ← hw2]
  · refine ⟨LinearMap.toSpanSingleton (DualNumber ℚ) (DualNumber ℚ) (g ⟨1, Submodule.mem_top⟩),
      fun x hx => ?_⟩
    have h5 : (⟨x, hx⟩ : (⊤ : Ideal (DualNumber ℚ))) = x • ⟨1, Submodule.mem_top⟩ :=
      Subtype.ext (by simp)
    rw [h5, map_smul, LinearMap.toSpanSingleton_apply]

noncomputable def S250396_L : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ where
  toFun x := inr x.snd
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [mul_smul]

theorem S250396_L_apply (x : DualNumber ℚ) : S250396_L x = inr x.snd := rfl

theorem S250396_deriv : ∃ d : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ), d ≠ 0 := by
  refine ⟨Derivation.mk' S250396_L ?_, ?_⟩
  · intro a b
    rw [S250396_L_apply, S250396_L_apply, S250396_L_apply]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp <;> ring
  · intro h
    have h1 : S250396_L DualNumber.eps = 0 := DFunLike.congr_fun h DualNumber.eps
    rw [S250396_L_apply] at h1
    have h2 := congrArg TrivSqZeroExt.snd h1
    simp at h2

theorem S250396_fst (d : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ)) (a : DualNumber ℚ) :
    (d a).fst = 0 := by
  have hε : (d DualNumber.eps).fst = 0 := by
    have h := d.leibniz (DualNumber.eps : DualNumber ℚ) DualNumber.eps
    rw [DualNumber.eps_mul_eps, map_zero] at h
    have h2 := congrArg TrivSqZeroExt.snd h
    simp [DualNumber.snd_mul] at h2
    linarith
  have ha : a = algebraMap ℚ (DualNumber ℚ) a.fst + a.snd • (DualNumber.eps : DualNumber ℚ) := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
  rw [ha, map_add, d.map_algebraMap, zero_add, d.map_smul, TrivSqZeroExt.fst_smul, hε, smul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_250396.main := by
  letI : Algebra (DualNumber ℚ) ℚ := TrivSqZeroExt.algebraBase ℚ ℚ
  have hsurj : Function.Surjective (Algebra.linearMap (DualNumber ℚ) ℚ) := fun q => ⟨inl q, rfl⟩
  refine ⟨inferInstance, ?_, Module.Baer.injective S250396_baer, ?_, ?_, ?_, S250396_deriv,
    S250396_fst⟩
  · first | infer_instance | exact (inferInstanceAs (Module.Finite ℚ (ℚ × ℚ)))
  · intro h
    have hr : IsReduced (DualNumber ℚ) := inferInstance
    have h0 : (DualNumber.eps : DualNumber ℚ) = 0 := hr.eq_zero _ DualNumber.isNilpotent_eps
    have h1 := congrArg TrivSqZeroExt.snd h0
    simp at h1
  · exact Module.Finite.of_surjective (Algebra.linearMap (DualNumber ℚ) ℚ) hsurj
  · intro hP
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (Algebra.linearMap (DualNumber ℚ) ℚ)
      LinearMap.id hsurj
    have h1 : (s 1).fst = 1 := LinearMap.congr_fun hs 1
    have h2 : (DualNumber.eps : DualNumber ℚ) • (1 : ℚ) = 0 := by
      show (DualNumber.eps : DualNumber ℚ).fst * (1 : ℚ) = 0
      simp
    have h3 := s.map_smul (DualNumber.eps : DualNumber ℚ) 1
    rw [h2, map_zero] at h3
    have h4 := congrArg TrivSqZeroExt.snd h3
    simp [DualNumber.snd_mul, h1] at h4
