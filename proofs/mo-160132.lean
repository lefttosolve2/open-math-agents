import OMAStatements.S_mo_160132
import Mathlib

open OMA.S_mo_160132
open AlgebraicGeometry CategoryTheory IsLocalRing

/-- Every stalk of `Spec R`, for a field `R`, has zero cotangent space: the stalk is the
localization of `R` at the prime `⊥`, so its maximal ideal is `⊥`. -/
lemma cot_sub (R : Type) [Field R] (x : Spec (CommRingCat.of R)) :
    Subsingleton (CotangentSpace ((Spec (CommRingCat.of R)).presheaf.stalk x)) := by
  letI : Algebra R ((Spec (CommRingCat.of R)).presheaf.stalk x) :=
    StructureSheaf.stalkAlgebra R x
  haveI := x.isPrime
  haveI : IsLocalization.AtPrime ((Spec (CommRingCat.of R)).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R x
  have hx : x.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  have hm : maximalIdeal ((Spec (CommRingCat.of R)).presheaf.stalk x) = ⊥ := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal x.asIdeal, hx, Ideal.map_bot]
  rw [CotangentSpace, Ideal.cotangent_subsingleton_iff, hm]
  unfold IsIdempotentElem; simp

/-- For a morphism between spectra of fields, both tangent spaces are zero, so the
differential is a bijection. -/
lemma tan_iso {R S : Type} [Field R] [Field S]
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) (x : Spec (CommRingCat.of S)) :
    TangentIso f x := by
  haveI := cot_sub R (f x)
  haveI := cot_sub S x
  intro g
  refine ⟨0, fun w => ?_, fun v _ => LinearMap.ext fun w => ?_⟩
  · rw [Subsingleton.elim w 0]; simp
  · rw [Subsingleton.elim w 0]; simp

/-- Counterexample: `k = ℝ`, `f = Spec ℂ → Spec ℝ`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160132.main) := by
  intro h
  let φ : CommRingCat.of ℝ ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (algebraMap ℝ ℂ)
  have hsub : ∀ (K : Type) [Field K], Subsingleton (Spec (CommRingCat.of K)) :=
    fun K _ => inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hcl : ∀ (K : Type) [Field K] (x : Spec (CommRingCat.of K)), IsClosed ({x} : Set _) := by
    intro K _ x
    haveI := hsub K
    have : ({x} : Set (Spec (CommRingCat.of K))) = Set.univ :=
      Set.eq_univ_of_forall fun y => Subsingleton.elim y x
    rw [this]; exact isClosed_univ
  have hiso := h ℝ (Spec (CommRingCat.of ℂ)) (Spec (CommRingCat.of ℝ)) (Spec.map φ) (𝟙 _)
    (Spec.map φ) (Category.comp_id _)
    ⟨fun y _ => hcl ℝ _, fun a _ b _ _ => (hsub ℂ).elim a b,
      fun y _ => ⟨Classical.arbitrary _, hcl ℂ _, (hsub ℝ).elim _ _⟩⟩
    (fun x _ => tan_iso _ x)
  haveI : IsIso (Scheme.Spec.map φ.op) := hiso
  haveI : IsIso φ.op := isIso_of_reflects_iso φ.op Scheme.Spec
  haveI : IsIso φ := isIso_of_op φ
  obtain ⟨r, hr⟩ := ((ConcreteCategory.isIso_iff_bijective φ).mp inferInstance).2 Complex.I
  have := congrArg Complex.im hr
  simp [φ] at this
