import OMAStatements.S_mo_407935
import Mathlib

open AlgebraicGeometry CategoryTheory MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407935.main) := by
  intro h
  have hc : ∀ {Y : Scheme} (g : (∅ : Scheme) ⟶ Y), IsClosedImmersion g := by
    intro Y g
    refine IsClosedImmersion.of_isPreimmersion g ?_
    rw [Set.range_eq_empty]
    exact isClosed_empty
  have : CharP (AlgebraicClosure (ZMod 2)) 2 :=
    charP_of_injective_algebraMap
      (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
  have hchar : ringChar (AlgebraicClosure (ZMod 2)) ≠ 0 := by
    rw [ringChar.eq (AlgebraicClosure (ZMod 2)) 2]
    norm_num
  let f : (∅ : Scheme) ⟶ OMA.S_mo_407935.projectiveSpace (AlgebraicClosure (ZMod 2)) 1 :=
    Scheme.emptyTo _
  have hsm : Smooth f := by infer_instance
  have hpr : IsProper f := by
    have := hc f
    infer_instance
  obtain ⟨s, -⟩ := h (AlgebraicClosure (ZMod 2)) ∅ f hchar
    ⟨1, f, hc f⟩ hsm hpr
  have p : ProjectiveSpectrum
      (homogeneousSubmodule (Fin (1 + 1)) (AlgebraicClosure (ZMod 2))) := by
    refine ⟨⊥, ?_, ?_⟩
    · rw [HomogeneousIdeal.toIdeal_bot]
      exact ⟨bot_ne_top, fun h => by simpa only [Ideal.mem_bot, mul_eq_zero] using h⟩
    · intro hle
      have hX : (X 0 : MvPolynomial (Fin (1 + 1)) (AlgebraicClosure (ZMod 2))) ∈
          homogeneousSubmodule (Fin (1 + 1)) (AlgebraicClosure (ZMod 2)) 1 :=
        isHomogeneous_X _ _
      have hirr : (X 0 : MvPolynomial (Fin (1 + 1)) (AlgebraicClosure (ZMod 2))) ∈
          HomogeneousIdeal.irrelevant
            (homogeneousSubmodule (Fin (1 + 1)) (AlgebraicClosure (ZMod 2))) := by
        rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
          DirectSum.decompose_of_mem_ne _ hX one_ne_zero]
      have h0 : (X 0 : MvPolynomial (Fin (1 + 1)) (AlgebraicClosure (ZMod 2))) ∈
          (⊥ : HomogeneousIdeal
            (homogeneousSubmodule (Fin (1 + 1)) (AlgebraicClosure (ZMod 2)))).toIdeal :=
        hle hirr
      rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h0
      exact X_ne_zero _ h0
  exact (inferInstance : IsEmpty (∅ : Scheme)).false (s.base p)
