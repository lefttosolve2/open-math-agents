import OMAStatements.S_mo_269516
import Mathlib

open Polynomial OMA.S_mo_269516

lemma OMA.hlift0 : (P).eval₂ (Polynomial.evalRingHom (0 : ℂ)) (0 : ℂ) = 0 := by
  simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, coe_evalRingHom, eval_add, eval_pow,
    eval_X]
  norm_num

lemma OMA.hlift1 : (P).eval₂ (Polynomial.evalRingHom (-1 : ℂ)) (0 : ℂ) = 0 := by
  simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, coe_evalRingHom, eval_add, eval_pow,
    eval_X]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_269516.main := by
  have hw : AdjoinRoot.root P ^ 2 = AdjoinRoot.of P (X ^ 4 + X) := by
    have h := AdjoinRoot.eval₂_root P
    simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
    exact sub_eq_zero.mp h
  have hx : (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) *
      (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2)) = AdjoinRoot.of P X := by
    have e : (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) *
      (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2)) =
        AdjoinRoot.root P ^ 2 - AdjoinRoot.of P (X ^ 2) ^ 2 := by ring
    rw [e, hw, ← map_pow, ← map_sub]
    congr 1
    ring
  have hI : Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} =
        Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have e : AdjoinRoot.of P (X ^ 2) = AdjoinRoot.of P X * AdjoinRoot.of P X := by
        rw [← map_mul]; congr 1; ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      have hxm : AdjoinRoot.of P X ∈
          Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} := by
        rw [← hx]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      intro z hz
      rcases hz with rfl | rfl
      · exact hxm
      · have e : (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) +
            AdjoinRoot.of P X * AdjoinRoot.of P X = AdjoinRoot.root P := by
          rw [← map_mul]
          have : (X : ℂ[X]) * X = X ^ 2 := by ring
          rw [this]; ring
        have hmem := Ideal.add_mem _ (Ideal.subset_span (Set.mem_singleton _))
          (Ideal.mul_mem_left _ (AdjoinRoot.of P X) hxm)
        rw [e] at hmem
        exact hmem
  refine ⟨?_, hI⟩
  have hne : AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2) ≠ 0 := by
    intro h0
    have := congrArg (AdjoinRoot.lift (Polynomial.evalRingHom (-1 : ℂ)) (0 : ℂ) OMA.hlift1) h0
    simp [AdjoinRoot.lift_root, AdjoinRoot.lift_of] at this
  rw [← Ideal.span_singleton_prime hne, hI]
  have hker : Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} =
      RingHom.ker (AdjoinRoot.lift (Polynomial.evalRingHom (0 : ℂ)) (0 : ℂ) OMA.hlift0) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro z hz
      rcases hz with rfl | rfl
      · simp [RingHom.mem_ker, AdjoinRoot.lift_of]
      · simp [RingHom.mem_ker, AdjoinRoot.lift_root]
    · intro z hz
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
      have e : f = divX f * X + C (divX (f.coeff 0) * X + C ((f.coeff 0).coeff 0)) := by
        rw [divX_mul_X_add, divX_mul_X_add]
      have e2 : AdjoinRoot.mk P f = AdjoinRoot.mk P (divX f) * AdjoinRoot.root P +
          (AdjoinRoot.of P (divX (f.coeff 0)) * AdjoinRoot.of P X +
            AdjoinRoot.of P (C ((f.coeff 0).coeff 0))) := by
        conv_lhs => rw [e]
        simp only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      rw [RingHom.mem_ker, e2] at hz
      simp only [map_add, map_mul, AdjoinRoot.lift_root, AdjoinRoot.lift_of, mul_zero,
        Polynomial.coe_evalRingHom, eval_X, eval_C, zero_add] at hz
      rw [e2, hz]
      simp only [map_zero, add_zero]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  rw [hker]
  have hmax := RingHom.ker_isMaximal_of_surjective
    (AdjoinRoot.lift (Polynomial.evalRingHom (0 : ℂ)) (0 : ℂ) OMA.hlift0) (by
      intro c
      refine ⟨AdjoinRoot.of P (C c), ?_⟩
      simp [AdjoinRoot.lift_of])
  exact hmax.isPrime
