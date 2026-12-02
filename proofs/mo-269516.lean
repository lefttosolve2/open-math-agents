import OMAStatements.S_mo_269516
import Mathlib

open Polynomial OMA.S_mo_269516

theorem OMA.root269516 :
    (AdjoinRoot.root P) ^ 2 = AdjoinRoot.of P X ^ 4 + AdjoinRoot.of P X := by
  have h := AdjoinRoot.eval₂_root P
  have h' : (AdjoinRoot.root P) ^ 2 - AdjoinRoot.of P (X ^ 4 + X) = 0 := by
    have e : P.eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P)
        = (AdjoinRoot.root P) ^ 2 - AdjoinRoot.of P (X ^ 4 + X) := by
      show (X ^ 2 - C (X ^ 4 + X) : (ℂ[X])[X]).eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P) = _
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [← e]
    exact h
  rw [sub_eq_zero.1 h', map_add, map_pow]

theorem OMA.ideal269516 :
    Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} =
      Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
  have hX : AdjoinRoot.of P X = (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2))
      * (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2)) := by
    have h := OMA.root269516
    rw [map_pow]
    linear_combination -h
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : AdjoinRoot.root P ∈ Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} :=
      Ideal.subset_span (by simp)
    have h2 : AdjoinRoot.of P X ∈ Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} :=
      Ideal.subset_span (by simp)
    rw [map_pow]
    exact Ideal.sub_mem _ h1 (Ideal.pow_mem_of_mem _ h2 2 (by norm_num))
  · rw [Ideal.span_le]
    have hx : AdjoinRoot.of P X ∈ Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} := by
      have h3 : (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2))
          * (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2))
          ∈ Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} :=
        Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      rwa [← hX] at h3
    intro a ha
    rcases ha with rfl | rfl
    · exact hx
    · have hr : AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2) + AdjoinRoot.of P (X ^ 2)
          ∈ Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} := by
        refine Ideal.add_mem _ (Ideal.mem_span_singleton_self _) ?_
        have h7 := Ideal.pow_mem_of_mem _ hx 2 (by norm_num)
        rwa [← map_pow] at h7
      rwa [sub_add_cancel] at hr

theorem OMA.prime269516 :
    (Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P}).IsPrime := by
  have h0 : P.eval₂ (Polynomial.evalRingHom (0 : ℂ)) 0 = 0 := by
    rw [show P = X ^ 2 - C (X ^ 4 + X) from rfl, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    simp
  have hker : Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P}
      = RingHom.ker (AdjoinRoot.lift (Polynomial.evalRingHom (0 : ℂ)) 0 h0) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro a ha
      rcases ha with rfl | rfl
      · show AdjoinRoot.lift (Polynomial.evalRingHom (0 : ℂ)) 0 h0 (AdjoinRoot.of P X) = 0
        rw [AdjoinRoot.lift_of]
        simp
      · show AdjoinRoot.lift (Polynomial.evalRingHom (0 : ℂ)) 0 h0 (AdjoinRoot.root P) = 0
        rw [AdjoinRoot.lift_root]
    · intro a ha
      rw [RingHom.mem_ker] at ha
      have hxI : Ideal.Quotient.mk (Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P})
          (AdjoinRoot.of P X) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
      have hrI : Ideal.Quotient.mk (Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P})
          (AdjoinRoot.root P) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
      have hcomp : (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P})).comp
            (AdjoinRoot.mk P)
          = (((Ideal.Quotient.mk (Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P})).comp
              (AdjoinRoot.of P)).comp Polynomial.C).comp
            (Polynomial.eval₂RingHom (Polynomial.evalRingHom (0 : ℂ)) 0) := by
        apply Polynomial.ringHom_ext
        · intro c
          have hin : ((Ideal.Quotient.mk (Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P})).comp
                (AdjoinRoot.of P))
              = (((Ideal.Quotient.mk (Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P})).comp
                (AdjoinRoot.of P)).comp Polynomial.C).comp (Polynomial.evalRingHom (0 : ℂ)) := by
            apply Polynomial.ringHom_ext
            · intro z
              simp
            · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X]
              rw [hxI]
              simp
          have h5 := RingHom.congr_fun hin c
          simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            AdjoinRoot.mk_C] at h5 ⊢
          exact h5
        · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
            AdjoinRoot.mk_X]
          rw [hrI]
          simp
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
      have h6 := RingHom.congr_fun hcomp p
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom] at h6
      rw [AdjoinRoot.lift_mk] at ha
      rw [ha] at h6
      rw [← Ideal.Quotient.eq_zero_iff_mem, h6]
      simp
  rw [hker]
  exact RingHom.ker_isPrime _

theorem OMA.solution : type_of% @OMA.S_mo_269516.main := by
  refine ⟨?_, OMA.ideal269516⟩
  have hne : AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2) ≠ 0 := by
    have hmk : AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)
        = AdjoinRoot.mk P (X - C (X ^ 2)) := by
      rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    rw [hmk]
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    · exact Polynomial.X_sub_C_ne_zero _
    · rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow_sub_C]
      norm_num
  rw [← Ideal.span_singleton_prime hne, OMA.ideal269516]
  exact OMA.prime269516
