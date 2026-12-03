import OMAStatements.S_mo_269516

namespace OMA.X_mo_269516
open Polynomial OMA.S_mo_269516

theorem hw : (AdjoinRoot.root P) ^ 2 = AdjoinRoot.of P (X ^ 4 + X) := by
  have h := AdjoinRoot.mk_self (f := P)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  exact h

theorem hprod : (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) *
    (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2)) = AdjoinRoot.of P X := by
  have h := hw
  rw [map_add, map_pow] at h
  rw [map_pow]
  linear_combination h

theorem ideal_eq : Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} =
    Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    apply Ideal.sub_mem _ (Ideal.subset_span (by simp))
    rw [map_pow, pow_two]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have hx : AdjoinRoot.of P X ∈
        Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} := by
      rw [← hprod]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    refine ⟨hx, ?_⟩
    have hmem := Ideal.add_mem _ (Ideal.subset_span (Set.mem_singleton
      (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)))) (Ideal.mul_mem_left _ (AdjoinRoot.of P X) hx)
    have heq : AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2) +
        AdjoinRoot.of P X * AdjoinRoot.of P X = AdjoinRoot.root P := by
      rw [map_pow]; ring
    rw [heq] at hmem
    exact hmem

theorem hP : eval₂ (evalRingHom (0 : ℂ)) (0 : ℂ) P = 0 := by
  rw [P, eval₂_sub, eval₂_X_pow, eval₂_C]
  simp

noncomputable def φ : AdjoinRoot P →+* ℂ := AdjoinRoot.lift (evalRingHom (0 : ℂ)) (0 : ℂ) hP

theorem ker_eq : RingHom.ker φ = Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
  apply le_antisymm
  · intro r hr
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective r
    rw [RingHom.mem_ker, φ, AdjoinRoot.lift_mk, eval₂_at_zero] at hr
    simp only [coe_evalRingHom] at hr
    have h1 : AdjoinRoot.mk P q = AdjoinRoot.root P * AdjoinRoot.mk P q.divX +
        AdjoinRoot.of P (q.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add q]
      rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    set a := q.coeff 0
    have h2 : AdjoinRoot.of P a = AdjoinRoot.of P X * AdjoinRoot.of P a.divX := by
      conv_lhs => rw [← X_mul_divX_add a]
      rw [← coeff_zero_eq_eval_zero] at hr
      rw [hr, map_zero, add_zero, map_mul]
    rw [h1, h2]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · show φ (AdjoinRoot.of P X) = 0
      rw [φ, AdjoinRoot.lift_of]; simp
    · show φ (AdjoinRoot.root P) = 0
      rw [φ, AdjoinRoot.lift_root]

theorem ne_zero : AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2) ≠ 0 := by
  intro h
  have h1 := hprod
  rw [h, zero_mul] at h1
  have h2 : AdjoinRoot.mk P (C X) = 0 := by rw [AdjoinRoot.mk_C]; exact h1.symm
  rw [AdjoinRoot.mk_eq_zero] at h2
  have h3 := natDegree_le_of_dvd h2 (C_ne_zero.2 X_ne_zero)
  rw [natDegree_C, P, natDegree_X_pow_sub_C] at h3
  omega

theorem X_main :
    Prime (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) ∧
      Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} =
        Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
  refine ⟨?_, ideal_eq⟩
  rw [← Ideal.span_singleton_prime ne_zero, ideal_eq, ← ker_eq]
  exact RingHom.ker_isPrime φ

end OMA.X_mo_269516

theorem OMA.solution : type_of% @OMA.S_mo_269516.main := OMA.X_mo_269516.X_main
