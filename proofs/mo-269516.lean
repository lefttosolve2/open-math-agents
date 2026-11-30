import OMAStatements.S_mo_269516

-- Problem: a prime element of ℂ[x][w], w² = x⁴ + x (MathOverflow 269516)
-- Upstream: formal-conjectures statements/mo-269516.lean (declaration OMA.S_mo_269516.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Let I = (w - x²). Since (w - x²)(w + x²) = x, both x and w lie in I. So the quotient map
-- R → R/I factors through φ : R → ℂ, (x, w) ↦ (0, 0), and I = ker φ is prime. The map
-- (x, w) ↦ (-1, 0) sends w - x² to -1, so w - x² ≠ 0.

namespace OMA.P269516

open OMA.S_mo_269516 Polynomial

noncomputable abbrev R := AdjoinRoot P

noncomputable abbrev w : R := AdjoinRoot.root P

noncomputable abbrev x : R := AdjoinRoot.of P X

noncomputable def φ : R →+* ℂ :=
  AdjoinRoot.lift (Polynomial.evalRingHom 0) 0 (by
    simp only [P, eval₂_sub, eval₂_X_pow, eval₂_C, coe_evalRingHom, eval_add, eval_pow, eval_X]
    norm_num)

noncomputable def ψ : R →+* ℂ :=
  AdjoinRoot.lift (Polynomial.evalRingHom (-1)) 0 (by
    simp only [P, eval₂_sub, eval₂_X_pow, eval₂_C, coe_evalRingHom, eval_add, eval_pow, eval_X]
    norm_num)

theorem rel : w ^ 2 = x ^ 4 + x := by
  have h := AdjoinRoot.eval₂_root P
  simp only [P, eval₂_sub, eval₂_X_pow, eval₂_C] at h
  have e : AdjoinRoot.of P (X ^ 4 + X) = x ^ 4 + x := by simp [x]
  rw [e] at h
  exact sub_eq_zero.1 h

theorem x_eq : x = (w - AdjoinRoot.of P (X ^ 2)) * (w + AdjoinRoot.of P (X ^ 2)) := by
  have e : AdjoinRoot.of P (X ^ 2) = x ^ 2 := by simp [x]
  rw [e]
  linear_combination -rel

theorem x_mem : x ∈ Ideal.span {w - AdjoinRoot.of P (X ^ 2)} := by
  rw [x_eq]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem w_mem : w ∈ Ideal.span {w - AdjoinRoot.of P (X ^ 2)} := by
  have e : w = (w - AdjoinRoot.of P (X ^ 2)) + x * x := by
    have e2 : AdjoinRoot.of P (X ^ 2) = x * x := by simp [x, sq]
    rw [e2]; ring
  have h := Ideal.add_mem _ (Ideal.mem_span_singleton_self (w - AdjoinRoot.of P (X ^ 2)))
    (Ideal.mul_mem_right x _ x_mem)
  rwa [← e] at h

theorem ker_le (r : R) (hr : φ r = 0) : r ∈ Ideal.span {w - AdjoinRoot.of P (X ^ 2)} := by
  set I := Ideal.span {w - AdjoinRoot.of P (X ^ 2)} with hI
  have key : (Ideal.Quotient.mk I).comp (AdjoinRoot.mk P) =
      (Ideal.Quotient.mk I).comp ((AdjoinRoot.of P).comp (Polynomial.C.comp
        (φ.comp (AdjoinRoot.mk P)))) := by
    apply Polynomial.ringHom_ext
    · intro a
      have h1 : ((Ideal.Quotient.mk I).comp (AdjoinRoot.mk P)).comp Polynomial.C =
          ((Ideal.Quotient.mk I).comp ((AdjoinRoot.of P).comp (Polynomial.C.comp
            (φ.comp (AdjoinRoot.mk P))))).comp Polynomial.C := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [φ]
        · simp only [RingHom.comp_apply, AdjoinRoot.mk_C, φ, AdjoinRoot.lift_of,
            coe_evalRingHom, eval_X, map_zero]
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact x_mem
      exact congrArg (fun F => F a) h1
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, φ, AdjoinRoot.lift_root, map_zero]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact w_mem
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective r
  have h := congrArg (fun F => F g) key
  simp only [RingHom.comp_apply] at h
  rw [hr] at h
  simp only [map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h

end OMA.P269516

open OMA.S_mo_269516 OMA.P269516 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_269516.main := by
  have hker : Ideal.span {w - AdjoinRoot.of P (X ^ 2)} = RingHom.ker φ := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show φ (w - AdjoinRoot.of P (X ^ 2)) = 0
      simp [φ]
    · intro r hr
      exact ker_le r hr
  have hne : w - AdjoinRoot.of P (X ^ 2) ≠ 0 := by
    intro h
    have := congrArg ψ h
    simp [ψ] at this
  refine ⟨(Ideal.span_singleton_prime hne).1 (hker ▸ RingHom.ker_isPrime φ), ?_⟩
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have e : AdjoinRoot.of P (X ^ 2) = x * x := by simp [x, sq]
    rw [e]
    exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl | rfl
    · exact x_mem
    · exact w_mem
