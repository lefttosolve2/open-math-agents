import OMAStatements.S_mo_374723
/-- Every clause is a direct quaternion computation: unit quaternions invert rotations, star swaps the two quotient relations and is a real-linear involution, and the remaining identities follow componentwise using spin w a = R * a. -/
theorem OMA.solution : type_of% @OMA.S_mo_374723.main := by
  open OMA.S_mo_374723 in
  refine ⟨?_, ?_, ?_⟩
  · intro P V _ _ act E hE
    have key : ∀ (q : U) (y : D), rot q (vec (star q.val * imag y * q.val)) = y := by
      intro q y
      have hz : imag (vec (star q.val * imag y * q.val)) = star q.val * imag y * q.val := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
        · simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> (try simp [imag, vec]); ring
        · rfl
        · rfl
        · rfl
      unfold rot
      rw [hz]
      have h2 : q.val * (star q.val * imag y * q.val) * star q.val =
          (q.val * star q.val) * imag y * (q.val * star q.val) := by
        simp only [mul_assoc]
      rw [h2, q.2.2, one_mul, mul_one]
      funext i
      fin_cases i <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · intro p q x
      rw [LinearEquiv.symm_apply_eq, hE, key, LinearEquiv.apply_symm_apply]
    · intro p
      exact LinearEquiv.symm_symm _
    · refine ⟨⟨Quot.lift (fun x => Quot.mk _ (x.1, star x.2)) ?_,
        Quot.lift (fun x => Quot.mk _ (x.1, star x.2)) ?_, ?_, ?_⟩, fun p a => rfl⟩
      · rintro ⟨p, a⟩ ⟨p', a'⟩ ⟨q, h⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Quot.sound ⟨q, by simp [star_mul]⟩
      · rintro ⟨p, a⟩ ⟨p', a'⟩ ⟨q, h⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Quot.sound ⟨q, by simp [star_mul]⟩
      · intro x
        induction x using Quot.ind
        simp
      · intro x
        induction x using Quot.ind
        simp
  · let C : H ≃ₗ[ℝ] H :=
      { toFun := star
        invFun := star
        map_add' := star_add
        map_smul' := fun r a => by simp
        left_inv := star_star
        right_inv := star_star }
    have hC : (C : H → H) = (LinearEquiv.toContinuousLinearEquiv C : H →L[ℝ] H) := rfl
    refine ⟨C, fun a => rfl, ?_, ?_, ?_⟩
    · rw [hC]
      exact (LinearEquiv.toContinuousLinearEquiv C : H →L[ℝ] H).contDiff
    · intro a d
      rw [hC, ContinuousLinearMap.fderiv]
      rfl
    · intro q a
      show star (q.val * a) = star a * star q.val
      rw [star_mul]
  · intro r s t
    dsimp only
    have spinEq : ∀ a : H, spin (omega r s t) a = rho r s t * a := by
      intro a
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp only [spin] <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> (try simp [omega, rho, I, J, K]) <;> ring
    have rightEq : ∀ a d : H, d - a * rho r s t = rightForm r s t a d := by
      intro a d
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> (try simp [rightForm, rho]) <;> ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> (try simp [imag, omega, rho, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) <;> ring
    · intro B
      constructor
      · intro h
        ext i j
        have := h j i
        fin_cases i <;> fin_cases j <;> simp [omega] at this ⊢ <;> linarith
      · rintro rfl i j
        fin_cases i <;> fin_cases j <;> simp [omega] <;> ring
    · intro a d
      refine ⟨?_, ?_, rightEq a d, ?_⟩
      · rw [spinEq]
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> (try simp [leftForm, rho]) <;> ring
      · rw [spinEq]
      · refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> simp [leftForm, rightForm] <;> ring
    · intro q dq a d
      have h1 : (a * q.val) * (star q.val * (rho r s t * q.val + dq)) =
          a * (rho r s t * q.val + dq) := by
        rw [mul_assoc, ← mul_assoc q.val, q.2.2, one_mul]
      rw [h1, ← rightEq, mul_add, sub_mul, mul_assoc]
      abel
    · intro φ
      constructor
      · intro h
        have h1 := h 1 0
        simp only [spinEq, zero_add, mul_one, star_zero, star_one, one_mul, zero_sub] at h1
        have h2 : φ = -star (rho r s t) := by rw [h1, neg_neg]
        rw [h2]
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> (try simp [rho])
      · rintro rfl a d
        rw [spinEq, star_add, star_mul, sub_eq_add_neg]
        congr 1
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> (try simp [rho]) <;> ring
    · constructor
      · intro h
        have hJ := congrArg QuaternionAlgebra.imI (h ⟨0, 0, 1, 0⟩ 0)
        have hK := congrArg QuaternionAlgebra.imI (h ⟨0, 0, 0, 1⟩ 0)
        have hK' := congrArg QuaternionAlgebra.imJ (h ⟨0, 0, 0, 1⟩ 0)
        simp [Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, leftForm, rightForm] at hJ hK hK'
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, rho] <;> linarith
      · intro h
        have hr := congrArg QuaternionAlgebra.imI h
        have hs := congrArg QuaternionAlgebra.imJ h
        have ht := congrArg QuaternionAlgebra.imK h
        simp [Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, rho] at hr hs ht
        subst hr hs ht
        intro a d
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [leftForm, rightForm]
