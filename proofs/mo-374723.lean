import OMAStatements.S_mo_374723

open OMA.S_mo_374723

namespace OMA.P_mo_374723

private lemma vec_imag (v : D) : vec (imag v) = v := by
  ext i
  fin_cases i <;> rfl

private lemma imag_vec_of_re_zero {a : H} (h : a.re = 0) : imag (vec a) = a := by
  ext <;> simp [imag, vec, h]

private lemma re_conj_imag (q : U) (v : D) : (star q.val * imag v * q.val).re = 0 := by
  simp
  simp [imag]
  ring

private lemma rot_inv (q : U) (v : D) :
    rot q (vec (star q.val * imag v * q.val)) = v := by
  unfold rot
  rw [imag_vec_of_re_zero (re_conj_imag q v)]
  have hmul : q.val * (star q.val * imag v * q.val) * star q.val = imag v := by
    calc
      q.val * (star q.val * imag v * q.val) * star q.val
          = (q.val * star q.val) * imag v * (q.val * star q.val) := by simp [mul_assoc]
      _ = 1 * imag v * 1 := by rw [q.prop.2]
      _ = imag v := by simp
  rw [hmul, vec_imag]

private def starLinearEquiv : H ≃ₗ[ℝ] H where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' r a := by simp

end OMA.P_mo_374723

theorem OMA.solution : type_of% @OMA.S_mo_374723.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro P V _ _ act E hE
    refine ⟨?_, ?_, ?_⟩
    · intro p q x
      apply (E (act p q)).injective
      rw [LinearEquiv.apply_symm_apply, hE, OMA.P_mo_374723.rot_inv, LinearEquiv.apply_symm_apply]
    · intro p
      rfl
    · refine ⟨{
        toFun := Quot.lift (fun x : P × H => Quot.mk (coRel act) (x.1, star x.2)) (by
          rintro ⟨p, a⟩ ⟨p', a'⟩ ⟨q, hq⟩
          apply Quot.sound
          refine ⟨q, ?_⟩
          rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
          simp [star_mul])
        invFun := Quot.lift (fun x : P × H => Quot.mk (frameRel act) (x.1, star x.2)) (by
          rintro ⟨p, a⟩ ⟨p', a'⟩ ⟨q, hq⟩
          apply Quot.sound
          refine ⟨q, ?_⟩
          rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
          simp [star_mul])
        left_inv := Quot.ind fun x => by
          change Quot.mk _ (x.1, star (star x.2)) = Quot.mk _ x
          rw [star_star]
        right_inv := Quot.ind fun x => by
          change Quot.mk _ (x.1, star (star x.2)) = Quot.mk _ x
          rw [star_star] }, ?_⟩
      intro p a
      rfl
  · let starCLM : H →L[ℝ] H :=
      LinearMap.mkContinuous OMA.P_mo_374723.starLinearEquiv.toLinearMap 1 fun a => by
        rw [one_mul]
        exact (Quaternion.norm_star a).le
    refine ⟨OMA.P_mo_374723.starLinearEquiv, fun _ => rfl, ?_, ?_, ?_⟩
    · exact starCLM.contDiff
    · intro a d
      change fderiv ℝ starCLM a d = star d
      rw [ContinuousLinearMap.fderiv]
      rfl
    · intro q a
      exact star_mul q.val a
  · intro r s t
    dsimp only
    have hspin : ∀ a d : H, d + spin (omega r s t) a = leftForm r s t a d ∧
        d + spin (omega r s t) a = d + rho r s t * a ∧
        d - a * rho r s t = rightForm r s t a d ∧
        star (leftForm r s t a d) = rightForm r s t (star a) (star d) := by
      intro a d
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (ext <;> ((try simp only [spin]); simp; simp [omega, I, J, K, rho, leftForm, rightForm]; ring))
    refine ⟨?_, ?_, hspin, ?_, ?_, ?_⟩
    · intro v
      ext <;> (simp; simp [imag, omega, rho, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
    · intro B
      constructor
      · intro hB
        ext i j
        have hij := hB j i
        fin_cases i <;> fin_cases j <;> simp [omega] at hij ⊢ <;> linarith
      · rintro rfl i j
        fin_cases i <;> fin_cases j <;> simp [omega] <;> ring
    · intro q dq a d
      have h1 : (a * q.val) * (star q.val * (rho r s t * q.val + dq)) =
          a * rho r s t * q.val + a * dq := by
        calc
          (a * q.val) * (star q.val * (rho r s t * q.val + dq))
              = a * (q.val * star q.val) * (rho r s t * q.val + dq) := by simp [mul_assoc]
          _ = a * 1 * (rho r s t * q.val + dq) := by rw [q.prop.2]
          _ = a * rho r s t * q.val + a * dq := by simp [mul_add, mul_assoc]
      rw [h1, ← (hspin a d).2.2.1]
      rw [sub_mul]
      abel
    · intro φ
      constructor
      · intro hφ
        have h := hφ 1 0
        rw [(hspin 1 0).2.1] at h
        have hR : star (rho r s t) = -rho r s t := by
          ext <;> (simp; try simp [rho])
        simp only [zero_add, mul_one, star_zero, star_one, one_mul, zero_sub, hR] at h
        exact neg_inj.mp h.symm
      · rintro rfl a d
        rw [(hspin a d).1, (hspin a d).2.2.2, ← (hspin (star a) (star d)).2.2.1]
    · constructor
      · intro h
        have hI := h I ⟨0, 0, 0, 0⟩
        have hJ := h J ⟨0, 0, 0, 0⟩
        have hI_imJ := congrArg QuaternionAlgebra.imJ hI
        have hI_imK := congrArg QuaternionAlgebra.imK hI
        have hJ_imK := congrArg QuaternionAlgebra.imK hJ
        simp [leftForm, rightForm, I, J] at hI_imJ hI_imK hJ_imK
        change rho r s t = ⟨0, 0, 0, 0⟩
        ext
        · rfl
        · dsimp [rho]; linarith
        · dsimp [rho]; linarith
        · dsimp [rho]; linarith
      · intro hR a d
        have hr : r = 0 := congrArg QuaternionAlgebra.imI hR
        have hs : s = 0 := congrArg QuaternionAlgebra.imJ hR
        have ht : t = 0 := congrArg QuaternionAlgebra.imK hR
        subst hr; subst hs; subst ht
        ext <;> simp [leftForm, rightForm]
