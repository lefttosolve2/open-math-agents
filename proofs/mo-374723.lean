import OMAStatements.S_mo_374723

open OMA.S_mo_374723
noncomputable section

private lemma undo (q : U) (v : D) :
    vec (star q.val * imag (rot q v) * q.val) = v := by
  have hi : star (imag v) = -imag v := Quaternion.star_eq_neg.mpr rfl
  have hz : (q.val * imag v * star q.val).re = 0 := by
    apply Quaternion.star_eq_neg.mp
    simp only [star_mul, star_star, hi, neg_mul, mul_neg, mul_assoc]
  have he : imag (rot q v) = q.val * imag v * star q.val := by
    ext
    · exact hz.symm
    all_goals rfl
  rw [he, ← mul_assoc, ← mul_assoc, q.property.1, one_mul, mul_assoc,
    q.property.1, mul_one]
  funext i
  fin_cases i <;> rfl

private def flipSpin {P : Type} (x : P × H) : P × H := (x.1, star x.2)

private def bundleMap {P : Type} (act : P → U → P) :
    Quot (frameRel act) ≃ Quot (coRel act) where
  toFun := Quot.map flipSpin (by
    rintro a b ⟨q,rfl⟩
    exact ⟨q, by simp [flipSpin, star_mul]⟩)
  invFun := Quot.map flipSpin (by
    rintro a b ⟨q,rfl⟩
    exact ⟨q, by simp [flipSpin, star_mul]⟩)
  left_inv := by
    intro x
    induction x using Quot.inductionOn with
    | h a =>
      change Quot.mk _ (a.1, star (star a.2)) = Quot.mk _ a
      rw [star_star]
  right_inv := by
    intro x
    induction x using Quot.inductionOn with
    | h a =>
      change Quot.mk _ (a.1, star (star a.2)) = Quot.mk _ a
      rw [star_star]

private def conjugateSpin : H ≃ₗ[ℝ] H where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' := Quaternion.star_smul

private lemma cliff (r s t : ℝ) (a : H) :
    spin (omega r s t) a = rho r s t * a := by
  ext <;> simp [spin, omega, H] <;> simp [I,J,K,rho] <;> ring

private lemma leftCoord (r s t : ℝ) (a d : H) :
    d + rho r s t * a = leftForm r s t a d := by
  ext <;> simp [H,leftForm] <;> simp [rho] <;> ring

private lemma rightCoord (r s t : ℝ) (a d : H) :
    d - a * rho r s t = rightForm r s t a d := by
  ext <;> simp [H,rightForm] <;> simp [rho] <;> ring

private lemma transportSpin (r s t : ℝ) (a d : H) :
    star (d + spin (omega r s t) a) = star d - star a * rho r s t := by
  have h : star (rho r s t) = -rho r s t := Quaternion.star_eq_neg.mpr rfl
  rw [cliff,star_add,star_mul,h,mul_neg,sub_eq_add_neg]

private lemma rotationRate (r s t : ℝ) (v : D) :
    imag ((omega r s t).mulVec v) = rho r s t * imag v - imag v * rho r s t := by
  ext <;> simp [H] <;> simp [imag, omega, rho, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private lemma dualRate (r s t : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ i j, B j i + omega r s t i j = 0) ↔ B = omega r s t := by
  have h (i j : Fin 3) : omega r s t j i + omega r s t i j = 0 := by
    fin_cases i <;> fin_cases j <;> simp [omega]
  constructor
  · intro e
    ext i j
    exact add_right_cancel ((e j i).trans (h j i).symm)
  · rintro rfl
    exact h

private lemma wrongSign (r s t : ℝ) :
    (∀ a d : H, leftForm r s t a d = rightForm (-r) (-s) (-t) a d) ↔
      rho r s t = 0 := by
  constructor
  · intro h
    have e := congrArg (fun x : H => x.imK) (h I 0)
    have f := congrArg (fun x : H => x.imJ) (h I 0)
    have g := congrArg (fun x : H => x.imK) (h J 0)
    simp [leftForm,rightForm,I,J] at e f g
    have hr : r = 0 := by linarith
    have hs : s = 0 := by linarith
    have ht : t = 0 := by linarith
    rw [hr,hs,ht]
    rfl
  · intro h a d
    have hn : rho (-r) (-s) (-t) = -rho r s t := by
      ext
      · exact (neg_zero : -(0 : ℝ) = 0).symm
      all_goals rfl
    rw [← leftCoord, ← rightCoord, hn, h]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_374723.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro P V _ _ act E cover
    refine ⟨?_, fun _ => rfl, bundleMap act, fun _ _ => rfl⟩
    intro p q x
    obtain ⟨v,rfl⟩ := (E (act p q)).surjective x
    rw [LinearEquiv.symm_apply_apply, cover, LinearEquiv.symm_apply_apply, undo]
  · refine ⟨conjugateSpin, fun _ => rfl, conjugateSpin.toContinuousLinearEquiv.contDiff,
      ?_, fun q a => star_mul _ _⟩
    intro a d
    exact DFunLike.congr_fun (conjugateSpin.toContinuousLinearEquiv.toContinuousLinearMap.fderiv
      (x := a)) d
  · intro r s t
    refine ⟨rotationRate r s t, dualRate r s t, ?_, ?_, ?_, wrongSign r s t⟩
    · intro a d
      refine ⟨by rw [cliff,leftCoord], by rw [cliff], rightCoord r s t a d, ?_⟩
      rw [← leftCoord, ← cliff, transportSpin, rightCoord]
    · intro q dq a d
      rw [← rightCoord, ← mul_assoc (a * q.val), mul_assoc a q.val,
        q.property.2, mul_one, mul_add, ← mul_assoc, sub_mul]
      abel
    · intro φ
      constructor
      · intro h
        have he := h 1 0
        rw [transportSpin] at he
        simpa using he.symm
      · rintro rfl
        exact transportSpin r s t
