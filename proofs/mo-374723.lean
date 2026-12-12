import OMAStatements.S_mo_374723
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_374723

namespace OMA.X374723

abbrev HH := Quaternion ℝ

def starL : HH ≃ₗ[ℝ] HH where
  toFun := star
  invFun := star
  map_add' := star_add
  map_smul' c a := by ext <;> simp
  left_inv := star_star
  right_inv := star_star

theorem imag_vec_of_re (z : HH) (hz : z.re = 0) : OMA.S_mo_374723.imag (OMA.S_mo_374723.vec z) = z := by
  ext <;> simp [OMA.S_mo_374723.imag, OMA.S_mo_374723.vec, hz]

theorem vec_imag (v : OMA.S_mo_374723.D) : OMA.S_mo_374723.vec (OMA.S_mo_374723.imag v) = v := by
  funext i; fin_cases i <;> rfl

theorem re_conj (q x : HH) (hx : x.re = 0) : (star q * x * q).re = 0 := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hx]
  ring

theorem re_conj' (q x : HH) (hx : x.re = 0) : (q * x * star q).re = 0 := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hx]
  ring

theorem imag_re (v : OMA.S_mo_374723.D) : (OMA.S_mo_374723.imag v).re = 0 := rfl

theorem rot_inv (q : OMA.S_mo_374723.U) (y : OMA.S_mo_374723.D) :
    OMA.S_mo_374723.rot q
      (OMA.S_mo_374723.vec (star q.val * OMA.S_mo_374723.imag y * q.val)) = y := by
  unfold OMA.S_mo_374723.rot
  rw [imag_vec_of_re _ (re_conj _ _ (imag_re y))]
  have h2 := q.2.2
  have : q.val * (star q.val * OMA.S_mo_374723.imag y * q.val) * star q.val =
      (q.val * star q.val) * OMA.S_mo_374723.imag y * (q.val * star q.val) := by
    simp only [mul_assoc]
  rw [this, h2, one_mul, mul_one, vec_imag]

theorem part1 : ∀ (P V : Type) [AddCommGroup V] [Module ℝ V]
      (act : P → OMA.S_mo_374723.U → P) (E : P → OMA.S_mo_374723.D ≃ₗ[ℝ] V),
      (∀ p q v, E (act p q) v = E p (OMA.S_mo_374723.rot q v)) →
      (∀ p q x, (E (act p q)).symm x =
        OMA.S_mo_374723.vec (star q.val * OMA.S_mo_374723.imag ((E p).symm x) * q.val)) ∧
      (∀ p, ((E p).symm).symm = E p) ∧
      (∃ F : Quot (OMA.S_mo_374723.frameRel act) ≃ Quot (OMA.S_mo_374723.coRel act),
        ∀ p a, F (Quot.mk _ (p,a)) = Quot.mk _ (p,star a)) := by
  intro P V _ _ act E hE
  refine ⟨?_, fun p => rfl, ?_⟩
  · intro p q x
    rw [LinearEquiv.symm_apply_eq, hE, rot_inv, LinearEquiv.apply_symm_apply]
  · let f : Quot (OMA.S_mo_374723.frameRel act) → Quot (OMA.S_mo_374723.coRel act) :=
      Quot.lift (fun x => Quot.mk _ (x.1, star x.2)) (by
        rintro ⟨p, a⟩ ⟨p', a'⟩ ⟨q, hq⟩
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        apply Quot.sound
        refine ⟨q, ?_⟩
        simp [star_mul])
    let g : Quot (OMA.S_mo_374723.coRel act) → Quot (OMA.S_mo_374723.frameRel act) :=
      Quot.lift (fun x => Quot.mk _ (x.1, star x.2)) (by
        rintro ⟨p, a⟩ ⟨p', a'⟩ ⟨q, hq⟩
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        apply Quot.sound
        refine ⟨q, ?_⟩
        simp [star_mul])
    refine ⟨⟨f, g, ?_, ?_⟩, fun p a => rfl⟩
    · intro x
      induction x using Quot.ind with
      | mk x => simp [f, g]
    · intro x
      induction x using Quot.ind with
      | mk x => simp [f, g]

theorem part2 : ∃ C : HH ≃ₗ[ℝ] HH, (∀ a, C a = star a) ∧ ContDiff ℝ ⊤ C ∧
      (∀ a d, fderiv ℝ C a d = star d) ∧
      ∀ (q : OMA.S_mo_374723.U) a, C (q.val * a) = C a * star q.val := by
  refine ⟨starL, fun a => rfl, ?_, ?_, ?_⟩
  · exact (LinearMap.toContinuousLinearMap (starL : HH →ₗ[ℝ] HH)).contDiff
  · intro a d
    have := (LinearMap.toContinuousLinearMap (starL : HH →ₗ[ℝ] HH)).fderiv (x := a)
    have h2 : (⇑starL : HH → HH) = ⇑(LinearMap.toContinuousLinearMap (starL : HH →ₗ[ℝ] HH)) := rfl
    rw [h2, this]
    rfl
  · intro q a
    show star (q.val * a) = star a * star q.val
    rw [star_mul]

end OMA.X374723

open Quaternion

namespace OMA.X374723

theorem IJ : OMA.S_mo_374723.I * OMA.S_mo_374723.J = OMA.S_mo_374723.K := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp [OMA.S_mo_374723.I, OMA.S_mo_374723.J, OMA.S_mo_374723.K]

theorem IK : OMA.S_mo_374723.I * OMA.S_mo_374723.K = -OMA.S_mo_374723.J := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg] <;> simp [OMA.S_mo_374723.I, OMA.S_mo_374723.J, OMA.S_mo_374723.K]

theorem JK : OMA.S_mo_374723.J * OMA.S_mo_374723.K = OMA.S_mo_374723.I := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp [OMA.S_mo_374723.I, OMA.S_mo_374723.J, OMA.S_mo_374723.K]

theorem spin_eq (r s t : ℝ) (a : HH) :
    OMA.S_mo_374723.spin (OMA.S_mo_374723.omega r s t) a = OMA.S_mo_374723.rho r s t * a := by
  simp only [OMA.S_mo_374723.spin, IJ, IK, JK]
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> simp [OMA.S_mo_374723.omega, OMA.S_mo_374723.rho,
    OMA.S_mo_374723.I, OMA.S_mo_374723.J, OMA.S_mo_374723.K,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem left_eq (r s t : ℝ) (a d : HH) :
    OMA.S_mo_374723.leftForm r s t a d = d + OMA.S_mo_374723.rho r s t * a := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> simp [OMA.S_mo_374723.leftForm, OMA.S_mo_374723.rho,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    QuaternionAlgebra.mk_mul_mk] <;> ring

theorem right_eq (r s t : ℝ) (a d : HH) :
    OMA.S_mo_374723.rightForm r s t a d = d - a * OMA.S_mo_374723.rho r s t := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> simp [OMA.S_mo_374723.rightForm, OMA.S_mo_374723.rho,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    QuaternionAlgebra.mk_mul_mk] <;> ring

theorem star_rho (r s t : ℝ) : star (OMA.S_mo_374723.rho r s t) = -OMA.S_mo_374723.rho r s t :=
  Quaternion.star_eq_neg.2 rfl

theorem comm_eq (r s t : ℝ) (v : OMA.S_mo_374723.D) :
    OMA.S_mo_374723.imag ((OMA.S_mo_374723.omega r s t).mulVec v) =
      OMA.S_mo_374723.rho r s t * OMA.S_mo_374723.imag v -
        OMA.S_mo_374723.imag v * OMA.S_mo_374723.rho r s t := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> simp [OMA.S_mo_374723.imag, OMA.S_mo_374723.omega, OMA.S_mo_374723.rho,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    QuaternionAlgebra.mk_mul_mk] <;> ring

theorem skew (r s t : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ i j, B j i + OMA.S_mo_374723.omega r s t i j = 0) ↔ B = OMA.S_mo_374723.omega r s t := by
  have hs : ∀ i j, OMA.S_mo_374723.omega r s t j i = -OMA.S_mo_374723.omega r s t i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_374723.omega] <;> ring
  constructor
  · intro h
    ext i j
    have := h j i
    rw [hs] at this
    linarith
  · rintro rfl i j
    rw [hs]; ring

theorem part3 : ∀ r s t : ℝ,
      let w := OMA.S_mo_374723.omega r s t
      let R := OMA.S_mo_374723.rho r s t
      (∀ v : OMA.S_mo_374723.D, OMA.S_mo_374723.imag (w.mulVec v) =
        R * OMA.S_mo_374723.imag v - OMA.S_mo_374723.imag v * R) ∧
      (∀ B : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ i j, B j i + w i j = 0) ↔ B = w) ∧
      (∀ a d : HH, d + OMA.S_mo_374723.spin w a = OMA.S_mo_374723.leftForm r s t a d ∧
        d + OMA.S_mo_374723.spin w a = d + R * a ∧
        d - a * R = OMA.S_mo_374723.rightForm r s t a d ∧
        star (OMA.S_mo_374723.leftForm r s t a d) =
          OMA.S_mo_374723.rightForm r s t (star a) (star d)) ∧
      (∀ (q : OMA.S_mo_374723.U) (dq a d : HH),
        (d * q.val + a * dq) - (a * q.val) * (star q.val * (R * q.val + dq)) =
          OMA.S_mo_374723.rightForm r s t a d * q.val) ∧
      (∀ φ : HH, (∀ a d : HH, star (d + OMA.S_mo_374723.spin w a) = star d - star a * φ) ↔ φ = R) ∧
      ((∀ a d : HH, OMA.S_mo_374723.leftForm r s t a d =
        OMA.S_mo_374723.rightForm (-r) (-s) (-t) a d) ↔ R = 0) := by
  intro r s t w R
  refine ⟨comm_eq r s t, skew r s t, ?_, ?_, ?_, ?_⟩
  · intro a d
    refine ⟨by rw [spin_eq, left_eq], by rw [spin_eq], by rw [right_eq], ?_⟩
    rw [left_eq, right_eq, star_add, star_mul, star_rho, mul_neg, sub_eq_add_neg]
  · intro q dq a d
    rw [right_eq]
    have hq := q.2.2
    have : a * q.val * (star q.val * (R * q.val + dq)) = a * (R * q.val + dq) := by
      rw [mul_assoc, ← mul_assoc q.val, hq, one_mul]
    rw [this]
    noncomm_ring
  · intro φ
    constructor
    · intro h
      have := h 1 0
      rw [spin_eq, star_add, star_mul, star_rho, star_zero, star_one, zero_add, zero_sub,
        one_mul, one_mul] at this
      exact (neg_inj.1 this).symm
    · rintro rfl a d
      rw [spin_eq, star_add, star_mul, star_rho, mul_neg, sub_eq_add_neg]
  · constructor
    · intro h
      have h1 := h OMA.S_mo_374723.I 0
      have h2 := h OMA.S_mo_374723.J 0
      rw [left_eq, right_eq] at h1 h2
      have k1 := congrArg (fun x : HH => x.imK) h1
      have k2 := congrArg (fun x : HH => x.imJ) h1
      have k3 := congrArg (fun x : HH => x.imK) h2
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
        Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub] at k1 k2 k3
      simp [OMA.S_mo_374723.I, OMA.S_mo_374723.J, OMA.S_mo_374723.rho] at k1 k2 k3
      show OMA.S_mo_374723.rho r s t = 0
      apply Quaternion.ext <;> simp [OMA.S_mo_374723.rho] <;> linarith
    · intro h a d
      have hr : r = 0 := by simpa [R, OMA.S_mo_374723.rho] using congrArg QuaternionAlgebra.imI h
      have hs : s = 0 := by simpa [R, OMA.S_mo_374723.rho] using congrArg QuaternionAlgebra.imJ h
      have ht : t = 0 := by simpa [R, OMA.S_mo_374723.rho] using congrArg QuaternionAlgebra.imK h
      subst hr hs ht
      ext <;> simp [OMA.S_mo_374723.leftForm, OMA.S_mo_374723.rightForm]

end OMA.X374723

theorem OMA.solution : type_of% @OMA.S_mo_374723.main :=
  ⟨OMA.X374723.part1, OMA.X374723.part2, OMA.X374723.part3⟩
