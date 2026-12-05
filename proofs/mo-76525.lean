import OMAStatements.S_mo_76525

namespace OMAAux

open MonoidAlgebra Matrix

theorem regMulVec {k G : Type} [Field k] [Group G] [Fintype G] [DecidableEq G]
    (u w : MonoidAlgebra k G) :
    (Matrix.of fun g h : G => u.coeff (g * h⁻¹)) *ᵥ (fun h => w.coeff h)
      = fun g => (u * w).coeff g := by
  funext g
  rw [coeff_mul_apply_right, Finsupp.sum_fintype _ _ (by simp)]
  simp [Matrix.mulVec, dotProduct]

theorem det_ne_zero_iff {k G : Type} [Field k] [Group G] [Fintype G] [DecidableEq G]
    (u : MonoidAlgebra k G) :
    (Matrix.of fun g h : G => u.coeff (g * h⁻¹)).det ≠ 0 ↔
      ∀ w : MonoidAlgebra k G, u * w = 0 → w = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  push Not
  constructor
  · intro h w hw
    have := h (fun g => w.coeff g)
    rw [OMAAux.regMulVec, hw] at this
    have h2 : (fun h => w.coeff h) = 0 := by
      by_contra hc
      exact this hc (by funext g; simp)
    rw [← coeff_eq_zero]
    ext g
    exact congrFun h2 g
  · intro h v hv hv0
    apply hv
    let w : MonoidAlgebra k G := coeffEquiv.symm (Finsupp.equivFunOnFinite.symm v)
    have hwv : (fun h => w.coeff h) = v := by
      funext g; simp [w]
    rw [← hwv, OMAAux.regMulVec] at hv0
    have : u * w = 0 := by
      rw [← coeff_eq_zero]; ext g; exact congrFun hv0 g
    rw [← hwv, h w this]; funext g; simp

end OMAAux

open MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_76525.main := by
  intro p _ G _ _ _ x
  have : Finite (MonoidAlgebra (ZMod p) G) := Finite.of_equiv _ coeffEquiv.symm
  simp_rw [OMAAux.det_ne_zero_iff]
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  simp only [Submodule.mem_bot]
  constructor
  · intro h y w hw
    obtain ⟨z, hz⟩ := h y
    have : z * (y * x + 1) = 1 := by rw [sub_eq_zero] at hz; rw [mul_add, mul_one, ← mul_assoc]; exact hz
    have := IsUnit.of_mul_eq_one_right z this
    exact (this.mul_right_eq_zero).1 hw
  · intro h y
    have hinj : Function.Injective (fun w : MonoidAlgebra (ZMod p) G => (y * x + 1) * w) := by
      intro a b hab
      have := h y (a - b) (by simp only at hab; rw [mul_sub, hab, sub_self])
      exact sub_eq_zero.1 this
    obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective.1 hinj) 1
    have hu := IsUnit.of_mul_eq_one w hw
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    exact ⟨v, by rw [sub_eq_zero, ← hv, mul_add, mul_one, ← mul_assoc]⟩
