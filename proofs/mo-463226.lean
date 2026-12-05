import OMAStatements.S_mo_463226
import Mathlib

namespace OMA.S_mo_463226

/-- The homomorphism sending every free generator to the all-ones vector. -/
def psi (k a : ℕ) : FreeGroup (Fin k) →* Multiplicative (Fin a → ℤ) :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (fun _ => (1 : ℤ)))

/-- The shear automorphism of the product. -/
def shear (k a : ℕ) : MulAut (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) where
  toFun x := (x.1, x.2 * psi k a x.1)
  invFun x := (x.1, x.2 * (psi k a x.1)⁻¹)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := Prod.ext rfl (by simp [mul_mul_mul_comm])

theorem shear_pow (k a n : ℕ) (x : FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) :
    (shear k a ^ n) x = (x.1, x.2 * psi k a x.1 ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MulAut.mul_apply, ih]
    exact Prod.ext rfl (by
      show x.2 * psi k a x.1 * psi k a x.1 ^ n = x.2 * psi k a x.1 ^ (n + 1)
      rw [pow_succ', mul_assoc])

/-- Automorphisms preserving the second coordinate. -/
def sndFix (k a : ℕ) : Subgroup (MulAut (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ))) where
  carrier := {θ | ∀ x, (θ x).2 = x.2}
  mul_mem' := fun {θ θ'} h h' x => by rw [MulAut.mul_apply, h, h']
  one_mem' := fun x => rfl
  inv_mem' := fun {θ} h x => by
    have := h (θ⁻¹ x)
    rw [MulAut.apply_inv_self] at this
    exact this.symm

theorem inn_le (k a : ℕ) :
    Inn (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) ≤ sndFix k a := by
  refine (Subgroup.closure_le _).2 ?_
  intro θ hθ
  obtain ⟨b, ⟨y, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hθ
  obtain ⟨c, rfl⟩ := isConj_iff.1 hc
  intro x
  have h : (c * MulAut.conj y * c⁻¹) x = c y * x * (c y)⁻¹ := by
    simp [MulAut.mul_apply, MulAut.conj_apply]
  rw [h]
  exact mul_inv_cancel_comm _ _

end OMA.S_mo_463226

open OMA.S_mo_463226

theorem OMA.solution : type_of% @OMA.S_mo_463226.main := by
  intro k a hk ha hfin
  obtain ⟨n, hn0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero
    (QuotientGroup.mk' (Inn (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ))) (shear k a))
  rw [← map_pow] at hn
  obtain ⟨p, ⟨⟨α, β⟩, rfl⟩, hp⟩ := hn
  have h1 : (prodAut _ _ (α, β))⁻¹ * shear k a ^ n ∈
      Inn (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) := QuotientGroup.eq.1 hp
  have h2 := inn_le k a h1 (FreeGroup.of ⟨0, hk⟩, 1)
  have h3 : shear k a ^ n =
      prodAut _ _ (α, β) * ((prodAut _ _ (α, β))⁻¹ * shear k a ^ n) := by
    rw [mul_inv_cancel_left]
  have h4 : ((shear k a ^ n) (FreeGroup.of ⟨0, hk⟩, 1)).2 = 1 := by
    rw [h3, MulAut.mul_apply]
    show β (((prodAut _ _ (α, β))⁻¹ * shear k a ^ n) (FreeGroup.of ⟨0, hk⟩, 1)).2 = 1
    rw [h2]
    exact map_one β
  rw [shear_pow] at h4
  have h5 : psi k a (FreeGroup.of ⟨0, hk⟩) ^ n = 1 := by simpa using h4
  have h6 : (n : ℤ) = 0 := by
    have h := congrArg
      (fun z : Multiplicative (Fin a → ℤ) => Multiplicative.toAdd z ⟨0, ha⟩) h5
    simpa [psi] using h
  omega
