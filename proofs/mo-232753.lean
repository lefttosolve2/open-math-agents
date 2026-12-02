import OMAStatements.S_mo_232753
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232753.main := by
  intro A N K _ _ _ α θ β γ hθ
  have key : ∀ (k : K) (n : N) (a : A), β k (α n a) = α (γ k n) (β k a) := by
    intro k n a
    have hm := map_mul (θ k) (⟨1, n⟩ : A ⋊[α] N) ⟨a, 1⟩
    have h1 : (⟨1, n⟩ : A ⋊[α] N) * ⟨a, 1⟩ = ⟨α n a, n⟩ := by
      ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
    rw [h1, hθ, hθ, hθ] at hm
    have hl := congrArg SemidirectProduct.left hm
    simpa [SemidirectProduct.mul_left] using hl
  have hc : ∀ k, α.comp (γ k).toMonoidHom = (MulAut.conj (β k)).toMonoidHom.comp α := by
    intro k
    ext n a
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      MulAut.mul_apply, MulAut.inv_apply]
    rw [key]
    simp
  refine ⟨SemidirectProduct.lift α β hc,
    { toFun := fun x => ⟨x.left.left, ⟨x.left.right, x.right⟩⟩
      invFun := fun y => ⟨⟨y.left, y.right.left⟩, y.right.right⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      map_mul' := ?_ }, ?_, ?_⟩
  · intro x y
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
      rw [hθ]
      simp [SemidirectProduct.lift]
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
      rw [hθ]
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
  · intro n k a
    simp [SemidirectProduct.lift]
  · intro a n k
    rfl
