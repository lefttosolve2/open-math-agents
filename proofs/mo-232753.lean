import OMAStatements.S_mo_232753

open SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_232753.main := by
  intro A N K _ _ _ α θ β γ h
  have hcomm (k : K) (n : N) (a : A) : β k (α n a) = α (γ k n) (β k a) := by
    have H := congrArg SemidirectProduct.left
      (map_mul (θ k) (⟨1, n⟩ : A ⋊[α] N) ⟨a, 1⟩)
    rw [mul_def, h, h, h] at H
    simpa using H
  let δ : (N ⋊[γ] K) →* MulAut A :=
    { toFun := fun x => α x.left * β x.right
      map_one' := by simp
      map_mul' := fun x y => by
        apply MulEquiv.ext
        intro a
        simp only [mul_left, mul_right, map_mul, MulAut.mul_apply]
        rw [hcomm] }
  let e : ((A ⋊[α] N) ⋊[θ] K) ≃* (A ⋊[δ] (N ⋊[γ] K)) :=
    { toFun := fun x => ⟨x.left.left, ⟨x.left.right, x.right⟩⟩
      invFun := fun x => ⟨⟨x.left, x.right.left⟩, x.right.right⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun ⟨⟨a, n⟩, k⟩ ⟨⟨a', n'⟩, k'⟩ => by
        rw [mul_def, h]
        rfl }
  exact ⟨δ, e, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
