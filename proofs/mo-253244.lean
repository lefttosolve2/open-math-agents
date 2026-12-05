import OMAStatements.S_mo_253244
import Mathlib

/-!
In `A ⋊ B` the product is `(a₁, b₁) (a₂, b₂) = (a₁ ρ(b₁)(a₂), b₁ b₂)`. Commuting with `(a, 1)` and `(1, b)` gives
the two families of conditions, and conversely they give commutation with every `(a, b)`. For abelian `A`, `B`:
an isomorphism with `A × B` makes `A ⋊ B` commutative, which forces `ρ b a = a`; if the action is trivial,
`(a, b) ↦ (a, b)` is an isomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_253244.main := by
  constructor
  · intro A B _ _ ρ z
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun b => ?_⟩
      · have h0 := congrArg SemidirectProduct.left (h (SemidirectProduct.inl a))
        simpa using h0
      · have h1 := congrArg SemidirectProduct.left (h (SemidirectProduct.inr b))
        have h2 := congrArg SemidirectProduct.right (h (SemidirectProduct.inr b))
        exact ⟨by simpa using h1, by simpa using h2⟩
    · rintro ⟨h1, h2⟩ g
      ext
      · simp only [SemidirectProduct.mul_left]
        rw [(h2 g.right).1, h1 g.left]
      · simp only [SemidirectProduct.mul_right]
        exact (h2 g.right).2
  · intro A B _ _ ρ
    constructor
    · rintro ⟨e⟩ b a
      have hcomm : ∀ x y : A ⋊[ρ] B, x * y = y * x := fun x y =>
        e.injective (by rw [map_mul, map_mul, mul_comm])
      have h0 := congrArg SemidirectProduct.left
        (hcomm (SemidirectProduct.inr b) (SemidirectProduct.inl a))
      simpa using h0
    · intro h
      exact ⟨{ toFun := fun z => (z.left, z.right)
               invFun := fun p => ⟨p.1, p.2⟩
               left_inv := fun _ => rfl
               right_inv := fun _ => rfl
               map_mul' := fun z w => Prod.ext (by simp [h]) (by simp) }⟩
