import OMAStatements.S_mo_232753

-- Credit: @Oceanswave

/-!
# Regrouping iterated semidirect products (MathOverflow 232753)

When the outer action `θ : K →* MulAut (A ⋊[α] N)` preserves both factors via
`θ k ⟨a, n⟩ = ⟨β k a, γ k n⟩`, applying `map_mul` to `⟨1, n⟩ * ⟨a, 1⟩` yields the
compatibility identity `α (γ k n) (β k a) = β k (α n a)`. Consequently,
`δ ⟨n, k⟩ := α n * β k` defines a group homomorphism `(N ⋊[γ] K) →* MulAut A`,
and `⟨⟨a, n⟩, k⟩ ↦ ⟨a, ⟨n, k⟩⟩` is a multiplicative equivalence.
-/

namespace OMA.P_mo_232753

private lemma compat {A N K : Type} [Group A] [Group N] [Group K]
    {α : N →* MulAut A} {θ : K →* MulAut (A ⋊[α] N)}
    {β : K →* MulAut A} {γ : K →* MulAut N}
    (hθ : ∀ (k : K) (a : A) (n : N), θ k ⟨a, n⟩ = ⟨β k a, γ k n⟩)
    (k : K) (n : N) (a : A) :
    α (γ k n) (β k a) = β k (α n a) := by
  have hmul : (⟨1, n⟩ : A ⋊[α] N) * ⟨a, 1⟩ = ⟨α n a, n⟩ :=
    SemidirectProduct.ext (one_mul _) (mul_one _)
  have h1 : θ k ((⟨1, n⟩ : A ⋊[α] N) * ⟨a, 1⟩) = θ k ⟨1, n⟩ * θ k ⟨a, 1⟩ :=
    map_mul (θ k) _ _
  rw [hmul, hθ, hθ, hθ] at h1
  have h2 : β k (α n a) = β k 1 * α (γ k n) (β k a) :=
    congrArg SemidirectProduct.left h1
  rw [map_one, one_mul] at h2
  exact h2.symm

private def combinedAction {A N K : Type} [Group A] [Group N] [Group K]
    {α : N →* MulAut A} {θ : K →* MulAut (A ⋊[α] N)}
    {β : K →* MulAut A} {γ : K →* MulAut N}
    (hθ : ∀ (k : K) (a : A) (n : N), θ k ⟨a, n⟩ = ⟨β k a, γ k n⟩) :
    (N ⋊[γ] K) →* MulAut A where
  toFun x := α x.left * β x.right
  map_one' := by
    show α 1 * β 1 = 1
    rw [map_one, map_one, mul_one]
  map_mul' x y := MulEquiv.ext fun a => by
    change α (x.left * γ x.right y.left) (β (x.right * y.right) a) =
      α x.left (β x.right (α y.left (β y.right a)))
    rw [map_mul, map_mul]
    change α x.left (α (γ x.right y.left) (β x.right (β y.right a))) = _
    rw [compat hθ]

private def regroupEquiv {A N K : Type} [Group A] [Group N] [Group K]
    {α : N →* MulAut A} {θ : K →* MulAut (A ⋊[α] N)}
    {β : K →* MulAut A} {γ : K →* MulAut N}
    (hθ : ∀ (k : K) (a : A) (n : N), θ k ⟨a, n⟩ = ⟨β k a, γ k n⟩) :
    ((A ⋊[α] N) ⋊[θ] K) ≃* (A ⋊[combinedAction hθ] (N ⋊[γ] K)) where
  toFun x := ⟨x.left.left, ⟨x.left.right, x.right⟩⟩
  invFun y := ⟨⟨y.left, y.right.left⟩, y.right.right⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
  map_mul' := fun ⟨⟨a₁, n₁⟩, k₁⟩ ⟨⟨a₂, n₂⟩, k₂⟩ => by
    refine SemidirectProduct.ext ?_ (SemidirectProduct.ext ?_ rfl)
    · show ((⟨a₁, n₁⟩ : A ⋊[α] N) * θ k₁ ⟨a₂, n₂⟩).left = a₁ * α n₁ (β k₁ a₂)
      rw [hθ]
      rfl
    · show ((⟨a₁, n₁⟩ : A ⋊[α] N) * θ k₁ ⟨a₂, n₂⟩).right = n₁ * γ k₁ n₂
      rw [hθ]
      rfl

end OMA.P_mo_232753

theorem OMA.solution : type_of% @OMA.S_mo_232753.main := by
  intro A N K _ _ _ α θ β γ hθ
  exact ⟨OMA.P_mo_232753.combinedAction hθ, OMA.P_mo_232753.regroupEquiv hθ,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
