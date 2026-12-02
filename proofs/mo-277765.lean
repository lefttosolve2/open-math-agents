import OMAStatements.S_mo_277765

open OMA.S_mo_277765

namespace OMA.Mo277765Proof

/-- Over a noetherian ring, `Hom(M, N)` of finite modules is finite: it embeds into `N^k`
by evaluation at generators of `M`. -/
theorem hom_finite (R M N : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Module.Finite R (M →ₗ[R] N) := by
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let ev : (M →ₗ[R] N) →ₗ[R] (Fin k → N) :=
    { toFun := fun f i => f (g i)
      map_add' := fun f f' => by ext i; simp
      map_smul' := fun r f => by ext i; simp }
  have hinj : Function.Injective ev := by
    intro f f' h
    apply LinearMap.ext_on_range hg
    intro i
    exact congrFun h i
  have : IsNoetherian R (M →ₗ[R] N) := isNoetherian_of_injective ev hinj
  infer_instance

theorem embed (R M N : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hcog : ∀ m : M, m ≠ 0 → ∃ f : M →ₗ[R] N, f m ≠ 0) :
    ∃ (k : ℕ) (Φ : M →ₗ[R] (Fin k → N)), Function.Injective Φ := by
  have := hom_finite R M N
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M →ₗ[R] N)
  refine ⟨k, LinearMap.pi fun i => s i, ?_⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro m hm
  by_contra hne
  obtain ⟨f, hf⟩ := hcog m hne
  have hall : ∀ i, s i m = 0 := fun i => by
    have := congrFun (LinearMap.mem_ker.1 hm) i
    simpa using this
  -- evaluation at `m` kills the span of the `s i`, which is everything
  let evm : (M →ₗ[R] N) →ₗ[R] N := LinearMap.applyₗ m
  have hker : Submodule.span R (Set.range s) ≤ LinearMap.ker evm := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hall i
  rw [hs] at hker
  exact hf (hker Submodule.mem_top)

end OMA.Mo277765Proof

open OMA.Mo277765Proof

theorem OMA.solution : type_of% @OMA.S_mo_277765.main := by
  refine ⟨ℤ, inferInstance, ?_, ?_⟩
  · intro h
    have hf := IsArtinianRing.isField_of_isDomain ℤ
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel (show (2 : ℤ) ≠ 0 by norm_num)
    omega
  · intro M N _ _ _ _ _ _ hcog
    exact embed ℤ M N hcog
