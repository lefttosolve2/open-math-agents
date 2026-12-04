import OMAStatements.S_mo_372590

namespace OMA.P_mo_372590

open OMA.S_mo_372590
open scoped TensorProduct BigOperators

theorem solution : type_of% @OMA.S_mo_372590.main := by
  intro R M _ _ _ _
  constructor
  · rintro ⟨B, _, hbij⟩
    let eB : M ≃ₗ[R] Module.Dual R M := LinearEquiv.ofBijective B hbij
    exact ⟨eB.rTensor M ≪≫ₗ Module.Invertible.linearEquiv R M⟩
  · rintro ⟨e⟩
    let B : M →ₗ[R] M →ₗ[R] R := TensorProduct.curry e.toLinearMap
    -- Step 1: B is bijective via Module.Invertible.bijective_curry!
    have hbij : Function.Bijective B := Module.Invertible.bijective_curry e
    -- Step 2: B is symmetric!
    -- First show every endomorphism of M is scalar multiplication: ∀ φ : M →ₗ[R] M, ∃ c : R, φ = c • id!
    let ev : Module.Dual R M ⊗[R] M ≃ₗ[R] R := Module.Invertible.linearEquiv R M
    let ev_swap : M ⊗[R] Module.Dual R M ≃ₗ[R] R :=
      TensorProduct.comm R M (Module.Dual R M) ≪≫ₗ ev
    have hend_scalar : ∀ φ : M →ₗ[R] M, ∃ c : R, φ = c • LinearMap.id := by
      intro φ
      let φ' : R ⊗[R] M →ₗ[R] R ⊗[R] M :=
        (TensorProduct.lid R M).symm.toLinearMap ∘ₗ φ ∘ₗ (TensorProduct.lid R M).toLinearMap
      obtain ⟨ψ, hψ⟩ := (Module.Invertible.rTensorEquiv R R ev_swap).surjective φ'
      refine ⟨ψ 1, ?_⟩
      ext m
      have h1 := LinearMap.congr_fun hψ (1 ⊗ₜ[R] m)
      have h2 := congrArg (TensorProduct.lid R M) h1
      simpa [φ', Module.Invertible.rTensorEquiv] using h2.symm
    -- Define the bilinear evaluation map Φ : Dual R M ⊗ M →ₗ (M →ₗ M) sending f ⊗ y ↦ (x ↦ f x • y)
    let Φ : Module.Dual R M ⊗[R] M →ₗ[R] (M →ₗ[R] M) :=
      TensorProduct.lift
        { toFun := fun f =>
            { toFun := fun y => f.smulRight y
              map_add' := fun y₁ y₂ => by ext x; simp [smul_add]
              map_smul' := fun r y => by ext x; dsimp; rw [smul_comm] }
          map_add' := fun f₁ f₂ => by ext y x; simp [add_smul]
          map_smul' := fun r f => by ext y x; simp [mul_smul] }
    let u : Module.Dual R M ⊗[R] M := ev.symm 1
    obtain ⟨c, hc⟩ := hend_scalar (Φ u)
    -- For every f ∈ Dual R M and x, y ∈ M: f x • y = (f y * c) • x!
    have hfx : ∀ (f : Module.Dual R M) (x y : M), f x • y = (f y * c) • x := by
      intro f x y
      have hfy : f ⊗ₜ[R] y = f y • u := by
        apply ev.injective
        simp [u, ev, Module.Invertible.linearEquiv]
      have h1 : Φ (f ⊗ₜ[R] y) = f y • Φ u := by rw [hfy, map_smul]
      have h2 := LinearMap.congr_fun h1 x
      rw [hc] at h2
      simpa [Φ, mul_smul] using h2
    -- Prove c = 1 using our nilpotent-radical argument on a = 1 - c!
    have hc1 : c = 1 := by
      let a : R := 1 - c
      -- For every f : Dual R M and m : M, a * (f m)^2 = 0!
      have ha_sq : ∀ (f : Module.Dual R M) (m : M), a * (f m) ^ 2 = 0 := by
        intro f m
        have h1 := hfx f m m
        have h2 := congrArg f h1
        simp only [map_smul, smul_eq_mul] at h2
        dsimp only [a]
        rw [sq]
        linear_combination h2
      -- Write u as a finite sum of pure tensors ∑ i ∈ s, f i ⊗ m i with ∑ f i (m i) = 1!
      have hsum_ann : ∀ (z : Module.Dual R M ⊗[R] M), ∃ k : ℕ, a * (ev z) ^ k = 0 := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => exact ⟨1, by simp⟩
        | tmul f m =>
          refine ⟨2, ?_⟩
          simpa [ev, Module.Invertible.linearEquiv] using ha_sq f m
        | add z₁ z₂ ih₁ ih₂ =>
          obtain ⟨k₁, hk₁⟩ := ih₁
          obtain ⟨k₂, hk₂⟩ := ih₂
          refine ⟨k₁ + k₂, ?_⟩
          rw [map_add, add_pow, Finset.mul_sum]
          refine Finset.sum_eq_zero fun j hj => ?_
          by_cases hjk : k₁ ≤ j
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk
            calc a * (ev z₁ ^ (k₁ + r) * ev z₂ ^ (k₁ + k₂ - (k₁ + r)) * (k₁ + k₂).choose (k₁ + r))
                = (a * ev z₁ ^ k₁) * (ev z₁ ^ r * ev z₂ ^ (k₁ + k₂ - (k₁ + r)) * (k₁ + k₂).choose (k₁ + r)) := by
                  rw [pow_add]; ring
              _ = 0 := by rw [hk₁, zero_mul]
          · have hle2 : k₂ ≤ k₁ + k₂ - j := by omega
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle2
            rw [hr]
            calc a * (ev z₁ ^ j * ev z₂ ^ (k₂ + r) * (k₁ + k₂).choose j)
                = (a * ev z₂ ^ k₂) * (ev z₁ ^ j * ev z₂ ^ r * (k₁ + k₂).choose j) := by
                  rw [pow_add]; ring
              _ = 0 := by rw [hk₂, zero_mul]
      obtain ⟨k, hk⟩ := hsum_ann u
      have hevu : ev u = 1 := ev.apply_symm_apply 1
      rw [hevu, one_pow, mul_one] at hk
      exact (sub_eq_zero.mp hk).symm
    -- Now f x • y = f y • x for all f, x, y, and Φ u = id!
    have hswap : ∀ (f : Module.Dual R M) (x y : M), f x • y = f y • x := fun f x y => by
      have := hfx f x y; rwa [hc1, mul_one] at this
    have hΦu : Φ u = LinearMap.id := by rw [hc, hc1, one_smul]
    -- Show x ⊗ₜ y = y ⊗ₜ x in M ⊗[R] M for all x, y : M!
    have htmul_comm : ∀ x y : M, x ⊗ₜ[R] y = y ⊗ₜ[R] x := by
      intro x y
      -- Define ψ : Dual R M ⊗ M →ₗ M ⊗ M sending f ⊗ m ↦ (f x • m) ⊗ y = (f m • x) ⊗ y?
      -- Even cleaner: ψ₁(f ⊗ m) = (f x • m) ⊗ y and ψ₂(f ⊗ m) = m ⊗ (f x • y) = m ⊗ (f y • x) = (f y • m) ⊗ x!
      let ψ₁ : Module.Dual R M ⊗[R] M →ₗ[R] M ⊗[R] M :=
        TensorProduct.lift
          { toFun := fun f =>
              { toFun := fun m => (f x • m) ⊗ₜ[R] y
                map_add' := fun m₁ m₂ => by simp [smul_add, TensorProduct.add_tmul]
                map_smul' := fun r m => by
                  change (f x • (r • m)) ⊗ₜ[R] y = r • ((f x • m) ⊗ₜ[R] y)
                  rw [smul_comm, TensorProduct.smul_tmul'] }
            map_add' := fun f₁ f₂ => by ext m; simp [add_smul, TensorProduct.add_tmul]
            map_smul' := fun r f => by
              ext m
              change (((r • f) x) • m) ⊗ₜ[R] y = r • ((f x • m) ⊗ₜ[R] y)
              rw [LinearMap.smul_apply, smul_eq_mul, mul_smul, TensorProduct.smul_tmul'] }
      let ψ₂ : Module.Dual R M ⊗[R] M →ₗ[R] M ⊗[R] M :=
        TensorProduct.lift
          { toFun := fun f =>
              { toFun := fun m => (f y • m) ⊗ₜ[R] x
                map_add' := fun m₁ m₂ => by simp [smul_add, TensorProduct.add_tmul]
                map_smul' := fun r m => by
                  change (f y • (r • m)) ⊗ₜ[R] x = r • ((f y • m) ⊗ₜ[R] x)
                  rw [smul_comm, TensorProduct.smul_tmul'] }
            map_add' := fun f₁ f₂ => by ext m; simp [add_smul, TensorProduct.add_tmul]
            map_smul' := fun r f => by
              ext m
              change (((r • f) y) • m) ⊗ₜ[R] x = r • ((f y • m) ⊗ₜ[R] x)
              rw [LinearMap.smul_apply, smul_eq_mul, mul_smul, TensorProduct.smul_tmul'] }
      have hψ_eq : ψ₁ = ψ₂ := by
        apply TensorProduct.ext'
        intro f m
        simp only [ψ₁, ψ₂, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
        rw [TensorProduct.smul_tmul, hswap f x y, ← TensorProduct.smul_tmul]
      have h1 : ψ₁ u = (Φ u x) ⊗ₜ[R] y := by
        have hgen : ∀ z : Module.Dual R M ⊗[R] M, ψ₁ z = (Φ z x) ⊗ₜ[R] y := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul f m => simp [ψ₁, Φ]
          | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂, TensorProduct.add_tmul]
        exact hgen u
      have h2 : ψ₂ u = (Φ u y) ⊗ₜ[R] x := by
        have hgen : ∀ z : Module.Dual R M ⊗[R] M, ψ₂ z = (Φ z y) ⊗ₜ[R] x := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul f m => simp [ψ₂, Φ]
          | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂, TensorProduct.add_tmul]
        exact hgen u
      have heq := congrArg (fun φ => φ u) hψ_eq
      rw [h1, h2, hΦu] at heq
      simpa using heq
    refine ⟨B, fun x y => ?_, hbij⟩
    simp only [B, TensorProduct.curry_apply, LinearEquiv.coe_toLinearMap]
    rw [htmul_comm x y]

end OMA.P_mo_372590

theorem OMA.solution : type_of% @OMA.S_mo_372590.main :=
  OMA.P_mo_372590.solution
