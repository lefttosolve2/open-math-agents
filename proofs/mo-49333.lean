import OMAStatements.S_mo_49333
import Mathlib

/-!
The example: H is the algebra of functions on Z/3 with Delta f (x, y) = f (x + y),
epsilon = evaluation at 0, S f = f o neg, alpha = beta = 1, R = 1, and the associator
Phi (a, b, c) = 2 ^ kappa a b c where kappa is the coboundary of the symmetric 2-cochain equal
to 1 at (1, 1) and 0 elsewhere. Every axiom is checked through the characters (evaluations
at points) of the tensor powers, which separate points (dual of the tensor product basis);
the cocycle identities for kappa are checked by `decide`.
-/

open TensorProduct in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_49333.main := by
  obtain ⟨κ, hpent, hhexL, hhexR, hκ0, hκap, hκai, hκ112⟩ : ∃ κ : Fin 3 → Fin 3 → Fin 3 → ℤ,
      (∀ x y z t, κ y z t + κ x (y + z) t + κ x y z = κ x y (z + t) + κ (x + y) z t) ∧
      (∀ x y z, κ z x y + -κ x z y + κ x y z = 0) ∧
      (∀ x y z, -κ y z x + κ y x z + -κ x y z = 0) ∧
      (∀ x z, κ x 0 z = 0) ∧ (∀ p, κ p (-p) p = 0) ∧ (∀ p, κ (-p) p (-p) = 0) ∧
      κ 1 1 2 = -1 :=
    ⟨fun a b c => if (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 1) then -1
      else if (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 1) then 1 else 0, by decide +kernel⟩
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  let _ : Semiring (((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)) :=
    Algebra.TensorProduct.instSemiring
  let _ : Algebra ℚ (((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)) :=
    Algebra.TensorProduct.instAlgebra
  let _ : Semiring ((((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)) :=
    Algebra.TensorProduct.instSemiring
  let _ : Algebra ℚ ((((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)) :=
    Algebra.TensorProduct.instAlgebra
  have hsingle : ∀ i j : Fin 3, (Pi.single j (1 : ℚ) : Fin 3 → ℚ) i = if i = j then 1 else 0 :=
    fun i j => by rw [Pi.single_apply]
  -- characters
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin 3 → ((Fin 3 → ℚ) →ₐ[ℚ] ℚ), ∀ i f, χ i f = f i :=
    ⟨fun i => Pi.evalAlgHom ℚ (fun _ : Fin 3 => ℚ) i, fun _ _ => rfl⟩
  obtain ⟨ψ₂, hψ₂⟩ : ∃ ψ : Fin 3 × Fin 3 → ((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) →ₐ[ℚ] ℚ),
      ∀ p (u v : Fin 3 → ℚ), ψ p (u ⊗ₜ[ℚ] v) = u p.1 * v p.2 :=
    ⟨fun p => Algebra.TensorProduct.productMap (χ p.1) (χ p.2), fun p u v => by
      simp only [Algebra.TensorProduct.productMap_apply_tmul, hχ]⟩
  obtain ⟨ψ₃, hψ₃⟩ : ∃ ψ : (Fin 3 × Fin 3) × Fin 3 →
      (((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ) →ₐ[ℚ] ℚ),
      ∀ p (w : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) (v : Fin 3 → ℚ),
        ψ p (w ⊗ₜ[ℚ] v) = ψ₂ p.1 w * v p.2 :=
    ⟨fun p => Algebra.TensorProduct.productMap (ψ₂ p.1) (χ p.2), fun p w v => by
      simp only [Algebra.TensorProduct.productMap_apply_tmul, hχ]⟩
  obtain ⟨ψ₄, hψ₄⟩ : ∃ ψ : ((Fin 3 × Fin 3) × Fin 3) × Fin 3 →
      ((((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ) →ₐ[ℚ] ℚ),
      ∀ p (w : ((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)) (v : Fin 3 → ℚ),
        ψ p (w ⊗ₜ[ℚ] v) = ψ₃ p.1 w * v p.2 :=
    ⟨fun p => Algebra.TensorProduct.productMap (ψ₃ p.1) (χ p.2), fun p w v => by
      simp only [Algebra.TensorProduct.productMap_apply_tmul, hχ]⟩
  have hψ₂' : ∀ x y (u v : Fin 3 → ℚ), ψ₂ (x, y) (u ⊗ₜ[ℚ] v) = u x * v y :=
    fun x y => hψ₂ (x, y)
  have hψ₃' : ∀ x y z (w : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) (v : Fin 3 → ℚ),
      ψ₃ ((x, y), z) (w ⊗ₜ[ℚ] v) = ψ₂ (x, y) w * v z := fun x y z => hψ₃ ((x, y), z)
  have hψ₄' : ∀ x y z t (w : ((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ))
      (v : Fin 3 → ℚ), ψ₄ (((x, y), z), t) (w ⊗ₜ[ℚ] v) = ψ₃ ((x, y), z) w * v t :=
    fun x y z t => hψ₄ (((x, y), z), t)
  -- the characters are dual to the tensor product bases
  have D : ∀ (A : Type) [AddCommMonoid A] [Module ℚ A] (ι : Type) [DecidableEq ι] (b : ι → A)
      (ψ : ι → A → ℚ) (ψ' : ι × Fin 3 → A ⊗[ℚ] (Fin 3 → ℚ) → ℚ)
      (b' : ι × Fin 3 → A ⊗[ℚ] (Fin 3 → ℚ)),
      (∀ p w (v : Fin 3 → ℚ), ψ' p (w ⊗ₜ[ℚ] v) = ψ p.1 w * v p.2) →
      (∀ q, b' q = b q.1 ⊗ₜ[ℚ] (Pi.single q.2 (1 : ℚ) : Fin 3 → ℚ)) →
      (∀ i j, ψ i (b j) = if i = j then 1 else 0) →
      ∀ p q, ψ' p (b' q) = if p = q then 1 else 0 := by
    intro A _ _ ι _ b ψ ψ' b' h1 h2 h3 p q
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    rw [h2, h1, h3, hsingle]
    split_ifs <;> simp_all
  have K : ∀ (A : Type) [AddCommMonoid A] [Module ℚ A] (ι : Type) [DecidableEq ι]
      (B : Module.Basis ι ℚ A) (ψ : ι → A →ₗ[ℚ] ℚ),
      (∀ i j, ψ i (B j) = if i = j then 1 else 0) → ∀ i z, B.repr z i = ψ i z := by
    intro A _ _ ι _ B ψ hψ i z
    have h : (Finsupp.lapply i : (ι →₀ ℚ) →ₗ[ℚ] ℚ).comp B.repr.toLinearMap = ψ i :=
      B.ext (fun j => by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, B.repr_self, Finsupp.lapply_apply,
          Finsupp.single_apply, hψ]
        exact if_congr eq_comm rfl rfl)
    exact LinearMap.congr_fun h z
  -- level 2
  obtain ⟨B₂, hB₂⟩ : ∃ B : Module.Basis (Fin 3 × Fin 3) ℚ ((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)),
      ∀ q, B q = (Pi.single q.1 (1 : ℚ) : Fin 3 → ℚ) ⊗ₜ[ℚ] (Pi.single q.2 (1 : ℚ) : Fin 3 → ℚ) :=
    ⟨(Pi.basisFun ℚ (Fin 3)).tensorProduct (Pi.basisFun ℚ (Fin 3)), fun q => by
      rw [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, Pi.basisFun_apply]⟩
  have D₂ : ∀ p q, ψ₂ p (B₂ q) = if p = q then 1 else 0 :=
    D (Fin 3 → ℚ) (Fin 3) (fun j => (Pi.single j (1 : ℚ) : Fin 3 → ℚ)) (fun i u => u i)
      (fun p z => ψ₂ p z) B₂ hψ₂ hB₂ hsingle
  have K₂ : ∀ i z, B₂.repr z i = ψ₂ i z := K _ _ B₂ (fun p => (ψ₂ p).toLinearMap) D₂
  have inj₂ : ∀ X Y : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ), (∀ p, ψ₂ p X = ψ₂ p Y) → X = Y :=
    fun X Y h => B₂.ext_elem_iff.2 (fun i => by rw [K₂, K₂]; exact h i)
  have ev₂ : ∀ (g : Fin 3 × Fin 3 → ℚ) p, ψ₂ p (B₂.equivFun.symm g) = g p := fun g p => by
    rw [← K₂, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  -- level 3
  obtain ⟨B₃, hB₃⟩ : ∃ B : Module.Basis ((Fin 3 × Fin 3) × Fin 3) ℚ
      (((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)),
      ∀ q, B q = B₂ q.1 ⊗ₜ[ℚ] (Pi.single q.2 (1 : ℚ) : Fin 3 → ℚ) :=
    ⟨B₂.tensorProduct (Pi.basisFun ℚ (Fin 3)), fun q => by
      rw [Module.Basis.tensorProduct_apply', Pi.basisFun_apply]⟩
  have D₃ : ∀ p q, ψ₃ p (B₃ q) = if p = q then 1 else 0 :=
    D ((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) (Fin 3 × Fin 3) B₂ (fun i z => ψ₂ i z)
      (fun p z => ψ₃ p z) B₃ hψ₃ hB₃ D₂
  have K₃ : ∀ i z, B₃.repr z i = ψ₃ i z := K _ _ B₃ (fun p => (ψ₃ p).toLinearMap) D₃
  have inj₃ : ∀ X Y : ((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ),
      (∀ p, ψ₃ p X = ψ₃ p Y) → X = Y :=
    fun X Y h => B₃.ext_elem_iff.2 (fun i => by rw [K₃, K₃]; exact h i)
  have ev₃ : ∀ (g : (Fin 3 × Fin 3) × Fin 3 → ℚ) p, ψ₃ p (B₃.equivFun.symm g) = g p :=
    fun g p => by rw [← K₃, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  -- level 4
  obtain ⟨B₄, hB₄⟩ : ∃ B : Module.Basis (((Fin 3 × Fin 3) × Fin 3) × Fin 3) ℚ
      ((((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)),
      ∀ q, B q = B₃ q.1 ⊗ₜ[ℚ] (Pi.single q.2 (1 : ℚ) : Fin 3 → ℚ) :=
    ⟨B₃.tensorProduct (Pi.basisFun ℚ (Fin 3)), fun q => by
      rw [Module.Basis.tensorProduct_apply', Pi.basisFun_apply]⟩
  have D₄ : ∀ p q, ψ₄ p (B₄ q) = if p = q then 1 else 0 :=
    D (((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)) ((Fin 3 × Fin 3) × Fin 3) B₃
      (fun i z => ψ₃ i z) (fun p z => ψ₄ p z) B₄ hψ₄ hB₄ D₃
  have K₄ : ∀ i z, B₄.repr z i = ψ₄ i z := K _ _ B₄ (fun p => (ψ₄ p).toLinearMap) D₄
  have inj₄ : ∀ X Y : (((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ),
      (∀ p, ψ₄ p X = ψ₄ p Y) → X = Y :=
    fun X Y h => B₄.ext_elem_iff.2 (fun i => by rw [K₄, K₄]; exact h i)
  -- the data
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : (Fin 3 → ℚ) →ₐ[ℚ] (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ),
      ∀ x y f, ψ₂ (x, y) (Δ f) = f (x + y) :=
    ⟨{ toFun := fun f => B₂.equivFun.symm (fun p => f (p.1 + p.2))
       map_one' := inj₂ _ _ (fun p => by simp only [ev₂, map_one, Pi.one_apply])
       map_mul' := fun f g => inj₂ _ _ (fun p => by simp only [ev₂, map_mul, Pi.mul_apply])
       map_zero' := inj₂ _ _ (fun p => by simp only [ev₂, map_zero, Pi.zero_apply])
       map_add' := fun f g => inj₂ _ _ (fun p => by simp only [ev₂, map_add, Pi.add_apply])
       commutes' := fun r => inj₂ _ _ (fun p => by
         simp only [ev₂, AlgHom.commutes, Pi.algebraMap_apply]) },
      fun x y f => ev₂ (fun p => f (p.1 + p.2)) (x, y)⟩
  obtain ⟨S, hS⟩ : ∃ S : (Fin 3 → ℚ) →ₐ[ℚ] (Fin 3 → ℚ)ᵐᵒᵖ,
      ∀ f, MulOpposite.unop (S f) = fun x => f (-x) :=
    ⟨{ toFun := fun f => MulOpposite.op (fun x => f (-x))
       map_one' := rfl
       map_mul' := fun f g =>
         MulOpposite.unop_injective (funext fun x => mul_comm (f (-x)) (g (-x)))
       map_zero' := rfl
       map_add' := fun _ _ => rfl
       commutes' := fun _ => rfl }, fun _ => rfl⟩
  obtain ⟨Φ, hΦv, hΦi⟩ : ∃ Φ : (((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ))ˣ,
      (∀ x y z, ψ₃ ((x, y), z) Φ.val = (2 : ℚ) ^ κ x y z) ∧
      (∀ x y z, ψ₃ ((x, y), z) Φ.inv = ((2 : ℚ) ^ κ x y z)⁻¹) :=
    ⟨⟨B₃.equivFun.symm (fun p => (2 : ℚ) ^ κ p.1.1 p.1.2 p.2),
      B₃.equivFun.symm (fun p => ((2 : ℚ) ^ κ p.1.1 p.1.2 p.2)⁻¹),
      inj₃ _ _ (fun p => by
        simp only [map_mul, ev₃, map_one]
        exact mul_inv_cancel₀ (zpow_ne_zero _ h2)),
      inj₃ _ _ (fun p => by
        simp only [map_mul, ev₃, map_one]
        exact inv_mul_cancel₀ (zpow_ne_zero _ h2))⟩,
      fun x y z => ev₃ (fun p => (2 : ℚ) ^ κ p.1.1 p.1.2 p.2) ((x, y), z),
      fun x y z => ev₃ (fun p => ((2 : ℚ) ^ κ p.1.1 p.1.2 p.2)⁻¹) ((x, y), z)⟩
  -- evaluation tools
  have E3 : ∀ (A : Type) [Semiring A] [Algebra ℚ A]
      (M : ((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ) →ₐ[ℚ] A) (φ : A →ₐ[ℚ] ℚ)
      (ψ : ((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ) →ₐ[ℚ] ℚ),
      (∀ u v w : Fin 3 → ℚ, φ (M ((u ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] w)) = ψ ((u ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] w)) →
      ∀ W, φ (M W) = ψ W := by
    intro A _ _ M φ ψ hM W
    exact LinearMap.congr_fun
      (TensorProduct.ext_threefold (g := (φ.comp M).toLinearMap) (h := ψ.toLinearMap) hM) W
  have LE2 : ∀ (L : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (p : Fin 3)
      (ψ : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) →ₐ[ℚ] ℚ),
      (∀ u v : Fin 3 → ℚ, L (u ⊗ₜ[ℚ] v) p = ψ (u ⊗ₜ[ℚ] v)) → ∀ W, L W p = ψ W := by
    intro L p ψ hL W
    exact LinearMap.congr_fun (TensorProduct.ext'
      (g := (LinearMap.proj p : (Fin 3 → ℚ) →ₗ[ℚ] ℚ).comp L) (h := ψ.toLinearMap) hL) W
  have LE3 : ∀ (L : ((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
      (p : Fin 3) (ψ : ((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) ⊗[ℚ] (Fin 3 → ℚ) →ₐ[ℚ] ℚ),
      (∀ u v w : Fin 3 → ℚ, L ((u ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] w) p = ψ ((u ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] w)) →
      ∀ W, L W p = ψ W := by
    intro L p ψ hL W
    exact LinearMap.congr_fun (TensorProduct.ext_threefold
      (g := (LinearMap.proj p : (Fin 3 → ℚ) →ₗ[ℚ] ℚ).comp L) (h := ψ.toLinearMap) hL) W
  have A1 : ∀ x y z (u : Fin 3 → ℚ) (W : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)),
      ψ₃ ((x, y), z) ((Algebra.TensorProduct.assoc ℚ ℚ ℚ (Fin 3 → ℚ) (Fin 3 → ℚ)
        (Fin 3 → ℚ)).symm (u ⊗ₜ[ℚ] W)) = u x * ψ₂ (y, z) W := by
    intro x y z u W
    induction W using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, mul_zero]
    | tmul v w => rw [Algebra.TensorProduct.assoc_symm_tmul, hψ₃', hψ₂', hψ₂', mul_assoc]
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb, mul_add]
  have A2 : ∀ x y z t (W W' : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)),
      ψ₄ (((x, y), z), t) ((Algebra.TensorProduct.assoc ℚ ℚ ℚ ((Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ))
        (Fin 3 → ℚ) (Fin 3 → ℚ)).symm (W ⊗ₜ[ℚ] W')) = ψ₂ (x, y) W * ψ₂ (z, t) W' := by
    intro x y z t W W'
    induction W' using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, mul_zero]
    | tmul v w => rw [Algebra.TensorProduct.assoc_symm_tmul, hψ₄', hψ₃', hψ₂', mul_assoc]
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb, mul_add]
  have Cq1 : ∀ x y z (W : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)),
      ψ₃ ((x, y), z) ((Algebra.TensorProduct.assoc ℚ ℚ ℚ (Fin 3 → ℚ) (Fin 3 → ℚ)
        (Fin 3 → ℚ)).symm (Algebra.TensorProduct.map (AlgHom.id ℚ (Fin 3 → ℚ)) Δ W)) =
        ψ₂ (x, y + z) W := by
    intro x y z W
    induction W using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul u v => rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, A1, hΔ, hψ₂']
    | add a b ha hb => simp only [map_add, ha, hb]
  have Cq2 : ∀ x y z (W : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)),
      ψ₃ ((x, y), z) (Algebra.TensorProduct.map Δ (AlgHom.id ℚ (Fin 3 → ℚ)) W) =
        ψ₂ (x + y, z) W := by
    intro x y z W
    induction W using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul u v => rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hψ₃', hΔ, hψ₂']
    | add a b ha hb => simp only [map_add, ha, hb]
  have Ccomm : ∀ x y (W : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)),
      ψ₂ (x, y) (Algebra.TensorProduct.comm ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) W) = ψ₂ (y, x) W := by
    intro x y W
    induction W using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul u v => rw [Algebra.TensorProduct.comm_tmul, hψ₂', hψ₂', mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  have Cφ : ∀ x z W, ψ₂ (x, z) (OMA.S_mo_49333.idEpsId ℚ (Fin 3 → ℚ) (χ 0) W) =
      ψ₃ ((x, 0), z) W :=
    fun x z => E3 _ (OMA.S_mo_49333.idEpsId ℚ (Fin 3 → ℚ) (χ 0)) (ψ₂ (x, z)) (ψ₃ ((x, 0), z))
      (fun u v w => by
        simp only [OMA.S_mo_49333.idEpsId, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply,
          AlgEquiv.coe_toAlgHom, AlgHom.id_apply, Algebra.TensorProduct.rid_tmul, Pi.smul_apply,
          smul_eq_mul, hχ, hψ₂', hψ₃']
        ring)
  have H312 : ∀ x y z W, ψ₃ ((x, y), z) (OMA.S_mo_49333.perm312 ℚ (Fin 3 → ℚ) W) =
      ψ₃ ((z, x), y) W :=
    fun x y z => E3 _ (OMA.S_mo_49333.perm312 ℚ (Fin 3 → ℚ)) (ψ₃ ((x, y), z)) (ψ₃ ((z, x), y))
      (fun u v w => by
        simp only [OMA.S_mo_49333.perm312, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.comm_tmul, hψ₃', hψ₂']
        ring)
  have H132 : ∀ x y z W, ψ₃ ((x, y), z) (OMA.S_mo_49333.perm132 ℚ (Fin 3 → ℚ) W) =
      ψ₃ ((x, z), y) W :=
    fun x y z => E3 _ (OMA.S_mo_49333.perm132 ℚ (Fin 3 → ℚ)) (ψ₃ ((x, y), z)) (ψ₃ ((x, z), y))
      (fun u v w => by
        simp only [OMA.S_mo_49333.perm132, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.assoc_symm_tmul, hψ₃', hψ₂']
        ring)
  have H231 : ∀ x y z W, ψ₃ ((x, y), z) (OMA.S_mo_49333.perm231 ℚ (Fin 3 → ℚ) W) =
      ψ₃ ((y, z), x) W :=
    fun x y z => E3 _ (OMA.S_mo_49333.perm231 ℚ (Fin 3 → ℚ)) (ψ₃ ((x, y), z)) (ψ₃ ((y, z), x))
      (fun u v w => by
        simp only [OMA.S_mo_49333.perm231, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.assoc_symm_tmul, hψ₃', hψ₂']
        ring)
  have H213 : ∀ x y z W, ψ₃ ((x, y), z) (OMA.S_mo_49333.perm213 ℚ (Fin 3 → ℚ) W) =
      ψ₃ ((y, x), z) W :=
    fun x y z => E3 _ (OMA.S_mo_49333.perm213 ℚ (Fin 3 → ℚ)) (ψ₃ ((x, y), z)) (ψ₃ ((y, x), z))
      (fun u v w => by
        simp only [OMA.S_mo_49333.perm213, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.comm_tmul, AlgHom.id_apply, hψ₃', hψ₂']
        ring)
  have P1 : ∀ x y z t W, ψ₄ (((x, y), z), t) (OMA.S_mo_49333.oneTensor3 ℚ (Fin 3 → ℚ) W) =
      ψ₃ ((y, z), t) W :=
    fun x y z t => E3 _ (OMA.S_mo_49333.oneTensor3 ℚ (Fin 3 → ℚ)) (ψ₄ (((x, y), z), t))
      (ψ₃ ((y, z), t)) (fun u v w => by
        simp only [OMA.S_mo_49333.oneTensor3, AlgHom.comp_apply,
          Algebra.TensorProduct.includeRight_apply, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          hψ₄', hψ₃', hψ₂', Pi.one_apply, one_mul])
  have P2 : ∀ x y z t W, ψ₄ (((x, y), z), t) (OMA.S_mo_49333.idDeltaId ℚ (Fin 3 → ℚ) Δ W) =
      ψ₃ ((x, y + z), t) W :=
    fun x y z t => E3 _ (OMA.S_mo_49333.idDeltaId ℚ (Fin 3 → ℚ) Δ) (ψ₄ (((x, y), z), t))
      (ψ₃ ((x, y + z), t)) (fun u v w => by
        simp only [OMA.S_mo_49333.idDeltaId, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply,
          AlgEquiv.coe_toAlgHom, AlgHom.id_apply, hψ₄', A1, hΔ, hψ₃', hψ₂'])
  have P3 : ∀ x y z t W, ψ₄ (((x, y), z), t) (OMA.S_mo_49333.tensorOne3 ℚ (Fin 3 → ℚ) W) =
      ψ₃ ((x, y), z) W := by
    intro x y z t W
    simp only [OMA.S_mo_49333.tensorOne3, Algebra.TensorProduct.includeLeft_apply, hψ₄',
      Pi.one_apply, mul_one]
  have P4 : ∀ x y z t W, ψ₄ (((x, y), z), t) (OMA.S_mo_49333.idIdDelta ℚ (Fin 3 → ℚ) Δ W) =
      ψ₃ ((x, y), z + t) W :=
    fun x y z t => E3 _ (OMA.S_mo_49333.idIdDelta ℚ (Fin 3 → ℚ) Δ) (ψ₄ (((x, y), z), t))
      (ψ₃ ((x, y), z + t)) (fun u v w => by
        simp only [OMA.S_mo_49333.idIdDelta, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, AlgEquiv.coe_toAlgHom, A2, hΔ, hψ₃', hψ₂'])
  have P5 : ∀ x y z t W, ψ₄ (((x, y), z), t) (OMA.S_mo_49333.deltaIdId ℚ (Fin 3 → ℚ) Δ W) =
      ψ₃ ((x + y, z), t) W :=
    fun x y z t => E3 _ (OMA.S_mo_49333.deltaIdId ℚ (Fin 3 → ℚ) Δ) (ψ₄ (((x, y), z), t))
      (ψ₃ ((x + y, z), t)) (fun u v w => by
        simp only [OMA.S_mo_49333.deltaIdId, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          hψ₄', hψ₃', hΔ, hψ₂'])
  refine ⟨Fin 3 → ℚ, inferInstance, inferInstance,
    ⟨Δ, χ 0, Φ, S, 1, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- counit_left
    intro h
    funext x
    have C : ∀ W : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ), (Algebra.TensorProduct.lid ℚ (Fin 3 → ℚ)
        (Algebra.TensorProduct.map (χ 0) (AlgHom.id ℚ (Fin 3 → ℚ)) W)) x = ψ₂ (0, x) W := by
      intro W
      induction W using TensorProduct.induction_on with
      | zero => simp only [map_zero, Pi.zero_apply]
      | tmul u v => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.lid_tmul, Pi.smul_apply, smul_eq_mul, hχ, hψ₂']
      | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
    rw [C, hΔ, zero_add]
  · -- counit_right
    intro h
    funext x
    have C : ∀ W : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ), (Algebra.TensorProduct.rid ℚ ℚ (Fin 3 → ℚ)
        (Algebra.TensorProduct.map (AlgHom.id ℚ (Fin 3 → ℚ)) (χ 0) W)) x = ψ₂ (x, 0) W := by
      intro W
      induction W using TensorProduct.induction_on with
      | zero => simp only [map_zero, Pi.zero_apply]
      | tmul u v =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.rid_tmul, Pi.smul_apply, smul_eq_mul, hχ, hψ₂']
        ring
      | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
    rw [C, hΔ, add_zero]
  · -- quasi_coassoc
    intro h
    refine inj₃ _ _ (fun p => ?_)
    obtain ⟨⟨x, y⟩, z⟩ := p
    rw [map_mul, map_mul, Cq1, Cq2, hΦv, hΔ, hΔ, add_assoc]
    ring
  · -- phi_counit
    refine inj₂ _ _ (fun p => ?_)
    obtain ⟨x, z⟩ := p
    rw [Cφ, hΦv, hκ0, zpow_zero, map_one]
  · -- pentagon
    refine inj₄ _ _ (fun p => ?_)
    obtain ⟨⟨⟨x, y⟩, z⟩, t⟩ := p
    rw [map_mul, map_mul, map_mul, P1, P2, P3, P4, P5, hΦv, hΦv, hΦv, hΦv, hΦv,
      ← zpow_add₀ h2, ← zpow_add₀ h2, ← zpow_add₀ h2, hpent]
  · -- antipode_left
    intro h
    funext p
    rw [LE2 (OMA.S_mo_49333.antipodeLeftMap ℚ (Fin 3 → ℚ) S 1) p (ψ₂ (-p, p))
      (fun u v => by simp [OMA.S_mo_49333.antipodeLeftMap, hS, hψ₂']) (Δ h), hΔ,
      neg_add_cancel]
    simp [hχ]
  · -- antipode_right
    intro h
    funext p
    rw [LE2 (OMA.S_mo_49333.antipodeRightMap ℚ (Fin 3 → ℚ) S 1) p (ψ₂ (p, -p))
      (fun u v => by simp [OMA.S_mo_49333.antipodeRightMap, hS, hψ₂']) (Δ h), hΔ,
      add_neg_cancel]
    simp [hχ]
  · -- antipode_phi
    funext p
    rw [LE3 (OMA.S_mo_49333.antipodePhiMap ℚ (Fin 3 → ℚ) S 1 1) p (ψ₃ ((p, -p), p))
      (fun u v w => by
        simp [OMA.S_mo_49333.antipodePhiMap, OMA.S_mo_49333.antipodeRightMap, hS, hψ₃', hψ₂'])
      Φ.val, hΦv, hκap, zpow_zero, Pi.one_apply]
  · -- antipode_phi_inv
    funext p
    rw [LE3 (OMA.S_mo_49333.antipodePhiInvMap ℚ (Fin 3 → ℚ) S 1 1) p (ψ₃ ((-p, p), -p))
      (fun u v w => by
        simp [OMA.S_mo_49333.antipodePhiInvMap, OMA.S_mo_49333.antipodeLeftMap, hS, hψ₃', hψ₂'])
      Φ.inv, hΦi, hκai, zpow_zero, inv_one, Pi.one_apply]
  · -- quasi_cocomm
    intro h
    rw [Units.val_one, mul_one, one_mul]
    refine inj₂ _ _ (fun p => ?_)
    obtain ⟨x, y⟩ := p
    rw [Ccomm, hΔ, hΔ, add_comm]
  · -- hexagon_left
    simp only [Units.val_one, map_one, mul_one]
    refine inj₃ _ _ (fun p => ?_)
    obtain ⟨⟨x, y⟩, z⟩ := p
    rw [map_one, map_mul, map_mul, H312, H132, hΦv, hΦi, hΦv, ← zpow_neg, ← zpow_add₀ h2,
      ← zpow_add₀ h2, hhexL, zpow_zero]
  · -- hexagon_right
    simp only [Units.val_one, map_one, mul_one]
    refine inj₃ _ _ (fun p => ?_)
    obtain ⟨⟨x, y⟩, z⟩ := p
    rw [map_one, map_mul, map_mul, H231, H213, hΦi, hΦv, hΦi, ← zpow_neg, ← zpow_neg,
      ← zpow_add₀ h2, ← zpow_add₀ h2, hhexR, zpow_zero]
  · -- triangular
    simp only [Units.val_one, map_one, mul_one]
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · show Φ.val ≠ 1
    intro h
    have h1 := hΦv 1 1 2
    rw [h, map_one, hκ112] at h1
    norm_num at h1
  · rfl
