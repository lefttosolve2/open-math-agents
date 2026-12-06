import OMAStatements.S_mo_293066

/-!
# Proof of MathOverflow 293066 (Chase–Harrison–Rosenberg Galois isomorphism)

Under the fixed-ring hypothesis `B^G = image(A)` and finite dual basis
`∑ xᵢ yᵢ = 1`, `∑ xᵢ (σ • yᵢ) = 0` (`σ ≠ 1`), the `B`-algebra map
`Φ : B ⊗[A] B →ₐ[B] (G → B)` sending `b₁ ⊗ₜ b₂` to `fun σ => b₁ * σ • b₂`
has explicit `B`-linear inverse `Ψ f = ∑ σ i, (f σ * σ • y i) ⊗ₜ[A] x i`.
Taking units and composing with `(G → B)ˣ ≃* (G → Bˣ)` yields the second
isomorphism.
-/

namespace OMA.P_mo_293066

open scoped TensorProduct BigOperators

end OMA.P_mo_293066

open scoped TensorProduct BigOperators
open OMA.S_mo_293066

theorem OMA.solution : type_of% @OMA.S_mo_293066.main := by
  intro A B G _ _ _ _ _ _ _ hfix ⟨n, x, y, h1, h0⟩
  classical
  have g_comm : ∀ a : A, (fun σ : G => σ • algebraMap A B a) = algebraMap A (G → B) a := by
    intro a
    ext σ
    change σ • algebraMap A B a = algebraMap A B a
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
  let g : B →ₐ[A] (G → B) :=
    { toFun := fun b σ => σ • b
      map_one' := by ext σ; simp
      map_mul' := fun b₁ b₂ => by ext σ; simp [smul_mul']
      map_zero' := by ext σ; simp
      map_add' := fun b₁ b₂ => by ext σ; simp [smul_add]
      commutes' := g_comm }
  let Φ : (B ⊗[A] B) →ₐ[B] (G → B) :=
    Algebra.TensorProduct.lift (Algebra.ofId B (G → B)) g (fun _ _ => Commute.all _ _)
  have hΦ_tmul : ∀ (b₁ b₂ : B) (σ : G), Φ (b₁ ⊗ₜ[A] b₂) σ = b₁ * (σ • b₂) := by
    intro b₁ b₂ σ
    change (Algebra.TensorProduct.lift (Algebra.ofId B (G → B)) g
      (fun _ _ => Commute.all _ _)) (b₁ ⊗ₜ[A] b₂) σ = b₁ * (σ • b₂)
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  let Ψ : (G → B) →+ (B ⊗[A] B) :=
    { toFun := fun f => ∑ σ : G, ∑ i : Fin n, (f σ * (σ • y i)) ⊗ₜ[A] (x i)
      map_zero' := by simp
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib] }
  have hxy : ∀ σ τ : G, ∑ i : Fin n, (σ • y i) * (τ • x i) = if σ = τ then 1 else 0 := by
    intro σ τ
    have hmul : ∀ i : Fin n, (σ • y i) * (τ • x i) =
        τ • (x i * ((τ⁻¹ * σ) • y i)) := fun i => by
      rw [smul_mul', mul_comm, smul_smul, mul_inv_cancel_left]
    rw [Finset.sum_congr rfl (fun i _ => hmul i), ← Finset.smul_sum]
    by_cases hst : σ = τ
    · subst hst
      simp only [inv_mul_cancel, one_smul, h1, smul_one, ↓reduceIte]
    · have hne : τ⁻¹ * σ ≠ 1 := by
        intro heq
        apply hst
        calc
          σ = τ * (τ⁻¹ * σ) := (mul_inv_cancel_left τ σ).symm
          _ = τ * 1 := by rw [heq]
          _ = τ := mul_one τ
      simp only [h0 (τ⁻¹ * σ) hne, smul_zero, hst, ↓reduceIte]
  have hΦΨ : ∀ f : G → B, Φ (Ψ f) = f := by
    intro f
    ext τ
    calc
      Φ (Ψ f) τ
          = Φ (∑ σ : G, ∑ i : Fin n, (f σ * (σ • y i)) ⊗ₜ[A] (x i)) τ := rfl
      _ = ∑ σ : G, ∑ i : Fin n, f σ * (σ • y i) * (τ • x i) := by
            simp only [map_sum, Finset.sum_apply, hΦ_tmul]
      _ = ∑ σ : G, f σ * ∑ i : Fin n, (σ • y i) * (τ • x i) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = ∑ σ : G, f σ * (if σ = τ then 1 else 0) := by
            refine Finset.sum_congr rfl fun σ _ => by rw [hxy σ τ]
      _ = f τ := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hΨΦ : ∀ z : B ⊗[A] B, Ψ (Φ z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | tmul b₁ b₂ =>
        have hc : ∀ i : Fin n, ∃ a : A, algebraMap A B a = ∑ σ : G, (σ • b₂) * (σ • y i) := by
          intro i
          refine hfix _ fun g => ?_
          rw [Finset.smul_sum]
          have hterm : ∀ σ : G, g • ((σ • b₂) * (σ • y i)) =
              ((g * σ) • b₂) * ((g * σ) • y i) := fun σ => by
            rw [smul_mul', smul_smul, smul_smul]
          simp_rw [hterm]
          exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun σ => rfl
        choose a ha using hc
        have hsum_b₂ : ∑ i : Fin n, algebraMap A B (a i) * x i = b₂ := by
          calc
            ∑ i : Fin n, algebraMap A B (a i) * x i
                = ∑ i : Fin n, (∑ σ : G, (σ • b₂) * (σ • y i)) * x i := by
                    refine Finset.sum_congr rfl fun i _ => by rw [ha i]
            _ = ∑ σ : G, (σ • b₂) * ∑ i : Fin n, (σ • y i) * x i := by
                    simp_rw [Finset.sum_mul, mul_assoc]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun σ _ => by rw [← Finset.mul_sum]
            _ = ∑ σ : G, (σ • b₂) * (if σ = 1 then 1 else 0) := by
                    refine Finset.sum_congr rfl fun σ _ => by
                      have h := hxy σ 1
                      simpa only [one_smul] using congrArg ((σ • b₂) * ·) h
            _ = b₂ := by
                    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
                      ↓reduceIte, one_smul]
        dsimp only [Ψ]
        calc
          ∑ σ : G, ∑ i : Fin n, (Φ (b₁ ⊗ₜ[A] b₂) σ * (σ • y i)) ⊗ₜ[A] x i
              = ∑ i : Fin n, (∑ σ : G, b₁ * ((σ • b₂) * (σ • y i))) ⊗ₜ[A] x i := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [← TensorProduct.sum_tmul]
                  congr 1
                  refine Finset.sum_congr rfl fun σ _ => ?_
                  rw [hΦ_tmul, mul_assoc]
          _ = ∑ i : Fin n, (b₁ * algebraMap A B (a i)) ⊗ₜ[A] x i := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [← Finset.mul_sum, ← ha i]
          _ = ∑ i : Fin n, (a i • b₁) ⊗ₜ[A] x i := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [mul_comm, ← Algebra.smul_def]
          _ = ∑ i : Fin n, b₁ ⊗ₜ[A] (a i • x i) := by
                  refine Finset.sum_congr rfl fun i _ => TensorProduct.smul_tmul (a i) b₁ (x i)
          _ = b₁ ⊗ₜ[A] ∑ i : Fin n, (algebraMap A B (a i) * x i) := by
                  rw [← TensorProduct.tmul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun i _ => Algebra.smul_def (a i) (x i)
          _ = b₁ ⊗ₜ[A] b₂ := by rw [hsum_b₂]
  have e : (B ⊗[A] B) ≃ₐ[B] (G → B) :=
    AlgEquiv.ofBijective Φ ⟨Function.LeftInverse.injective hΨΦ,
      Function.RightInverse.surjective hΦΨ⟩
  refine ⟨⟨e⟩, ⟨?_⟩⟩
  let u1 : (B ⊗[A] B)ˣ ≃* (G → B)ˣ := Units.mapEquiv e.toRingEquiv.toMulEquiv
  let u2 : (G → B)ˣ ≃* (G → Bˣ) :=
    { toFun := fun u σ =>
        { val := u.val σ
          inv := u.inv σ
          val_inv := congrFun u.val_inv σ
          inv_val := congrFun u.inv_val σ }
      invFun := fun f =>
        { val := fun σ => (f σ).val
          inv := fun σ => (f σ).inv
          val_inv := funext fun σ => (f σ).val_inv
          inv_val := funext fun σ => (f σ).inv_val }
      left_inv := fun u => by ext σ; rfl
      right_inv := fun f => by ext σ; rfl
      map_mul' := fun u v => by ext σ; rfl }
  exact u1.trans u2
