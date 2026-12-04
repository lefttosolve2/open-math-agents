import OMAStatements.S_mo_293066
import Mathlib

open scoped TensorProduct BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_293066.main := by
  classical
  intro A B G _ _ _ _ _ _ _ hfixed hcoordinates
  obtain ⟨n, x, y, hone, hzero⟩ := hcoordinates
  let F : B →ₐ[A] (G → B) :=
    { toFun := fun b _ => b
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let H : B →ₐ[A] (G → B) :=
    { toFun := fun b σ => σ • b
      map_one' := by
        funext σ
        simp
      map_mul' := by
        intro b c
        funext σ
        simp [smul_mul']
      map_zero' := by
        funext σ
        simp
      map_add' := by
        intro b c
        funext σ
        simp
      commutes' := by
        intro a
        funext σ
        change σ • algebraMap A B a = algebraMap A B a
        simp only [Algebra.algebraMap_eq_smul_one]
        rw [smul_comm, smul_one] }
  let k : B ⊗[A] B →ₐ[A] (G → B) :=
    Algebra.TensorProduct.lift F H (fun _ _ => mul_comm _ _)
  let h : B ⊗[A] B →ₐ[B] (G → B) :=
    { toFun := fun t => k t
      map_one' := k.map_one
      map_mul' := k.map_mul
      map_zero' := k.map_zero
      map_add' := k.map_add
      commutes' := by
        intro b
        change k (b ⊗ₜ[A] (1 : B)) = algebraMap B (G → B) b
        ext σ
        change b * σ • (1 : B) = b
        simp }
  have h_tmul (b c : B) (σ : G) :
      h (b ⊗ₜ[A] c) σ = b * σ • c := by
    change b * σ • c = b * σ • c
    rfl
  have hid (c : B) :
      ∑ i, x i * ∑ σ : G, σ • (y i * c) = c := by
    calc
      ∑ i, x i * ∑ σ : G, σ • (y i * c) =
          ∑ σ : G, (∑ i, x i * σ • y i) * σ • c := by
        simp_rw [smul_mul', Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
      _ = c := by
        rw [Finset.sum_eq_single (1 : G)]
        · simp [hone]
        · intro σ _ hσ
          rw [hzero σ hσ, zero_mul]
        · simp
  have htrace (d : B) (τ : G) :
      τ • ∑ σ : G, σ • d = ∑ σ : G, σ • d := by
    calc
      τ • ∑ σ : G, σ • d = ∑ σ : G, (τ * σ) • d := by
        simp [Finset.smul_sum, mul_smul]
      _ = ∑ σ : G, σ • d := by
        exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : G => σ • d)
  have hexpand (b c : B) :
      b ⊗ₜ[A] c =
        ∑ i, ∑ σ : G, (b * (σ • y i) * (σ • c)) ⊗ₜ[A] x i := by
    have hinv (i : Fin n) :
        ∀ τ : G, τ • ∑ σ : G, σ • (y i * c) = ∑ σ : G, σ • (y i * c) := by
      intro τ
      exact htrace (y i * c) τ
    choose a ha using fun i : Fin n => hfixed _ (hinv i)
    have hmove (i : Fin n) :
        b ⊗ₜ[A] (x i * ∑ σ : G, σ • (y i * c)) =
          (b * ∑ σ : G, σ • (y i * c)) ⊗ₜ[A] x i := by
      rw [← ha i]
      calc
        b ⊗ₜ[A] (x i * algebraMap A B (a i)) =
            b ⊗ₜ[A] (a i • x i) := by
          rw [Algebra.smul_def, mul_comm]
        _ = (a i • b) ⊗ₜ[A] x i :=
          (TensorProduct.smul_tmul (a i) b (x i)).symm
        _ = (b * algebraMap A B (a i)) ⊗ₜ[A] x i := by
          rw [Algebra.smul_def, mul_comm]
    calc
      b ⊗ₜ[A] c =
          b ⊗ₜ[A] (∑ i, x i * ∑ σ : G, σ • (y i * c)) := by
        rw [hid c]
      _ = ∑ i, b ⊗ₜ[A] (x i * ∑ σ : G, σ • (y i * c)) := by
        rw [TensorProduct.tmul_sum]
      _ = ∑ i, (b * ∑ σ : G, σ • (y i * c)) ⊗ₜ[A] x i := by
        apply Finset.sum_congr rfl
        intro i _
        exact hmove i
      _ = ∑ i, ∑ σ : G, (b * (σ • y i) * (σ • c)) ⊗ₜ[A] x i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, TensorProduct.sum_tmul]
        apply Finset.sum_congr rfl
        intro σ _
        rw [smul_mul', mul_assoc]
  let L : (G → B) → (B ⊗[A] B) :=
    fun z => ∑ i : Fin n, ∑ σ : G, (z σ * σ • y i) ⊗ₜ[A] x i
  have L_zero : L 0 = 0 := by
    simp [L]
  have L_add (z w : G → B) : L (z + w) = L z + L w := by
    simp only [L, Pi.add_apply, add_mul, TensorProduct.add_tmul,
      Finset.sum_add_distrib]
  have h_left (t : B ⊗[A] B) : L (h t) = t := by
    induction t using TensorProduct.induction_on with
    | zero =>
        rw [map_zero, L_zero]
    | tmul b c =>
        calc
          L (h (b ⊗ₜ[A] c)) =
              ∑ i : Fin n, ∑ σ : G,
                ((b * σ • c) * σ • y i) ⊗ₜ[A] x i := by
            simp only [L, h_tmul]
          _ = ∑ i : Fin n, ∑ σ : G,
                (b * (σ • y i) * (σ • c)) ⊗ₜ[A] x i := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro σ _
            rw [show (b * σ • c) * σ • y i =
              b * (σ • y i) * (σ • c) by ring]
          _ = b ⊗ₜ[A] c := (hexpand b c).symm
    | add p q hp hq =>
        rw [map_add, L_add, hp, hq]
  have h_inj : Function.Injective h := by
    intro t u htu
    apply sub_eq_zero.mp
    rw [← h_left (t - u), map_sub, htu, sub_self, L_zero]
  have h_surj : Function.Surjective h := by
    intro z
    let w : B ⊗[A] B :=
      ∑ τ : G, ∑ i : Fin n, (z τ * x i) ⊗ₜ[A] (τ⁻¹ • y i)
    refine ⟨w, ?_⟩
    funext σ
    calc
      (h w) σ =
          ∑ τ : G, ∑ i : Fin n,
            (z τ * x i) * σ • (τ⁻¹ • y i) := by
        simp only [w, map_sum, Finset.sum_apply, h_tmul]
      _ = ∑ τ : G, z τ * ∑ i : Fin n,
            x i * σ • (τ⁻¹ • y i) := by
        apply Finset.sum_congr rfl
        intro τ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc]
      _ = z σ := by
        rw [Finset.sum_eq_single σ]
        · simp [← mul_smul, hone]
        · intro τ _ hτ
          have hne : σ * τ⁻¹ ≠ 1 := by
            intro he
            exact hτ (mul_inv_eq_one.mp he).symm
          simp_rw [← mul_smul]
          rw [hzero (σ * τ⁻¹) hne, mul_zero]
        · simp
  let e : (B ⊗[A] B) ≃ₐ[B] (G → B) :=
    AlgEquiv.ofBijective h ⟨h_inj, h_surj⟩
  refine ⟨⟨e⟩, ?_⟩
  let up : (G → B)ˣ ≃* (G → Bˣ) :=
    { toFun := fun u σ =>
        { val := u.val σ
          inv := u.inv σ
          val_inv := congrFun u.val_inv σ
          inv_val := congrFun u.inv_val σ }
      invFun := fun v =>
        { val := fun σ => (v σ).val
          inv := fun σ => (v σ).inv
          val_inv := by
            funext σ
            exact (v σ).val_inv
          inv_val := by
            funext σ
            exact (v σ).inv_val }
      left_inv := by
        intro u
        apply Units.ext
        funext σ
        rfl
      right_inv := by
        intro v
        funext σ
        apply Units.ext
        rfl
      map_mul' := by
        intro u v
        funext σ
        apply Units.ext
        rfl }
  exact ⟨(Units.mapEquiv e.toRingEquiv.toMulEquiv).trans up⟩
