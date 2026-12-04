import OMAStatements.S_mo_225755
import Mathlib

/-!
Proof for mo-225755. Write W for the sum-zero vectors in Fin n -> V. Since n is invertible in Q,
(v, w) -> diag v + w is an isomorphism V x W -> (Fin n -> V); with the Clifford product equivalence
this makes the multiplication map T : Lambda V (x) Lambda W -> Lambda (Fin n -> V) bijective.
T is left Lambda V-linear and S_n-equivariant (S_n acts on the second factor only), so averaging
shows that the S_n-invariants are the image of Lambda V (x) (Lambda W)^{S_n}, a free Lambda V-module.
-/

namespace OMA.P_mo_225755

open OMA.S_mo_225755 TensorProduct

section main_part

variable (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ)

/-- Sum of the coordinates. -/
def sumMap : (Fin n → V) →ₗ[ℚ] V where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

/-- The sum-zero subspace. -/
abbrev W : Submodule ℚ (Fin n → V) := LinearMap.ker (sumMap V n)

theorem sumMap_apply (x : Fin n → V) : sumMap V n x = ∑ i, x i := rfl

theorem sumMap_diag (v : V) : sumMap V n (diagLinearMap V n v) = (n : ℚ) • v := by
  rw [sumMap_apply]
  simp [diagLinearMap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

theorem sumMap_W (w : W V n) : sumMap V n (w : Fin n → V) = 0 := LinearMap.mem_ker.mp w.2

/-- The average of the coordinates. -/
noncomputable def avg (x : Fin n → V) : V := (n : ℚ)⁻¹ • sumMap V n x

theorem cast_ne (hn : 1 ≤ n) : (n : ℚ) ≠ 0 := by
  have : n ≠ 0 := by omega
  exact_mod_cast this

theorem sub_mem_W (hn : 1 ≤ n) (x : Fin n → V) : x - diagLinearMap V n (avg V n x) ∈ W V n := by
  rw [LinearMap.mem_ker, map_sub, sumMap_diag, avg, smul_smul, mul_inv_cancel₀ (cast_ne n hn),
    one_smul, sub_self]

/-- `V × W ≃ (Fin n → V)`, `(v, w) ↦ diag v + w`. -/
noncomputable def eqv (hn : 1 ≤ n) : (V × W V n) ≃ₗ[ℚ] (Fin n → V) where
  toFun p := diagLinearMap V n p.1 + (p.2 : Fin n → V)
  invFun x := (avg V n x, ⟨x - diagLinearMap V n (avg V n x), sub_mem_W V n hn x⟩)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul, smul_add,
      RingHom.id_apply]
  left_inv p := by
    obtain ⟨v, w⟩ := p
    have hv : avg V n (diagLinearMap V n v + (w : Fin n → V)) = v := by
      rw [avg, map_add, sumMap_diag, sumMap_W, add_zero, smul_smul, inv_mul_cancel₀ (cast_ne n hn),
        one_smul]
    refine Prod.ext hv (Subtype.ext ?_)
    show diagLinearMap V n v + (w : Fin n → V) -
      diagLinearMap V n (avg V n (diagLinearMap V n v + (w : Fin n → V))) = w
    rw [hv]
    abel
  right_inv x := by
    show diagLinearMap V n (avg V n x) + (x - diagLinearMap V n (avg V n x)) = x
    abel

/-- The same map, as an isometry of zero quadratic forms. -/
noncomputable def isoE (hn : 1 ≤ n) :
    ((0 : QuadraticForm ℚ V).prod (0 : QuadraticForm ℚ (W V n))).IsometryEquiv
      (0 : QuadraticForm ℚ (Fin n → V)) where
  toLinearEquiv := eqv V n hn
  map_app' p := by simp [QuadraticMap.prod_apply]

/-- The multiplication map `Λ V ⊗ Λ W → Λ (Fin n → V)`. -/
noncomputable def T (hn : 1 ≤ n) :
    ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ (W V n) →ₗ[ℚ] ExteriorAlgebra ℚ (Fin n → V) :=
  (CliffordAlgebra.equivOfIsometry (isoE V n hn)).toLinearMap ∘ₗ
    (CliffordAlgebra.toProd (0 : QuadraticForm ℚ V) (0 : QuadraticForm ℚ (W V n))).toLinearMap ∘ₗ
    (GradedTensorProduct.of ℚ (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ V))
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (W V n)))).toLinearMap

theorem T_bij (hn : 1 ≤ n) : Function.Bijective (T V n hn) := by
  have h1 : Function.Bijective
      (CliffordAlgebra.toProd (0 : QuadraticForm ℚ V) (0 : QuadraticForm ℚ (W V n))) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨CliffordAlgebra.ofProd _ _, fun x => ?_, fun x => ?_⟩
    · exact AlgHom.congr_fun (CliffordAlgebra.ofProd_comp_toProd _ _) x
    · exact AlgHom.congr_fun (CliffordAlgebra.toProd_comp_ofProd _ _) x
  exact (CliffordAlgebra.equivOfIsometry (isoE V n hn)).bijective.comp
    (h1.comp (GradedTensorProduct.of ℚ _ _).bijective)

theorem T_tmul (hn : 1 ≤ n) (a : ExteriorAlgebra ℚ V) (b : ExteriorAlgebra ℚ (W V n)) :
    T V n hn (a ⊗ₜ b) =
      ExteriorAlgebra.map (diagLinearMap V n) a * ExteriorAlgebra.map (W V n).subtype b := by
  have hL : (CliffordAlgebra.map (isoE V n hn).toIsometry).comp
      (CliffordAlgebra.map (QuadraticMap.Isometry.inl (0 : QuadraticForm ℚ V)
        (0 : QuadraticForm ℚ (W V n)))) = ExteriorAlgebra.map (diagLinearMap V n) := by
    rw [CliffordAlgebra.map_comp_map]
    ext v
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, CliffordAlgebra.map_apply_ι,
      ExteriorAlgebra.map_apply_ι]
    congr 1
    show diagLinearMap V n v + ((0 : W V n) : Fin n → V) = diagLinearMap V n v
    simp
  have hR : (CliffordAlgebra.map (isoE V n hn).toIsometry).comp
      (CliffordAlgebra.map (QuadraticMap.Isometry.inr (0 : QuadraticForm ℚ V)
        (0 : QuadraticForm ℚ (W V n)))) = ExteriorAlgebra.map (W V n).subtype := by
    rw [CliffordAlgebra.map_comp_map]
    ext w
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, CliffordAlgebra.map_apply_ι,
      ExteriorAlgebra.map_apply_ι]
    congr 1
    show diagLinearMap V n 0 + (w : Fin n → V) = (w : Fin n → V)
    simp
  show CliffordAlgebra.map (isoE V n hn).toIsometry
      (CliffordAlgebra.map (QuadraticMap.Isometry.inl _ _) a *
        CliffordAlgebra.map (QuadraticMap.Isometry.inr _ _) b) = _
  rw [map_mul, ← hL, ← hR]
  rfl

theorem perm_mem_W (σ : Equiv.Perm (Fin n)) (x : Fin n → V) (hx : x ∈ W V n) :
    permLinearMap V σ x ∈ W V n := by
  rw [LinearMap.mem_ker, sumMap_apply] at hx ⊢
  show ∑ i, x (σ⁻¹ i) = 0
  rw [Equiv.sum_comp σ⁻¹ x]
  exact hx

/-- The permutation action restricted to `W`. -/
def σW (σ : Equiv.Perm (Fin n)) : W V n →ₗ[ℚ] W V n :=
  (permLinearMap V σ).restrict (perm_mem_W V n σ)

theorem σW_mul (σ τ : Equiv.Perm (Fin n)) : (σW V n τ).comp (σW V n σ) = σW V n (τ * σ) := by
  ext x i
  show (x : Fin n → V) (σ⁻¹ (τ⁻¹ i)) = (x : Fin n → V) ((τ * σ)⁻¹ i)
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

theorem comm1 (σ : Equiv.Perm (Fin n)) :
    (ExteriorAlgebra.map (permLinearMap V σ)).comp (ExteriorAlgebra.map (diagLinearMap V n)) =
      ExteriorAlgebra.map (diagLinearMap V n) := by
  rw [ExteriorAlgebra.map_comp_map]
  refine congrArg ExteriorAlgebra.map ?_
  ext v i
  rfl

theorem comm2 (σ : Equiv.Perm (Fin n)) :
    (ExteriorAlgebra.map (permLinearMap V σ)).comp (ExteriorAlgebra.map (W V n).subtype) =
      (ExteriorAlgebra.map (W V n).subtype).comp (ExteriorAlgebra.map (σW V n σ)) := by
  rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
  refine congrArg ExteriorAlgebra.map ?_
  ext x i
  rfl

theorem map_comp_σW (σ τ : Equiv.Perm (Fin n)) :
    (ExteriorAlgebra.map (σW V n τ)).comp (ExteriorAlgebra.map (σW V n σ)) =
      ExteriorAlgebra.map (σW V n (τ * σ)) := by
  rw [ExteriorAlgebra.map_comp_map, σW_mul]

theorem T_equiv (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (t : ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ (W V n)) :
    ExteriorAlgebra.map (permLinearMap V σ) (T V n hn t) =
      T V n hn ((ExteriorAlgebra.map (σW V n σ)).toLinearMap.lTensor _ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h1 := AlgHom.congr_fun (comm1 V n σ) a
    have h2 := AlgHom.congr_fun (comm2 V n σ) b
    simp only [AlgHom.comp_apply] at h1 h2
    rw [LinearMap.lTensor_tmul, T_tmul, T_tmul, map_mul, h1, h2, AlgHom.toLinearMap_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The `S_n`-invariants in `Λ W`. -/
def InvSub : Submodule ℚ (ExteriorAlgebra ℚ (W V n)) where
  carrier := {b | ∀ σ : Equiv.Perm (Fin n), ExteriorAlgebra.map (σW V n σ) b = b}
  add_mem' {a b} ha hb σ := by rw [map_add, ha σ, hb σ]
  zero_mem' σ := map_zero _
  smul_mem' c {b} hb σ := by rw [map_smul, hb σ]

/-- The averaging operator on `Λ W`. -/
noncomputable def avgL : ExteriorAlgebra ℚ (W V n) →ₗ[ℚ] ExteriorAlgebra ℚ (W V n) :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℚ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n), (ExteriorAlgebra.map (σW V n σ)).toLinearMap

theorem avgL_mem (b : ExteriorAlgebra ℚ (W V n)) : avgL V n b ∈ InvSub V n := by
  show ∀ τ : Equiv.Perm (Fin n), ExteriorAlgebra.map (σW V n τ) (avgL V n b) = avgL V n b
  intro τ
  have key : ∀ σ, ExteriorAlgebra.map (σW V n τ) (ExteriorAlgebra.map (σW V n σ) b) =
      ExteriorAlgebra.map (σW V n (τ * σ)) b := fun σ => by
    rw [← map_comp_σW V n σ τ]
    rfl
  simp only [avgL, LinearMap.smul_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, map_smul, map_sum, key]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => ExteriorAlgebra.map (σW V n σ) b)

theorem lTensor_avg (t : ExteriorAlgebra ℚ V ⊗[ℚ] ExteriorAlgebra ℚ (W V n))
    (ht : ∀ σ, (ExteriorAlgebra.map (σW V n σ)).toLinearMap.lTensor _ t = t) :
    (avgL V n).lTensor _ t = t := by
  have hc : ((Fintype.card (Equiv.Perm (Fin n)) : ℚ)) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [avgL, LinearMap.lTensor_smul, LinearMap.smul_apply]
  rw [show (∑ σ : Equiv.Perm (Fin n), (ExteriorAlgebra.map (σW V n σ)).toLinearMap).lTensor
      (ExteriorAlgebra ℚ V) = ∑ σ : Equiv.Perm (Fin n),
        (ExteriorAlgebra.map (σW V n σ)).toLinearMap.lTensor (ExteriorAlgebra ℚ V) from
      map_sum (LinearMap.lTensorHom (R := ℚ) (M := ExteriorAlgebra ℚ V)) _ _]
  rw [LinearMap.sum_apply]
  simp only [ht, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The map `Λ V ⊗ (Λ W)^{S_n} → Λ (Fin n → V)`. -/
noncomputable def Φ (hn : 1 ≤ n) :
    ExteriorAlgebra ℚ V ⊗[ℚ] InvSub V n →ₗ[ℚ] ExteriorAlgebra ℚ (Fin n → V) :=
  T V n hn ∘ₗ (InvSub V n).subtype.lTensor _

theorem Φ_mem (hn : 1 ≤ n) (t : ExteriorAlgebra ℚ V ⊗[ℚ] InvSub V n) :
    Φ V n hn t ∈ supersymPower V n := by
  show ∀ σ : Equiv.Perm (Fin n), ExteriorAlgebra.map (permLinearMap V σ) (Φ V n hn t) = Φ V n hn t
  intro σ
  have hsub : (ExteriorAlgebra.map (σW V n σ)).toLinearMap ∘ₗ (InvSub V n).subtype =
      (InvSub V n).subtype := by
    ext x
    exact x.2 σ
  rw [Φ, LinearMap.comp_apply, T_equiv, ← LinearMap.lTensor_comp_apply, hsub]

theorem Φ_smul (hn : 1 ≤ n) (r : ExteriorAlgebra ℚ V) (t : ExteriorAlgebra ℚ V ⊗[ℚ] InvSub V n) :
    Φ V n hn (r • t) = ExteriorAlgebra.map (diagLinearMap V n) r * Φ V n hn t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    simp only [Φ, LinearMap.comp_apply, LinearMap.lTensor_tmul, T_tmul, map_mul, mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]

theorem Φ_inj (hn : 1 ≤ n) : Function.Injective (Φ V n hn) :=
  (T_bij V n hn).1.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := ExteriorAlgebra ℚ V)
    _ (InvSub V n).injective_subtype)

theorem Φ_surj (hn : 1 ≤ n) (x : ExteriorAlgebra ℚ (Fin n → V)) (hx : x ∈ supersymPower V n) :
    ∃ s, Φ V n hn s = x := by
  have hx' : ∀ σ : Equiv.Perm (Fin n), ExteriorAlgebra.map (permLinearMap V σ) x = x := hx
  obtain ⟨t, rfl⟩ := (T_bij V n hn).2 x
  have ht : ∀ σ, (ExteriorAlgebra.map (σW V n σ)).toLinearMap.lTensor _ t = t := by
    intro σ
    apply (T_bij V n hn).1
    rw [← T_equiv]
    exact hx' σ
  refine ⟨(LinearMap.codRestrict (InvSub V n) (avgL V n) (avgL_mem V n)).lTensor _ t, ?_⟩
  rw [Φ, LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply,
    LinearMap.subtype_comp_codRestrict, lTensor_avg V n t ht]

end main_part

theorem free (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) (hn : 1 ≤ n) :
    @Module.Free (ExteriorAlgebra ℚ V) (supersymPower V n) _ _ (supersymModule V n) := by
  letI := supersymModule V n
  let f : ExteriorAlgebra ℚ V ⊗[ℚ] InvSub V n →ₗ[ExteriorAlgebra ℚ V] supersymPower V n :=
    { toFun := fun t => ⟨Φ V n hn t, Φ_mem V n hn t⟩
      map_add' := fun x y => Subtype.ext (map_add (Φ V n hn) x y)
      map_smul' := fun r t => Subtype.ext (Φ_smul V n hn r t) }
  have hinj : Function.Injective f := by
    intro x y hxy
    have h : Φ V n hn x = Φ V n hn y := congrArg Subtype.val hxy
    exact Φ_inj V n hn h
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs⟩ := Φ_surj V n hn x hx
    exact ⟨s, Subtype.ext hs⟩
  have : Module.Free (ExteriorAlgebra ℚ V) (ExteriorAlgebra ℚ V ⊗[ℚ] InvSub V n) :=
    Module.Free.of_basis
      (Algebra.TensorProduct.basis (ExteriorAlgebra ℚ V) (Module.Free.chooseBasis ℚ (InvSub V n)))
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩)

end OMA.P_mo_225755

open OMA.P_mo_225755 in
theorem OMA.solution : type_of% @OMA.S_mo_225755.main := by
  intro V _ _ _ n hn
  exact free V n hn
