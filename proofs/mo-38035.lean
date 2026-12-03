import OMAStatements.S_mo_38035
import Mathlib

namespace OMA.S_mo_38035

open scoped TensorProduct

section Proof

private lemma smashStep_tmul {K H A : Type*} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] [HModuleAlgebra K H A] (a b : A) (k h₁ h₂ : H) :
    smashStep (K := K) a b k (h₁ ⊗ₜ[K] h₂) =
      (a * HModuleAlgebra.act (K := K) h₁ b) ⊗ₜ[K] (h₂ * k) := rfl

private lemma doubleSmashStep_tmul {K H A : Type*} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] [HModuleAlgebra K H A]
    (x y : A ⊗[K] H) (g f₁ f₂ : DualHopf K H) :
    doubleSmashStep (K := K) x y g (f₁ ⊗ₜ[K] f₂) =
      smashMul (K := K) (H := H) (A := A) x (dualAct (K := K) (H := H) (A := A) f₁ y) ⊗ₜ[K]
        (f₂ * g) := rfl

private def evalAt (K H : Type) [Field K] [Ring H] [HopfAlgebra K H] (h : H) :
    DualHopf K H →ₗ[K] K :=
  { toFun := fun f => f.ofConv h
    map_add' := fun f g => by simp
    map_smul' := fun c f => by simp }

@[simp]
private lemma evalAt_apply (K H : Type) [Field K] [Ring H] [HopfAlgebra K H]
    (h : H) (f : DualHopf K H) : evalAt K H h f = f.ofConv h := rfl

private lemma smashMul_tmul {K H A : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] [HModuleAlgebra K H A] (a b : A) (h k : H) :
    smashMul (K := K) (H := H) (A := A) (a ⊗ₜ[K] h) (b ⊗ₜ[K] k) =
      smashStep (K := K) a b k (Coalgebra.comul (R := K) h) := rfl

private lemma doubleSmashMul_tmul {K H A : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [FiniteDimensional K H] [Ring A] [Algebra K A] [HModuleAlgebra K H A]
    (x y : A ⊗[K] H) (f g : DualHopf K H) :
    doubleSmashMul (K := K) (H := H) (A := A) (x ⊗ₜ[K] f) (y ⊗ₜ[K] g) =
      doubleSmashStep (K := K) x y g (dualComul (K := K) (H := H) f) := rfl

private lemma exists_left_integral (K H : Type) [Field K] [Ring H] [HopfAlgebra K H]
    [IsSemisimpleRing (DualHopf K H)] :
    ∃ Λ : DualHopf K H, Λ.ofConv 1 = 1 ∧
      ∀ h : H,
        (TensorProduct.rid K H).toLinearMap
          ((LinearMap.lTensor H Λ.ofConv) (Coalgebra.comul (R := K) h)) = Λ.ofConv h • (1 : H) := by
  let evalOne : DualHopf K H →ₐ[K] K :=
    { toFun := fun f => f.ofConv 1
      map_one' := by
        change algebraMap K K (Coalgebra.counit (R := K) (1 : H)) = 1
        simp [Bialgebra.counit_one]
      map_mul' := fun f g => by
        change LinearMap.mul' K K
          (TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul (R := K) (1 : H))) =
          f.ofConv 1 * g.ofConv 1
        rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
        simp
      map_zero' := by simp
      map_add' := fun f g => by simp
      commutes' := fun c => by
        change c • algebraMap K K (Coalgebra.counit (R := K) (1 : H)) = c
        simp [Bialgebra.counit_one] }
  let I : Submodule (DualHopf K H) (DualHopf K H) :=
    { carrier := {f | f.ofConv 1 = 0}
      add_mem' := fun {f g} hf hg => by
        change (f + g).ofConv 1 = 0
        have hf' : f.ofConv 1 = 0 := hf
        have hg' : g.ofConv 1 = 0 := hg
        simp [hf', hg']
      zero_mem' := by simp
      smul_mem' := fun f {g} hg => by
        change (f * g).ofConv 1 = 0
        have hmul : (f * g).ofConv 1 = evalOne (f * g) := rfl
        rw [hmul, map_mul]
        change evalOne f * g.ofConv 1 = 0
        have hg' : g.ofConv 1 = 0 := hg
        rw [hg', mul_zero] }
  obtain ⟨J, hIJ⟩ := exists_isCompl I
  have htop : (1 : DualHopf K H) ∈ I ⊔ J := by rw [hIJ.sup_eq_top]; trivial
  obtain ⟨u, hu, Λ, hΛ, hsum⟩ := Submodule.mem_sup.mp htop
  have hΛ1 : Λ.ofConv 1 = 1 := by
    have h1 : (1 : DualHopf K H).ofConv 1 = 1 := evalOne.map_one
    have h2 : (u + Λ).ofConv 1 = u.ofConv 1 + Λ.ofConv 1 := by simp
    rw [hsum] at h2
    have hu0 : u.ofConv 1 = 0 := hu
    rw [hu0, zero_add] at h2
    exact h2.symm.trans h1
  have hint : ∀ f : DualHopf K H, f * Λ = f.ofConv 1 • Λ := by
    intro f
    have hmemJ : f * Λ - f.ofConv 1 • Λ ∈ J := by
      have h1 : f * Λ ∈ J := J.smul_mem f hΛ
      have h2 : f.ofConv 1 • Λ ∈ J := by
        have : f.ofConv 1 • Λ = algebraMap K (DualHopf K H) (f.ofConv 1) * Λ := by
          rw [Algebra.smul_def]
        rw [this]
        exact J.smul_mem _ hΛ
      exact J.sub_mem h1 h2
    have hmemI : f * Λ - f.ofConv 1 • Λ ∈ I := by
      change (f * Λ - f.ofConv 1 • Λ).ofConv 1 = 0
      have h1 : (f * Λ).ofConv 1 = evalOne (f * Λ) := rfl
      simp only [WithConv.ofConv_sub, WithConv.ofConv_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, h1, map_mul]
      change f.ofConv 1 * Λ.ofConv 1 - f.ofConv 1 * Λ.ofConv 1 = 0
      ring
    have hzero : f * Λ - f.ofConv 1 • Λ = 0 := by
      have hmem : f * Λ - f.ofConv 1 • Λ ∈ I ⊓ J := ⟨hmemI, hmemJ⟩
      rwa [hIJ.inf_eq_bot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hzero
  refine ⟨Λ, hΛ1, fun h => ?_⟩
  apply Module.eval_apply_injective K
  ext φ
  simp only [Module.Dual.eval_apply]
  have hlhs : φ ((TensorProduct.rid K H).toLinearMap
      ((LinearMap.lTensor H Λ.ofConv) (Coalgebra.comul (R := K) h))) =
      (WithConv.toConv φ * Λ).ofConv h := by
    change φ _ = LinearMap.mul' K K (TensorProduct.map φ Λ.ofConv (Coalgebra.comul (R := K) h))
    induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
    | zero => simp
    | tmul h₁ h₂ =>
      simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
        map_smul, smul_eq_mul, TensorProduct.map_tmul, LinearMap.mul'_apply]
      ring
    | add x y hx hy =>
      simp only [map_add]
      rw [hx, hy]
  rw [hlhs, hint (WithConv.toConv φ)]
  simp only [WithConv.ofConv_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm]

private lemma dualComul_eval (K H : Type) [Field K] [Ring H] [HopfAlgebra K H]
    [FiniteDimensional K H] (f : DualHopf K H) (h k : H) :
    LinearMap.mul' K K
      ((TensorProduct.map (evalAt K H h) (evalAt K H k))
        (dualComul (K := K) (H := H) f)) = f.ofConv (h * k) := by
  let e : (H →ₗ[K] K) ≃ₗ[K] DualHopf K H := (WithConv.linearEquiv K (H →ₗ[K] K)).symm
  let w : Module.Dual K H ⊗[K] Module.Dual K H :=
    (TensorProduct.dualDistribEquiv K H H).symm (f.ofConv.comp (LinearMap.mul' K H))
  have hw : TensorProduct.dualDistribEquiv K H H w = f.ofConv.comp (LinearMap.mul' K H) :=
    (TensorProduct.dualDistribEquiv K H H).apply_symm_apply _
  have h1 : ∀ z : Module.Dual K H ⊗[K] Module.Dual K H,
      LinearMap.mul' K K
        ((TensorProduct.map (evalAt K H h) (evalAt K H k))
          (TensorProduct.map e.toLinearMap e.toLinearMap z)) =
      (TensorProduct.dualDistrib K H H z) (h ⊗ₜ[K] k) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp [e, TensorProduct.dualDistrib_apply]
    | add x y hx hy => simp [hx, hy]
  change LinearMap.mul' K K
    ((TensorProduct.map (evalAt K H h) (evalAt K H k))
      (TensorProduct.map e.toLinearMap e.toLinearMap w)) = _
  rw [h1 w]
  have hw' : TensorProduct.dualDistrib K H H w = f.ofConv.comp (LinearMap.mul' K H) := hw
  rw [hw']
  simp

private lemma dualComul_one (K H : Type) [Field K] [Ring H] [HopfAlgebra K H]
    [FiniteDimensional K H] :
    dualComul (K := K) (H := H) 1 = (1 : DualHopf K H) ⊗ₜ[K] (1 : DualHopf K H) := by
  let e : (H →ₗ[K] K) ≃ₗ[K] DualHopf K H := (WithConv.linearEquiv K (H →ₗ[K] K)).symm
  let c : Module.Dual K H := Coalgebra.counit (R := K)
  have h1 : (1 : DualHopf K H) = e c := by ext x; rfl
  have hpull : (1 : DualHopf K H).ofConv.comp (LinearMap.mul' K H) =
      TensorProduct.dualDistribEquiv K H H (c ⊗ₜ[K] c) := by
    apply TensorProduct.ext'
    intro h k
    change algebraMap K K (Coalgebra.counit (R := K) (h * k)) =
      (TensorProduct.dualDistrib K H H (c ⊗ₜ[K] c)) (h ⊗ₜ[K] k)
    simp [TensorProduct.dualDistrib_apply, c, Bialgebra.counit_mul]
  change TensorProduct.map e.toLinearMap e.toLinearMap
    ((TensorProduct.dualDistribEquiv K H H).symm
      ((1 : DualHopf K H).ofConv.comp (LinearMap.mul' K H))) = _
  rw [hpull, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  simp [h1]

private lemma dualAct_one_left (K H A : Type) [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] (x : A ⊗[K] H) :
    dualAct (K := K) (H := H) (A := A) 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a h =>
    simp only [dualAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul,
      LinearMap.comp_apply]
    congr 1
    have hco : (LinearMap.lTensor H (1 : DualHopf K H).ofConv) (Coalgebra.comul (R := K) h) =
        h ⊗ₜ[K] (1 : K) := by
      have h1 : (1 : DualHopf K H).ofConv = Coalgebra.counit (R := K) := by ext y; rfl
      rw [h1]
      exact LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := K) (A := H)) h
    rw [hco]
    simp
  | add x y hx hy => simp [hx, hy]

private lemma dualAct_tmul_one (K H A : Type) [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] (f : DualHopf K H) (b : A) :
    dualAct (K := K) (H := H) (A := A) f (b ⊗ₜ[K] (1 : H)) =
      f.ofConv 1 • (b ⊗ₜ[K] (1 : H)) := by
  simp only [dualAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul,
    LinearMap.comp_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.tmul_smul]

private lemma smashMul_one_left (K H A : Type) [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] [HModuleAlgebra K H A] (b a : A) (h : H) :
    smashMul (K := K) (H := H) (A := A) (b ⊗ₜ[K] (1 : H)) (a ⊗ₜ[K] h) = (b * a) ⊗ₜ[K] h := by
  rw [smashMul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, smashStep_tmul,
    HModuleAlgebra.act_one_left, one_mul]

private lemma dualComul_eval_one_left (K H : Type) [Field K] [Ring H] [HopfAlgebra K H]
    [FiniteDimensional K H] (f : DualHopf K H) :
    (TensorProduct.lid K (DualHopf K H)).toLinearMap
      ((LinearMap.rTensor (DualHopf K H) (evalAt K H 1))
        (dualComul (K := K) (H := H) f)) = f := by
  ext k
  have h1 : ∀ z : DualHopf K H ⊗[K] DualHopf K H,
      ((TensorProduct.lid K (DualHopf K H)).toLinearMap
        ((LinearMap.rTensor (DualHopf K H) (evalAt K H 1)) z)).ofConv k =
      LinearMap.mul' K K
        ((TensorProduct.map (evalAt K H 1) (evalAt K H k)) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul f₁ f₂ => simp
    | add x y hx hy =>
      simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply]
      rw [hx, hy]
  change (_ : DualHopf K H).ofConv k = f.ofConv k
  rw [h1, dualComul_eval, one_mul]

private theorem solution_aux :
    ∀ (K H A : Type) [Field K] [IsAlgClosed K]
      [Ring H] [HopfAlgebra K H] [FiniteDimensional K H]
      [IsSemisimpleRing H] [IsSemisimpleRing (DualHopf K H)]
      [Ring A] [Algebra K A] [FiniteDimensional K A]
      [HModuleAlgebra K H A],
      ∃ N : Submodule K (DoubleSmash K H A),
        (∀ b z, z ∈ N →
          doubleSmashMul (embedA (K := K) (H := H) b) z ∈ N ∧
          doubleSmashMul z (embedA (K := K) (H := H) b) ∈ N) ∧
        IsCompl (LinearMap.range (embedA (K := K) (H := H) (A := A))) N := by
  intro K H A _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨Λ, hΛ1, hΛint⟩ := exists_left_integral K H
  let π₁ : (A ⊗[K] H) →ₗ[K] A :=
    (TensorProduct.rid K A).toLinearMap.comp (LinearMap.lTensor A Λ.ofConv)
  let π : DoubleSmash K H A →ₗ[K] A :=
    (TensorProduct.rid K A).toLinearMap.comp (TensorProduct.map π₁ (evalAt K H 1))
  have hπ_tmul : ∀ (a : A) (h : H) (f : DualHopf K H),
      π ((a ⊗ₜ[K] h) ⊗ₜ[K] f) = f.ofConv 1 • (Λ.ofConv h • a) := by
    intro a h f
    simp [π, π₁]
  have hπ_embed : ∀ a : A, π (embedA (K := K) (H := H) a) = a := by
    intro a
    change π ((a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (1 : DualHopf K H)) = a
    rw [hπ_tmul, hΛ1, one_smul]
    have h1 : (1 : DualHopf K H).ofConv 1 = 1 := by
      change algebraMap K K (Coalgebra.counit (R := K) (1 : H)) = 1
      simp [Bialgebra.counit_one]
    rw [h1, one_smul]
  have hπ_left : ∀ (b : A) (z : DoubleSmash K H A),
      π (doubleSmashMul (embedA (K := K) (H := H) b) z) = b * π z := by
    intro b z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x f =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a h =>
        change π (doubleSmashMul ((b ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (1 : DualHopf K H))
          ((a ⊗ₜ[K] h) ⊗ₜ[K] f)) = _
        rw [doubleSmashMul_tmul, dualComul_one, doubleSmashStep_tmul,
          dualAct_one_left, smashMul_one_left, one_mul, hπ_tmul, hπ_tmul,
          mul_smul_comm, mul_smul_comm]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, mul_add, hx₁, hx₂]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, map_add, mul_add, hz₁, hz₂]
  have hπ_right : ∀ (b : A) (z : DoubleSmash K H A),
      π (doubleSmashMul z (embedA (K := K) (H := H) b)) = π z * b := by
    intro b z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x f =>
      have hstep : doubleSmashMul (x ⊗ₜ[K] f) (embedA (K := K) (H := H) b) =
          smashMul (K := K) (H := H) (A := A) x (b ⊗ₜ[K] (1 : H)) ⊗ₜ[K] f := by
        change doubleSmashMul (x ⊗ₜ[K] f) ((b ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (1 : DualHopf K H)) = _
        rw [doubleSmashMul_tmul]
        have hlift : ∀ w : DualHopf K H ⊗[K] DualHopf K H,
            doubleSmashStep (K := K) x (b ⊗ₜ[K] (1 : H)) (1 : DualHopf K H) w =
            smashMul (K := K) (H := H) (A := A) x (b ⊗ₜ[K] (1 : H)) ⊗ₜ[K]
              (TensorProduct.lid K (DualHopf K H)).toLinearMap
                ((LinearMap.rTensor (DualHopf K H) (evalAt K H 1)) w) := by
          intro w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul f₁ f₂ =>
            rw [doubleSmashStep_tmul, dualAct_tmul_one, map_smul, mul_one]
            simp [TensorProduct.smul_tmul]
          | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂, TensorProduct.tmul_add]
        rw [hlift, dualComul_eval_one_left]
      rw [hstep]
      clear hstep
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a h =>
        have hπx : π (smashMul (K := K) (H := H) (A := A) (a ⊗ₜ[K] h) (b ⊗ₜ[K] (1 : H)) ⊗ₜ[K] f) =
            f.ofConv 1 • π₁ (smashMul (K := K) (H := H) (A := A) (a ⊗ₜ[K] h) (b ⊗ₜ[K] (1 : H))) := by
          simp [π]
        rw [hπx, hπ_tmul, smul_mul_assoc]
        congr 1
        rw [smashMul_tmul]
        have hcomp : π₁ (smashStep (K := K) a b (1 : H) (Coalgebra.comul (R := K) h)) =
            a * HModuleAlgebra.act (K := K)
              ((TensorProduct.rid K H).toLinearMap
                ((LinearMap.lTensor H Λ.ofConv) (Coalgebra.comul (R := K) h))) b := by
          induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
          | zero => simp
          | tmul h₁ h₂ =>
            rw [smashStep_tmul, mul_one]
            simp only [π₁, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
              TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply, mul_smul_comm]
          | add t₁ t₂ ht₁ ht₂ =>
            simp only [map_add, LinearMap.add_apply, mul_add, ht₁, ht₂]
        rw [hcomp, hΛint h]
        simp only [map_smul, LinearMap.smul_apply, HModuleAlgebra.act_one_left,
          mul_smul_comm, smul_mul_assoc]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [map_add, LinearMap.add_apply, TensorProduct.add_tmul, map_add,
          TensorProduct.add_tmul, map_add, add_mul, hx₁, hx₂]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, add_mul, hz₁, hz₂]
  refine ⟨LinearMap.ker π, ?_, ?_⟩
  · intro b z hz
    rw [LinearMap.mem_ker] at hz
    exact ⟨by rw [LinearMap.mem_ker, hπ_left, hz, mul_zero],
      by rw [LinearMap.mem_ker, hπ_right, hz, zero_mul]⟩
  · refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro z ⟨⟨a, rfl⟩, hker⟩
      have hker' : π (embedA (K := K) (H := H) a) = 0 := hker
      rw [hπ_embed] at hker'
      subst hker'
      simp
    · rw [codisjoint_iff, eq_top_iff]
      intro z _
      rw [Submodule.mem_sup]
      refine ⟨embedA (K := K) (H := H) (π z), ⟨π z, rfl⟩,
        z - embedA (K := K) (H := H) (π z), ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hπ_embed, sub_self]

end Proof

end OMA.S_mo_38035

theorem OMA.solution : type_of% @OMA.S_mo_38035.main := OMA.S_mo_38035.solution_aux
