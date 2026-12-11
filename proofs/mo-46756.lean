import OMAStatements.S_mo_46756
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Int.Order.Units
import Mathlib.Topology.Algebra.Group.GroupTopology

open scoped TensorProduct
open OMA.S_mo_46756

namespace OMA.Mo46756Proof

noncomputable section

variable {G R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing R]
variable {M N : Type} [AddCommGroup M] [Module R M] [DistribMulAction G M]
  [SMulCommClass G R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M] [ContinuousSMul G M]
  [AddCommGroup N] [Module R N] [DistribMulAction G N]
  [SMulCommClass G R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [ContinuousConstSMul R N] [ContinuousSMul G N]

private def onCochains (f : M →ₗ[R] N) (hf : Continuous f) (n : ℕ) :
    contCochains G R M n →ₗ[R] contCochains G R N n where
  toFun x := ⟨fun g => f (x.1 g), hf.comp x.2⟩
  map_add' x y := by ext g; exact f.map_add _ _
  map_smul' r x := by ext g; exact f.map_smul _ _

private theorem cochains_comm (f : M →ₗ[R] N) (hf : Continuous f)
    (he : ∀ (g : G) x, f (g • x) = g • f x) (n : ℕ) (x : contCochains G R M n) :
    onCochains f hf (n+1) (contCoboundary G R M n x) =
      contCoboundary G R N n (onCochains f hf n x) := by
  ext g
  simp [onCochains, contCoboundary, map_add, map_sum, map_zsmul, he]

private abbrev cycles (G R M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommRing R] [AddCommGroup M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] [ContinuousSMul G M] (n : ℕ) :=
  ↥(LinearMap.ker (contCoboundary G R M n))

private def onCycles (f : M →ₗ[R] N) (hf : Continuous f)
    (he : ∀ (g : G) x, f (g • x) = g • f x) (n : ℕ) :
    cycles G R M n →ₗ[R] cycles G R N n :=
  ((onCochains f hf n).comp (LinearMap.ker (contCoboundary G R M n)).subtype).codRestrict
    (LinearMap.ker (contCoboundary G R N n)) (by
    intro x
    change contCoboundary G R N n (onCochains f hf n x.1) = 0
    rw [← cochains_comm f hf he, LinearMap.mem_ker.mp x.2, map_zero])

private def rep (n : ℕ) : cycles G R M n →ₗ[R] contCohomology G R M n :=
  match n with
  | 0 => LinearMap.id
  | _n+1 => Submodule.mkQ _

private theorem rep_surj (n : ℕ) : Function.Surjective (rep (G:=G) (R:=R) (M:=M) n) := by
  cases n
  · exact Function.surjective_id
  · exact Submodule.mkQ_surjective _

private def onH (f : M →ₗ[R] N) (hf : Continuous f)
    (he : ∀ (g : G) x, f (g • x) = g • f x) (n : ℕ) :
    contCohomology G R M n →ₗ[R] contCohomology G R N n :=
  match n with
  | 0 => onCycles f hf he 0
  | n+1 => Submodule.liftQ _ ((rep (n+1)).comp (onCycles f hf he (n+1))) (by
      intro x hx
      rcases (show ∃ y, contCoboundary G R M n y = x.1 from hx) with ⟨y, hy⟩
      change (Submodule.Quotient.mk (onCycles f hf he (n+1) x) :
        cohomQuotient G R N n) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨onCochains f hf n y, by
        rw [← cochains_comm f hf he, hy]
        rfl⟩)

private theorem onH_rep (f : M →ₗ[R] N) (hf : Continuous f)
    (he : ∀ (g : G) x, f (g • x) = g • f x) (n : ℕ) (x : cycles G R M n) :
    onH f hf he n (rep n x) = rep n (onCycles f hf he n x) := by
  cases n <;> rfl

private def splitH {ι : Type} [Fintype ι]
    (out : ι → N →ₗ[R] M) (inn : ι → M →ₗ[R] N)
    (hout : ∀ j, Continuous (out j)) (hin : ∀ j, Continuous (inn j))
    (eout : ∀ j (g : G) x, out j (g • x) = g • out j x)
    (ein : ∀ j (g : G) x, inn j (g • x) = g • inn j x)
    (diag : ∀ j x, out j (inn j x) = x)
    (off : ∀ j k, k ≠ j → ∀ x, out j (inn k x) = 0)
    (total : ∀ x, ∑ j, inn j (out j x) = x) (n : ℕ) :
    contCohomology G R N n ≃ₗ[R] (ι → contCohomology G R M n) := by
  classical
  let P := fun j => onH (out j) (hout j) (eout j) n
  let I := fun j => onH (inn j) (hin j) (ein j) n
  have hp (j k : ι) (x : contCohomology G R M n) :
      P j (I k x) = if k = j then x else 0 := by
    obtain ⟨a, rfl⟩ := rep_surj n x
    simp only [P, I, onH_rep]
    split_ifs with h
    · subst k
      congr 1
      ext g
      exact diag j _
    · rw [← map_zero (rep n)]
      congr 1
      ext g
      exact off j k h _
  refine
    { LinearMap.pi P with
      invFun := fun x => ∑ j, I j (x j)
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    obtain ⟨a, rfl⟩ := rep_surj n x
    change (∑ j, I j (P j (rep n a))) = rep n a
    simp only [P, I, onH_rep, ← map_sum]
    congr 1
    ext g
    simpa [onCycles, onCochains, Submodule.coe_sum, Finset.sum_apply] using total (a.1.1 g)
  · intro x
    funext j
    change P j (∑ k, I k (x k)) = x j
    simp [map_sum, hp]

section Tensor

variable {B : Type} [AddCommGroup B] [Module R B]

private def evalTensor (φ : B →ₗ[R] R) : M ⊗[R] B →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap.comp (LinearMap.lTensor M φ)

omit [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] in
private theorem eval_tmul (φ : B →ₗ[R] R) (a : M) (b : B) :
    evalTensor φ (a ⊗ₜ[R] b) = φ b • a := by
  simp [evalTensor]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [ContinuousSMul G M] in
private theorem action_tmul (g : G) (a : M) (b : B) :
    g • (a ⊗ₜ[R] b) = (g • a) ⊗ₜ[R] b :=
  LinearMap.rTensor_tmul _ _ _ _

private def finiteTensorH {ι : Type} [Fintype ι] (b : Module.Basis ι R B) (n : ℕ) :
    contCohomology G R (M ⊗[R] B) n ≃ₗ[R]
      TensorProduct R (contCohomology G R M n) B := by
  classical
  let P : ι → M ⊗[R] B →ₗ[R] M := fun j => evalTensor (b.coord j)
  let I : ι → M →ₗ[R] M ⊗[R] B := fun j => (TensorProduct.mk R M B).flip (b j)
  have hI (j : ι) (a : M) : I j a = a ⊗ₜ[R] b j := rfl
  have hP (φ : B →ₗ[R] R) : Continuous (evalTensor (M:=M) φ) :=
    continuous_iInf_dom (i := φ) continuous_induced_dom
  have h (j k : ι) (a : M) :
      P j (I k a) = (if k = j then (1 : R) else 0) • a := by
    rw [hI, eval_tmul]
    rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  have e := splitH (G:=G) P I (fun j => hP _) (by
    intro j
    rw [continuous_iInf_rng]
    intro φ
    rw [continuous_induced_rng]
    change Continuous fun a : M => evalTensor φ (I j a)
    simp only [hI, eval_tmul]
    change Continuous ((φ (b j)) • (fun a : M => a))
    exact continuous_id'.const_smul _) (by
    intro j g x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      simp only [P, action_tmul, eval_tmul]
      exact (smul_comm g (b.coord j c) a).symm
    | add x y hx hy => simp [smul_add, hx, hy]) (by
    intro j g a
    simp only [hI, action_tmul]) (by
    intro j a; simp [h]) (by
    intro j k hj a; simp [h, hj]) (by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      simp only [hI, P, eval_tmul, TensorProduct.smul_tmul,
        ← TensorProduct.tmul_sum, Module.Basis.coord_apply, b.sum_repr]
    | add x y hx hy => simp [map_add, Finset.sum_add_distrib, hx, hy]) n
  let H := contCohomology G R M n
  let t : H ⊗[R] B ≃ₗ[R] (ι → H) :=
    TensorProduct.congr (LinearEquiv.refl R H) b.equivFun ≪≫ₗ
      TensorProduct.piRight R R H (fun _ : ι => R) ≪≫ₗ
      LinearEquiv.piCongrRight (fun _ => TensorProduct.rid R H)
  exact e.trans t.symm

end Tensor

private theorem degreeZero (f : contCochains G R M 0) (g : Fin 1 → G) :
    (contCoboundary G R M 0 f).1 g =
      g 0 • f.1 (fun _ => 1) - f.1 (fun _ => 1) := by
  have hc : ∀ t : Fin 0 → G, f.1 t = f.1 (fun _ => 1) :=
    fun t => congrArg f.1 (Subsingleton.elim t _)
  simp [contCoboundary, hc, sub_eq_add_neg]

end
end OMA.Mo46756Proof

open OMA.Mo46756Proof

section Counter

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private abbrev R₂ := PadicInt 2
local instance : TopologicalSpace ℤˣ := ⊥
local instance : DiscreteTopology ℤˣ := discreteTopology_bot _
local instance : Algebra R₂ (ZMod 2) := PadicInt.toZMod.toAlgebra
local instance : ContinuousSMul ℤˣ R₂ :=
  ⟨continuous_prod_of_discrete_left.mpr fun g => by
    change Continuous (fun x : R₂ => (g : ℤ) • x)
    exact (continuous_id' : Continuous fun x : R₂ => x).const_smul (g : ℤ)⟩

private theorem counter :
    IsEmpty (contCohomologyTensor ℤˣ 2 R₂ (ZMod 2) 0 ≃ₗ[R₂]
      TensorProduct R₂ (contCohomology ℤˣ R₂ R₂ 0) (ZMod 2)) := by
  have hz (x : contCohomology ℤˣ R₂ R₂ 0) : x = 0 := by
    change cycles ℤˣ R₂ R₂ 0 at x
    have hc := congrArg (fun f : contCochains ℤˣ R₂ R₂ 1 => f.1 (fun _ => -1))
      (LinearMap.mem_ker.mp x.2)
    change (contCoboundary ℤˣ R₂ R₂ 0 x.1).1 _ = 0 at hc
    rw [degreeZero] at hc
    change (-(1 : ℤ)) • x.1.1 (fun _ => 1) - x.1.1 (fun _ => 1) = 0 at hc
    have hneg : -x.1.1 (fun _ => 1) = x.1.1 (fun _ => 1) := by
      simpa only [neg_smul, one_smul, sub_eq_zero] using hc
    have hmul : (2 : R₂) * x.1.1 (fun _ => 1) = 0 := by
      rw [two_mul]
      nth_rw 1 [← hneg]
      exact neg_add_cancel _
    have hzero := (mul_eq_zero.mp hmul).resolve_left (by exact two_ne_zero)
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change x.1.1 g = 0
    rw [Subsingleton.elim g (fun _ => 1)]
    exact hzero
  let : DistribMulAction ℤˣ (R₂ ⊗[R₂] ZMod 2) :=
    instTensorDistribMulAction ℤˣ R₂ R₂ (ZMod 2)
  let : SMulCommClass ℤˣ R₂ (R₂ ⊗[R₂] ZMod 2) :=
    instTensorSMulCommClass ℤˣ R₂ R₂ (ZMod 2)
  let : ContinuousSMul ℤˣ (R₂ ⊗[R₂] ZMod 2) :=
    instContinuousSMulTensorTop ℤˣ R₂ R₂ (ZMod 2)
  let t : R₂ ⊗[R₂] ZMod 2 := (1 : R₂) ⊗ₜ[R₂] (1 : ZMod 2)
  have ht (g : ℤˣ) : g • t = t := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact one_smul _ _
    · change LinearMap.rTensor (ZMod 2)
          (DistribSMul.toLinearMap R₂ R₂ (-1 : ℤˣ)) t = t
      dsimp [t]
      change ((-(1 : ℤ)) • (1 : R₂)) ⊗ₜ[R₂] (1 : ZMod 2) = _
      rw [neg_smul, one_smul, TensorProduct.neg_tmul, ← TensorProduct.tmul_neg]
      congr
  let c : cycles ℤˣ R₂ (R₂ ⊗[R₂] ZMod 2) 0 :=
    ⟨⟨fun _ => t, continuous_const⟩, LinearMap.mem_ker.mpr (by
      ext g
      rw [degreeZero]
      change g 0 • t - t = 0
      rw [ht, sub_self])⟩
  have hright (x : (contCohomology ℤˣ R₂ R₂ 0) ⊗[R₂] ZMod 2) : x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [hz a, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, zero_add]
  refine ⟨fun e => ?_⟩
  have hc : c = 0 := e.injective ((hright (e c)).trans e.map_zero.symm)
  have ht0 : t = 0 := congrArg (fun x : cycles ℤˣ R₂ (R₂ ⊗[R₂] ZMod 2) 0 =>
    x.1.1 (fun _ => 1)) hc
  have h := congrArg (TensorProduct.lid R₂ (ZMod 2)) ht0
  simp [t] at h

theorem OMA.solution : type_of% @OMA.S_mo_46756.main := by
  constructor
  · exact ⟨2, inferInstance, ℤˣ, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, R₂, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, ZMod 2, inferInstance, inferInstance,
      0, counter⟩
  · intro p hp G tG compactG t2G tdG groupG topGroupG
      A addA modA freeA finiteA actionA commA tA topAddA constA contA
      B addB modB freeB finiteB i
    exact ⟨finiteTensorH (G := G) (Module.Free.chooseBasis (PadicInt p) B) i⟩

end
end Counter
