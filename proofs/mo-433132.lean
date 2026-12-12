import OMAStatements.S_mo_433132

-- Problem: Real forms of complex Lie algebras with specified semisimple part (MathOverflow 433132)
-- Disproof via the 5-dimensional complex Lie algebra g = C^2 ⋊ sl_2(C).

namespace OMA.P433132

noncomputable section

open OMA.S_mo_433132
open scoped TensorProduct

section ComplexificationHelpers

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

def z01 (M : Type*) [AddCommGroup M] [Module ℝ M] : (ℂ ⊗[ℝ] M) →ₗ[ℝ] M :=
  TensorProduct.lift ((LinearMap.lsmul ℝ M).comp Complex.reLm)

def z02 (M : Type*) [AddCommGroup M] [Module ℝ M] : (ℂ ⊗[ℝ] M) →ₗ[ℝ] M :=
  TensorProduct.lift ((LinearMap.lsmul ℝ M).comp Complex.imLm)

@[simp]
lemma z03 (z : ℂ) (m : M) : z01 M (z ⊗ₜ[ℝ] m) = z.re • m := rfl

@[simp]
lemma z04 (z : ℂ) (m : M) : z02 M (z ⊗ₜ[ℝ] m) = z.im • m := rfl

lemma z05 (x : ℂ ⊗[ℝ] M) :
    x = (1 : ℂ) ⊗ₜ[ℝ] z01 M x + Complex.I ⊗ₜ[ℝ] z02 M x := by
  refine x.induction_on (by simp) (fun z m => ?_) (fun u v hu hv => ?_)
  · simp only [z03, z04, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  · simp only [map_add, TensorProduct.tmul_add]
    rw [add_add_add_comm, ← hu, ← hv]

lemma z06 (c : ℂ) (x : ℂ ⊗[ℝ] M) :
    z01 M (c • x) = c.re • z01 M x - c.im • z02 M x := by
  refine x.induction_on (by simp) (fun z m => ?_) (fun u v hu hv => ?_)
  · rw [TensorProduct.smul_tmul', smul_eq_mul, z03, z03, z04,
      Complex.mul_re, sub_smul, smul_smul, smul_smul]
  · simp only [smul_add, map_add, hu, hv]
    abel

lemma z07 (c : ℂ) (x : ℂ ⊗[ℝ] M) :
    z02 M (c • x) = c.re • z02 M x + c.im • z01 M x := by
  refine x.induction_on (by simp) (fun z m => ?_) (fun u v hu hv => ?_)
  · rw [TensorProduct.smul_tmul', smul_eq_mul, z04, z04, z03,
      Complex.mul_im, add_smul, smul_smul, smul_smul]
  · simp only [smul_add, map_add, hu, hv]
    abel

lemma z08 {N : Submodule ℝ M} {w : ℂ ⊗[ℝ] M}
    (hw : w ∈ N.baseChange ℂ) : z01 M w ∈ N ∧ z02 M w ∈ N := by
  rw [Submodule.baseChange_eq_span] at hw
  refine Submodule.span_induction
    (p := fun w _ => z01 M w ∈ N ∧ z02 M w ∈ N) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨by simpa using hm, by simp⟩
  · simp
  · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    exact ⟨by rw [map_add]; exact N.add_mem hu1 hv1, by rw [map_add]; exact N.add_mem hu2 hv2⟩
  · rintro c u _ ⟨hu1, hu2⟩
    refine ⟨?_, ?_⟩
    · rw [z06]
      exact N.sub_mem (N.smul_mem _ hu1) (N.smul_mem _ hu2)
    · rw [z07]
      exact N.add_mem (N.smul_mem _ hu2) (N.smul_mem _ hu1)

lemma z09 {N : Submodule ℝ M} {m : M}
    (h : (1 : ℂ) ⊗ₜ[ℝ] m ∈ N.baseChange ℂ) : m ∈ N := by
  have := (z08 h).1
  simpa using this

lemma z10 [Module.Finite ℂ (ℂ ⊗[ℝ] M)] : Module.Finite ℝ M := by
  let b := Module.Basis.ofVectorSpace ℝ M
  let bc := b.baseChange ℂ
  have : Finite (Module.Basis.ofVectorSpaceIndex ℝ M) :=
    (FiniteDimensional.fintypeBasisIndex bc).finite
  exact Module.Finite.of_basis b

lemma z11 [Module.Finite ℝ M] :
    Module.finrank ℂ (ℂ ⊗[ℝ] M) = Module.finrank ℝ M := by
  let b := Module.finBasis ℝ M
  rw [Module.finrank_eq_card_basis (b.baseChange ℂ), Fintype.card_fin]

def z12 (N : Submodule ℝ M) : (N.baseChange ℂ) →ₗ[ℝ] N where
  toFun w := ⟨z01 M w.1, (z08 w.2).1⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def z13 (N : Submodule ℝ M) : (N.baseChange ℂ) →ₗ[ℝ] N where
  toFun w := ⟨z02 M w.1, (z08 w.2).2⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def z14 (N : Submodule ℝ M) : (ℂ ⊗[ℝ] N) →ₗ[ℂ] N.baseChange ℂ where
  toFun x :=
    ⟨TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := ℂ) (M := ℂ)) N.subtype x, by
      refine x.induction_on (by simp) (fun z n => ?_) (fun u v hu hv => ?_)
      · simpa using N.tmul_mem_baseChange_of_mem z n.2
      · rw [map_add]; exact Submodule.add_mem _ hu hv⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def z15 (N : Submodule ℝ M) : (ℂ ⊗[ℝ] N) ≃ₗ[ℂ] N.baseChange ℂ where
  toFun := z14 N
  invFun w := (1 : ℂ) ⊗ₜ[ℝ] z12 N w + Complex.I ⊗ₜ[ℝ] z13 N w
  map_add' := (z14 N).map_add
  map_smul' := (z14 N).map_smul
  left_inv x := by
    refine x.induction_on (by simp) (fun z n => ?_) (fun u v hu hv => ?_)
    · have h1 : z12 N (z14 N (z ⊗ₜ[ℝ] n)) = z.re • n := by
        ext; simp [z12, z14]
      have h2 : z13 N (z14 N (z ⊗ₜ[ℝ] n)) = z.im • n := by
        ext; simp [z13, z14]
      dsimp only
      rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      congr 1
      apply Complex.ext <;> simp
    · dsimp only at hu hv ⊢
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
        add_add_add_comm, hu, hv]
  right_inv w := by
    ext
    simp only [z14, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply, Submodule.coe_subtype,
      z12, z13]
    exact (z05 w.1).symm

lemma z16 [Module.Finite ℝ M] (N : Submodule ℝ M) :
    Module.finrank ℂ (N.baseChange ℂ) = Module.finrank ℝ N := by
  rw [← (z15 N).finrank_eq, z11]

def z17 {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (f : L₁ →ₗ⁅ℝ⁆ L₂) :
    (ℂ ⊗[ℝ] L₁) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L₂) :=
  let F := TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := ℂ) (M := ℂ)) f.toLinearMap
  { toFun := F
    map_add' := F.map_add
    map_smul' := F.map_smul
    map_lie' := fun {x y} => by
      refine x.induction_on (by simp) (fun a u => ?_) (fun u v hu hv => ?_)
      · refine y.induction_on (by simp) (fun b w => ?_) (fun w₁ w₂ hw₁ hw₂ => ?_)
        · simp [F]
        · rw [lie_add, map_add, map_add, lie_add, hw₁, hw₂]
      · rw [add_lie, map_add, map_add, add_lie, hu, hv] }

@[simp]
lemma z18 {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (f : L₁ →ₗ⁅ℝ⁆ L₂) (z : ℂ) (x : L₁) :
    z17 f (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] f x := rfl

lemma z19 {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] {f : L₁ →ₗ⁅ℝ⁆ L₂} (hf : Function.Injective f) :
    Function.Injective (z17 f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hre : f (z01 L₁ x) = z01 L₂ (z17 f x) := by
    refine x.induction_on (by simp) (fun z u => by simp) (fun u v hu hv => by simp [hu, hv])
  have him : f (z02 L₁ x) = z02 L₂ (z17 f x) := by
    refine x.induction_on (by simp) (fun z u => by simp) (fun u v hu hv => by simp [hu, hv])
  rw [hx, map_zero] at hre him
  have h1 : z01 L₁ x = 0 := hf (hre.trans (map_zero f).symm)
  have h2 : z02 L₁ x = 0 := hf (him.trans (map_zero f).symm)
  rw [z05 x, h1, h2]
  simp

lemma z20 {k L₁ L₂ : Type*} [CommRing k] [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂] {f : L₁ →ₗ⁅k⁆ L₂} (hf : Function.Surjective f)
    (I : LieIdeal k L₁) [LieAlgebra.IsSolvable I] :
    LieAlgebra.IsSolvable (LieIdeal.map f I) := by
  let g : I →ₗ⁅k⁆ LieIdeal.map f I :=
    { toFun := fun x => ⟨f x.1, LieIdeal.mem_map x.2⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp
      map_lie' := fun {_ _} => by ext; simp }
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := LieIdeal.mem_map_of_surjective hf hy
    exact ⟨x, rfl⟩
  exact hg.lieAlgebra_isSolvable

end ComplexificationHelpers

section Counterexample

local instance instLieRingMatrix (n : Type*) [DecidableEq n] [Fintype n]
    (k : Type*) [CommRing k] : LieRing (Matrix n n k) :=
  LieRing.ofAssociativeRing

/-- The 5-dimensional Lie algebra `k² ⋊ sl₂(k)` realized as block upper-triangular `3 × 3`
matrices `[[A, v], [0, 0]]` with `trace A = 0`. -/
def z21 (k : Type*) [Field k] : LieSubalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {M | M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0 ∧ M 0 0 + M 1 1 = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.add_apply, hA.1, hA.2.1, hA.2.2.1,
      hB.1, hB.2.1, hB.2.2.1, add_zero]
    linear_combination hA.2.2.2 + hB.2.2.2
  smul_mem' c {A} hA := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.smul_apply, smul_eq_mul, hA.1, hA.2.1,
      hA.2.2.1, mul_zero]
    linear_combination c * hA.2.2.2
  lie_mem' {A B} hA hB := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three, hA.1, hA.2.1, hA.2.2.1, hB.1, hB.2.1, hB.2.2.1, zero_mul, mul_zero,
        add_zero, sub_self]
    ring

abbrev z22 := z21 ℂ
abbrev z23 := z21 ℝ

def z24 : z22 ≃ₗ[ℂ] (Fin 5 → ℂ) where
  toFun M := ![M.1 0 0, M.1 0 1, M.1 1 0, M.1 0 2, M.1 1 2]
  invFun v :=
    ⟨!![v 0, v 1, v 3; v 2, -v 0, v 4; 0, 0, 0], by
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv M := by
    ext i j
    have hM := M.2
    have h11 : M.1 1 1 = -M.1 0 0 := eq_neg_of_add_eq_zero_right hM.2.2.2
    fin_cases i <;> fin_cases j <;> simp [hM.1, hM.2.1, hM.2.2.1, h11]
  right_inv _ := by ext i; fin_cases i <;> rfl

instance z25 : Module.Finite ℂ z22 :=
  Module.Finite.equiv z24.symm

lemma z26 : Module.finrank ℂ z22 = 5 := by
  rw [z24.finrank_eq, Module.finrank_fin_fun]

/-- The 2-dimensional abelian radical `ℂ²` of `z22 = ℂ² ⋊ sl₂(ℂ)`. -/
def z27 : LieIdeal ℂ z22 where
  carrier := {M : z22 | M.1 0 0 = 0 ∧ M.1 0 1 = 0 ∧ M.1 1 0 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1], by simp [hA.2.2, hB.2.2]⟩
  smul_mem' _ {A} hA := ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2]⟩
  lie_mem {A B} hB := by
    have hA := A.2
    have hB0 := B.2
    have hB11 : B.1 1 1 = 0 := by linear_combination hB0.2.2.2 - hB.1
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three,
        hA.1, hA.2.1, hB0.1, hB0.2.1, hB.1, hB.2.1, hB.2.2, hB11]

instance z28 : IsLieAbelian z27 where
  trivial A B := by
    ext i j
    have hA := A.1.2; have hB := B.1.2
    have hAr := A.2; have hBr := B.2
    have hA11 : A.1.1 1 1 = 0 := by linear_combination hA.2.2.2 - hAr.1
    have hB11 : B.1.1 1 1 = 0 := by linear_combination hB.2.2.2 - hBr.1
    fin_cases i <;> fin_cases j <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three,
        hA.1, hA.2.1, hA.2.2.1, hB.1, hB.2.1, hB.2.2.1,
        hAr.1, hAr.2.1, hAr.2.2, hBr.1, hBr.2.1, hBr.2.2, hA11, hB11]

def z29 : z27 ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun M := ![M.1.1 0 2, M.1.1 1 2]
  invFun v :=
    ⟨⟨!![0, 0, v 0; 0, 0, v 1; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩, ⟨rfl, rfl, rfl⟩⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv M := by
    ext i j
    have hM := M.1.2; have hMr := M.2
    have h11 : M.1.1 1 1 = 0 := by linear_combination hM.2.2.2 - hMr.1
    fin_cases i <;> fin_cases j <;>
      simp [hM.1, hM.2.1, hM.2.2.1, hMr.1, hMr.2.1, hMr.2.2, h11]
  right_inv _ := by ext i; fin_cases i <;> rfl

lemma z30 : Module.finrank ℂ z27 = 2 := by
  rw [z29.finrank_eq, Module.finrank_fin_fun]

lemma z31 : z27 ≠ ⊥ := by
  intro h
  let v0 : z22 := ⟨!![0, 0, 1; 0, 0, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩
  have hv0 : v0 ∈ z27 := ⟨rfl, rfl, rfl⟩
  rw [h, LieSubmodule.mem_bot] at hv0
  have : v0.1 0 2 = 0 := by rw [hv0]; rfl
  exact one_ne_zero this

lemma z32 : ¬ LieAlgebra.IsSemisimple ℂ z22 := by
  intro _
  exact z31 (LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable z27)

lemma z33 (x : z22) (hx : ∀ y ∈ z27, ⁅x, y⁆ = 0) : x ∈ z27 := by
  let v0 : z22 := ⟨!![0, 0, 1; 0, 0, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩
  let v1 : z22 := ⟨!![0, 0, 0; 0, 0, 1; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩
  have h0 := hx v0 ⟨rfl, rfl, rfl⟩
  have h1 := hx v1 ⟨rfl, rfl, rfl⟩
  have h00 : (⁅x, v0⁆ : z22).1 0 2 = 0 := by rw [h0]; rfl
  have h10 : (⁅x, v0⁆ : z22).1 1 2 = 0 := by rw [h0]; rfl
  have h01 : (⁅x, v1⁆ : z22).1 0 2 = 0 := by rw [h1]; rfl
  have hx22 : x.1 2 2 = 0 := x.2.2.2.1
  simp [v0, v1, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, hx22] at h00 h10 h01
  exact ⟨h00, h01, h10⟩

/-- The Levi subalgebra `sl₂(ℂ)` inside `z22 = ℂ² ⋊ sl₂(ℂ)`. -/
def z34 : LieSubalgebra ℂ z22 where
  carrier := {M : z22 | M.1 0 2 = 0 ∧ M.1 1 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  smul_mem' _ {A} hA := ⟨by simp [hA.1], by simp [hA.2]⟩
  lie_mem' {A B} hA hB := by
    have hA0 := A.2; have hB0 := B.2
    refine ⟨?_, ?_⟩ <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three,
        hA0.2.2.1, hB0.2.2.1, hA.1, hA.2, hB.1, hB.2]

def z35 : z34 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun M := ![M.1.1 0 0, M.1.1 0 1, M.1.1 1 0]
  invFun v :=
    ⟨⟨!![v 0, v 1, 0; v 2, -v 0, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩, ⟨rfl, rfl⟩⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv M := by
    ext i j
    have hM := M.1.2; have hMl := M.2
    have h11 : M.1.1 1 1 = -M.1.1 0 0 := eq_neg_of_add_eq_zero_right hM.2.2.2
    fin_cases i <;> fin_cases j <;>
      simp [hM.1, hM.2.1, hM.2.2.1, hMl.1, hMl.2, h11]
  right_inv _ := by ext i; fin_cases i <;> rfl

lemma z36 : Module.finrank ℂ z34 = 3 := by
  rw [z35.finrank_eq, Module.finrank_fin_fun]

def z37 : z34 := ⟨⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩, ⟨rfl, rfl⟩⟩
def z38 : z34 := ⟨⟨!![0, 0, 0; 1, 0, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩, ⟨rfl, rfl⟩⟩
def z39 : z34 := ⟨⟨!![1, 0, 0; 0, -1, 0; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩, ⟨rfl, rfl⟩⟩

lemma z40 (x : z34) :
    x = (x.1.1 0 0) • z39 + (x.1.1 0 1) • z37 + (x.1.1 1 0) • z38 := by
  ext i j
  have hM := x.1.2; have hMl := x.2
  have h11 : x.1.1 1 1 = -x.1.1 0 0 := eq_neg_of_add_eq_zero_right hM.2.2.2
  fin_cases i <;> fin_cases j <;>
    simp [z39, z37, z38, hM.1, hM.2.1, hM.2.2.1, hMl.1, hMl.2, h11]

lemma z41 : ⁅z37, z38⁆ = z39 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [z37, z38, z39, LieRing.of_associative_ring_bracket]

lemma z42 : ⁅z38, z37⁆ = -z39 := by
  rw [← lie_skew, z41]

lemma z43 : ⁅z39, z37⁆ = (2 : ℂ) • z37 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [z37, z39, LieRing.of_associative_ring_bracket]
  norm_num

lemma z44 : ⁅z37, z39⁆ = (-2 : ℂ) • z37 := by
  rw [← lie_skew, z43, neg_smul]

lemma z45 : ⁅z39, z38⁆ = (-2 : ℂ) • z38 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [z38, z39, LieRing.of_associative_ring_bracket]
  norm_num

lemma z46 : ⁅z38, z39⁆ = (2 : ℂ) • z38 := by
  rw [← lie_skew, z45, neg_smul, neg_neg]

lemma z47 (I : LieIdeal ℂ z34) (hH : z39 ∈ I) : I = ⊤ := by
  have hE : z37 ∈ I := by
    have h1 := I.lie_mem (x := z37) hH
    rw [z44] at h1
    have h2 := I.smul_mem ((-2 : ℂ)⁻¹) h1
    simpa [smul_smul] using h2
  have hF : z38 ∈ I := by
    have h1 := I.lie_mem (x := z38) hH
    rw [z46] at h1
    have h2 := I.smul_mem ((2 : ℂ)⁻¹) h1
    simpa [smul_smul] using h2
  rw [eq_top_iff]
  intro x _
  rw [z40 x]
  exact I.add_mem (I.add_mem (I.smul_mem _ hH) (I.smul_mem _ hE)) (I.smul_mem _ hF)

lemma z48 (a b c : ℂ) :
    ⁅z37, ⁅z37, a • z39 + b • z37 + c • z38⁆⁆ = (-2 * c) • z37 := by
  simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, zero_add,
    z44, z41, smul_smul, mul_comm c (-2)]

lemma z49 (a b c : ℂ) :
    ⁅z38, ⁅z38, a • z39 + b • z37 + c • z38⁆⁆ = (-2 * b) • z38 := by
  simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, zero_add,
    z46, z42, lie_neg, smul_neg, smul_smul]
  rw [← neg_smul, show -(b * (2 : ℂ)) = -2 * b by ring]

instance z50 : LieAlgebra.IsSimple ℂ z34 where
  non_abelian h := by
    have hEF : ⁅z37, z38⁆ = 0 := h.trivial z37 z38
    rw [z41] at hEF
    have : z39.1.1 0 0 = 0 := by rw [hEF]; rfl
    exact one_ne_zero this
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      have hne : ∃ x ∈ I, x ≠ 0 := by
        by_contra h
        push Not at h
        apply hI
        ext x
        simp only [LieSubmodule.mem_bot]
        exact ⟨fun hx => h x hx, fun hx => hx ▸ I.zero_mem⟩
      obtain ⟨x, hxI, hx0⟩ := hne
      have hx_eq : x = (x.1.1 0 0) • z39 + (x.1.1 0 1) • z37 + (x.1.1 1 0) • z38 :=
        z40 x
      by_cases hc : x.1.1 1 0 ≠ 0
      · have hmem := I.lie_mem (x := z37) (I.lie_mem (x := z37) hxI)
        rw [hx_eq, z48] at hmem
        have hE : z37 ∈ I := by
          have hnz : (-2 * x.1.1 1 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hc
          have hsm := I.smul_mem ((-2 * x.1.1 1 0)⁻¹) hmem
          rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsm
          exact hsm
        have hH : z39 ∈ I := by
          have hsm := I.lie_mem (x := z38) hE
          rw [z42] at hsm
          simpa using I.neg_mem hsm
        exact z47 I hH
      · push Not at hc
        by_cases hb : x.1.1 0 1 ≠ 0
        · have hmem := I.lie_mem (x := z38) (I.lie_mem (x := z38) hxI)
          rw [hx_eq, z49] at hmem
          have hF : z38 ∈ I := by
            have hnz : (-2 * x.1.1 0 1 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hb
            have hsm := I.smul_mem ((-2 * x.1.1 0 1)⁻¹) hmem
            rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsm
            exact hsm
          have hH : z39 ∈ I := by
            rw [← z41]
            exact I.lie_mem (x := z37) hF
          exact z47 I hH
        · push Not at hb
          have ha : x.1.1 0 0 ≠ 0 := by
            intro ha0
            apply hx0
            rw [hx_eq, ha0, hb, hc]
            simp
          rw [hx_eq, hb, hc, zero_smul, add_zero, zero_smul, add_zero] at hxI
          have hH : z39 ∈ I := by
            have hsm := I.smul_mem (x.1.1 0 0)⁻¹ hxI
            rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hsm
            exact hsm
          exact z47 I hH

def z51 : z22 →ₗ⁅ℂ⁆ z34 where
  toFun M :=
    ⟨⟨!![M.1 0 0, M.1 0 1, 0; M.1 1 0, M.1 1 1, 0; 0, 0, 0],
      ⟨rfl, rfl, rfl, M.2.2.2.2⟩⟩, ⟨rfl, rfl⟩⟩
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_lie' {A B} := by
    ext i j
    have hA := A.2; have hB := B.2
    fin_cases i <;> fin_cases j <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three,
        hA.1, hA.2.1, hB.1, hB.2.1]

lemma z52 : Function.Surjective z51 := by
  intro y
  refine ⟨y.1, ?_⟩
  ext i j
  have hy := y.1.2; have hyl := y.2
  fin_cases i <;> fin_cases j <;> simp [z51, hy.1, hy.2.1, hy.2.2.1, hyl.1, hyl.2]

lemma z53 : z51.ker = z27 := by
  ext M
  simp only [LieHom.mem_ker, z27, LieSubmodule.mem_mk_iff', Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h00 : (z51 M).1.1 0 0 = 0 := by rw [h]; rfl
    have h01 : (z51 M).1.1 0 1 = 0 := by rw [h]; rfl
    have h10 : (z51 M).1.1 1 0 = 0 := by rw [h]; rfl
    exact ⟨h00, h01, h10⟩
  · rintro ⟨h00, h01, h10⟩
    ext i j
    have h11 : M.1 1 1 = 0 := by linear_combination M.2.2.2.2 - h00
    fin_cases i <;> fin_cases j <;> simp [z51, h00, h01, h10, h11]

lemma z54 : LieAlgebra.radical ℂ z22 = z27 := by
  apply le_antisymm
  · let J : LieIdeal ℂ z34 := LieIdeal.map z51 (LieAlgebra.radical ℂ z22)
    have : LieAlgebra.IsSolvable J :=
      z20 z52 (LieAlgebra.radical ℂ z22)
    have hJ_bot : J = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable J
    intro x hx
    rw [← z53, LieHom.mem_ker]
    have : z51 x ∈ J := LieIdeal.mem_map hx
    rwa [hJ_bot, LieSubmodule.mem_bot] at this
  · exact le_sSup (inferInstance : LieAlgebra.IsSolvable z27)

lemma z55 : IsCompl z27.toSubmodule z34.toSubmodule := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    rintro M ⟨hMr, hMl⟩
    rw [Submodule.mem_bot]
    ext i j
    have hM := M.2
    have h11 : M.1 1 1 = 0 := by linear_combination hM.2.2.2 - hMr.1
    fin_cases i <;> fin_cases j <;>
      simp [hM.1, hM.2.1, hM.2.2.1, hMr.1, hMr.2.1, hMr.2.2, hMl.1, hMl.2, h11]
  · rw [codisjoint_iff, eq_top_iff]
    intro M _
    rw [Submodule.mem_sup]
    let mRad : z22 := ⟨!![0, 0, M.1 0 2; 0, 0, M.1 1 2; 0, 0, 0], ⟨rfl, rfl, rfl, by simp⟩⟩
    let mLevi : z22 := (z51 M).1
    refine ⟨mRad, ⟨rfl, rfl, rfl⟩, mLevi, (z51 M).2, ?_⟩
    ext i j
    have hM := M.2
    fin_cases i <;> fin_cases j <;>
      simp [mRad, mLevi, z51, hM.1, hM.2.1, hM.2.2.1]

lemma z56 : IsLeviSubalgebra ℂ z22 z34 := by
  refine ⟨inferInstance, ?_⟩
  rw [z54]
  exact z55

/-- `z23 = ℝ² ⋊ sl₂(ℝ)` is a real form of `z22 = ℂ² ⋊ sl₂(ℂ)`. -/
def z57 (A : z23) : z22 :=
  ⟨A.1.map Complex.ofReal, by
    refine ⟨by simp [A.2.1], by simp [A.2.2.1], by simp [A.2.2.2.1], ?_⟩
    simp only [Matrix.map_apply]
    exact_mod_cast A.2.2.2.2⟩

lemma z58 (A B : z23) : z57 (A + B) = z57 A + z57 B := by
  ext i j; simp [z57]

lemma z59 (r : ℝ) (A : z23) :
    z57 (r • A) = (r : ℂ) • z57 A := by
  ext i j; simp [z57]

lemma z60 (A B : z23) : z57 ⁅A, B⁆ = ⁅z57 A, z57 B⁆ := by
  ext i j
  simp [z57, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three]

def z61 : z22 →ₗ[ℝ] z23 where
  toFun M := ⟨M.1.map Complex.re, by
    refine ⟨by simp [M.2.1], by simp [M.2.2.1], by simp [M.2.2.2.1], ?_⟩
    simpa using congr_arg Complex.re M.2.2.2.2⟩
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp

def z62 : z22 →ₗ[ℝ] z23 where
  toFun M := ⟨M.1.map Complex.im, by
    refine ⟨by simp [M.2.1], by simp [M.2.2.1], by simp [M.2.2.2.1], ?_⟩
    simpa using congr_arg Complex.im M.2.2.2.2⟩
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp

def z63 : (ℂ ⊗[ℝ] z23) →ₗ[ℝ] z22 :=
  TensorProduct.lift
    { toFun := fun z =>
        { toFun := fun A => z • z57 A
          map_add' := fun A B => by rw [z58, smul_add]
          map_smul' := fun r A => by
            rw [z59, RingHom.id_apply]
            change z • ((r : ℂ) • z57 A) = (r : ℂ) • (z • z57 A)
            rw [smul_smul, smul_smul, mul_comm] }
      map_add' := fun _ _ => by ext A : 1; exact add_smul _ _ _
      map_smul' := fun r z => by
        ext A : 1
        change ((r : ℂ) * z) • z57 A = (r : ℂ) • (z • z57 A)
        rw [mul_smul] }

@[simp]
lemma z64 (z : ℂ) (A : z23) : z63 (z ⊗ₜ[ℝ] A) = z • z57 A := rfl

def z65 : (ℂ ⊗[ℝ] z23) ≃ₗ⁅ℂ⁆ z22 where
  toFun := z63
  invFun M := (1 : ℂ) ⊗ₜ[ℝ] z61 M + Complex.I ⊗ₜ[ℝ] z62 M
  map_add' := z63.map_add
  map_smul' c x := by
    refine x.induction_on (by simp) (fun z A => ?_) (fun u v hu hv => ?_)
    · simp [TensorProduct.smul_tmul', smul_smul]
    · simp only [smul_add, map_add, hu, hv]
  map_lie' {x y} := by
    refine x.induction_on (by simp) (fun a u => ?_) (fun u v hu hv => ?_)
    · refine y.induction_on (by simp) (fun b w => ?_) (fun w₁ w₂ hw₁ hw₂ => ?_)
      · simp only [LieAlgebra.ExtendScalars.bracket_tmul, z64, z60,
          smul_lie, lie_smul, smul_smul, mul_comm a b]
      · rw [lie_add, map_add, map_add, lie_add, hw₁, hw₂]
    · rw [add_lie, map_add, map_add, add_lie, hu, hv]
  left_inv x := by
    refine x.induction_on (by simp) (fun z A => ?_) (fun u v hu hv => ?_)
    · have h1 : z61 (z • z57 A) = z.re • A := by ext i j; simp [z61, z57]
      have h2 : z62 (z • z57 A) = z.im • A := by ext i j; simp [z62, z57]
      dsimp only
      rw [z64, h1, h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      congr 1
      apply Complex.ext <;> simp
    · dsimp only at hu hv ⊢
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
        add_add_add_comm, hu, hv]
  right_inv M := by
    ext i j
    change ((1 : ℂ) * ((M.1 i j).re : ℂ) + Complex.I * ((M.1 i j).im : ℂ)) = M.1 i j
    rw [one_mul, mul_comm Complex.I, Complex.re_add_im]

lemma z66 :
    ∃ (g₀ : Type) (_ : LieRing g₀) (_ : LieAlgebra ℝ g₀), IsRealForm g₀ z22 :=
  ⟨z23, inferInstance, inferInstance, ⟨z65⟩⟩

end Counterexample

section Sl2Real

local instance instLieRingMatrix2 : LieRing (Matrix (Fin 2) (Fin 2) ℝ) :=
  LieRing.ofAssociativeRing

abbrev z67 := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

def z68 : z67 := LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℝ)
def z69 : z67 := LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : ℝ)
def z70 : z67 := LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℝ)

lemma z71 : z70 ≠ 0 := by
  intro h
  have : z70.1 0 0 = 0 := by rw [h]; rfl
  simp [z70] at this

lemma z72 : ⁅z70, z68⁆ = (2 : ℝ) • z68 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z70, z68, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single_apply]
  norm_num

lemma z73 : ⁅z70, z69⁆ = (-2 : ℝ) • z69 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z70, z69, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single_apply]
  norm_num

def z74 : z67 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![A.1 0 1, A.1 1 0, A.1 0 0]
  invFun v := v 0 • z68 + v 1 • z69 + v 2 • z70
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv A := by
    ext i j
    have htr : A.1 0 0 + A.1 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
    have h11 : A.1 1 1 = -A.1 0 0 := eq_neg_of_add_eq_zero_right htr
    fin_cases i <;> fin_cases j <;> simp [z68, z69, z70, h11]
  right_inv _ := by
    ext i; fin_cases i <;> simp [z68, z69, z70]

def z75 : Module.Basis (Fin 3) ℝ z67 :=
  Module.Basis.ofEquivFun z74

lemma z76 : Module.finrank ℝ z67 = 3 := by
  rw [z74.finrank_eq, Module.finrank_fin_fun]

lemma z77 : z75 0 = z68 := by
  apply z74.injective
  ext i; fin_cases i <;> simp [z75, z74, z68]

lemma z78 : z75 1 = z69 := by
  apply z74.injective
  ext i; fin_cases i <;> simp [z75, z74, z69]

lemma z79 : z75 2 = z70 := by
  apply z74.injective
  ext i; fin_cases i <;> simp [z75, z74, z70]

lemma z80 : killingForm ℝ z67 z70 z70 = 8 := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ z75,
    Matrix.trace, Fin.sum_univ_three]
  have h0 : LinearMap.toMatrix z75 z75
      (LieAlgebra.ad ℝ z67 z70 ∘ₗ LieAlgebra.ad ℝ z67 z70) 0 0 = 4 := by
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      z77, z72, lie_smul, z72, smul_smul, map_smul,
      ← z77, z75.repr_self]
    norm_num
  have h1 : LinearMap.toMatrix z75 z75
      (LieAlgebra.ad ℝ z67 z70 ∘ₗ LieAlgebra.ad ℝ z67 z70) 1 1 = 4 := by
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      z78, z73, lie_smul, z73, smul_smul, map_smul,
      ← z78, z75.repr_self]
    norm_num
  have h2 : LinearMap.toMatrix z75 z75
      (LieAlgebra.ad ℝ z67 z70 ∘ₗ LieAlgebra.ad ℝ z67 z70) 2 2 = 0 := by
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      z79, lie_self, lie_zero, map_zero]
    rfl
  change LinearMap.toMatrix z75 z75
      (LieAlgebra.ad ℝ z67 z70 ∘ₗ LieAlgebra.ad ℝ z67 z70) 0 0 +
    LinearMap.toMatrix z75 z75
      (LieAlgebra.ad ℝ z67 z70 ∘ₗ LieAlgebra.ad ℝ z67 z70) 1 1 +
    LinearMap.toMatrix z75 z75
      (LieAlgebra.ad ℝ z67 z70 ∘ₗ LieAlgebra.ad ℝ z67 z70) 2 2 = 8
  rw [h0, h1, h2]
  norm_num

end Sl2Real

section MainDisproof

local instance instLieRingMatrix2' : LieRing (Matrix (Fin 2) (Fin 2) ℝ) :=
  LieRing.ofAssociativeRing

local instance instLieRingEnd' (M : Type*) [AddCommGroup M] [Module ℝ M] :
    LieRing (Module.End ℝ M) :=
  LieRing.ofAssociativeRing

lemma z81 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hneg : ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0) :
    LieAlgebra.IsKilling ℝ L where
  killingCompl_top_eq_bot := by
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    by_contra hx0
    have h0 : killingForm ℝ L x x = 0 :=
      (LieIdeal.mem_killingCompl ℝ L ⊤).mp hx x (LieSubmodule.mem_top x)
    linarith [hneg x hx0]

lemma z82 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] [LieAlgebra.IsKilling ℝ L] :
    LieAlgebra.derivedSeries ℝ L 1 = ⊤ := by
  let I := LieAlgebra.derivedSeries ℝ L 1
  have hcompl : IsCompl I I.killingCompl := I.isCompl_killingCompl
  have : IsLieAbelian I.killingCompl := by
    constructor
    intro x y
    ext
    have h1 : ⁅(x : L), (y : L)⁆ ∈ I :=
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    have h2 : ⁅(x : L), (y : L)⁆ ∈ I.killingCompl := I.killingCompl.lie_mem y.2
    have h3 : ⁅(x : L), (y : L)⁆ ∈ I ⊓ I.killingCompl := ⟨h1, h2⟩
    rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at h3
    exact h3
  have hbot : I.killingCompl = ⊥ := LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian _
  rw [hbot] at hcompl
  have htop : I ⊔ ⊥ = ⊤ := hcompl.codisjoint.eq_top
  simpa [I] using htop

lemma z83 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] (hneg : ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0) :
    LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L) where
  killingCompl_top_eq_bot := by
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    set u := z01 L x
    set v := z02 L x
    have hdecomp : x = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := z05 x
    have hpair : ∀ w : L, killingForm ℝ L w u = 0 ∧ killingForm ℝ L w v = 0 := by
      intro w
      have h0 : killingForm ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] w) x = 0 :=
        (LieIdeal.mem_killingCompl ℂ (ℂ ⊗[ℝ] L) ⊤).mp hx _ (LieSubmodule.mem_top _)
      rw [hdecomp, map_add] at h0
      simp only [killingForm, LieModule.traceForm_baseChange,
        LinearMap.BilinForm.baseChange_tmul, one_mul, Complex.real_smul] at h0
      have hre := congr_arg Complex.re h0
      have him := congr_arg Complex.im h0
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.zero_re, Complex.zero_im, mul_one, mul_zero, sub_zero, add_zero, zero_add] at hre him
      exact ⟨hre, him⟩
    have hu : u = 0 := by
      by_contra hu0
      linarith [hneg u hu0, (hpair u).1]
    have hv : v = 0 := by
      by_contra hv0
      linarith [hneg v hv0, (hpair v).2]
    rw [hdecomp, hu, hv]
    simp

lemma z84
    (g₀ : Type) [LieRing g₀] [LieAlgebra ℝ g₀] (s₀ : LieSubalgebra ℝ g₀)
    (e : (ℂ ⊗[ℝ] g₀) ≃ₗ⁅ℂ⁆ z22)
    (hlevi : IsLeviSubalgebra ℝ g₀ s₀)
    (hneg : ∀ x : s₀, x ≠ 0 → killingForm ℝ s₀ x x < 0) : False := by
  have : Module.Finite ℂ (ℂ ⊗[ℝ] g₀) := Module.Finite.equiv e.toLinearEquiv.symm
  have : Module.Finite ℝ g₀ := z10
  have hg₀_dim : Module.finrank ℝ g₀ = 5 := by
    rw [← z11, e.toLinearEquiv.finrank_eq, z26]
  set r₀ : LieIdeal ℝ g₀ := LieAlgebra.radical ℝ g₀
  have : Module.Finite ℝ r₀ := inferInstance
  have : Module.Finite ℝ s₀ := inferInstance
  have : LieAlgebra.IsKilling ℝ s₀ := z81 hneg
  have : LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] s₀) := z83 hneg
  have : LieAlgebra.HasTrivialRadical ℂ (ℂ ⊗[ℝ] s₀) := inferInstance
  -- Step 1: e(r₀.baseChange ℂ) ≤ z27, so finrank ℝ r₀ ≤ 2.
  have hr₀_bc_solv : LieAlgebra.IsSolvable (r₀.baseChange ℂ) := by
    obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable ℝ r₀
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
    refine LieAlgebra.IsSolvable.mk (R := ℂ) (k := k) ?_
    rw [LieIdeal.derivedSeries_eq_bot_iff, LieAlgebra.derivedSeriesOfIdeal_baseChange, hk,
      LieSubmodule.baseChange_bot]
  let I_map : LieIdeal ℂ z22 := LieIdeal.map e.toLieHom (r₀.baseChange ℂ)
  have hr₀_map_le : I_map ≤ z27 := by
    rw [← z54]
    have : LieAlgebra.IsSolvable (r₀.baseChange ℂ) := hr₀_bc_solv
    exact le_sSup (z20 e.surjective (r₀.baseChange ℂ))
  have hI_map_sub : I_map.toSubmodule =
      (r₀.baseChange ℂ).toSubmodule.map e.toLinearEquiv.toLinearMap :=
    LieIdeal.coe_map_of_surjective e.surjective
  have hr₀_map_finrank : Module.finrank ℂ I_map = Module.finrank ℝ r₀ := by
    change Module.finrank ℂ I_map.toSubmodule = Module.finrank ℝ r₀.toSubmodule
    rw [hI_map_sub, LinearEquiv.finrank_map_eq, ← z16 r₀.toSubmodule]
    rfl
  have hr₀_le : Module.finrank ℝ r₀ ≤ 2 := by
    rw [← hr₀_map_finrank, ← z30]
    exact Submodule.finrank_mono hr₀_map_le
  -- Step 2: q : ℂ ⊗[ℝ] s₀ →ₗ⁅ℂ⁆ z34 is injective, so finrank ℝ s₀ ≤ 3.
  let incl_s : (ℂ ⊗[ℝ] s₀) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀) := z17 s₀.incl
  have hincl_inj : Function.Injective incl_s :=
    z19 Subtype.val_injective
  let q : (ℂ ⊗[ℝ] s₀) →ₗ⁅ℂ⁆ z34 := z51.comp (e.toLieHom.comp incl_s)
  have hq_ker_bot : q.ker = ⊥ := by
    have : LieAlgebra.IsSolvable q.ker := by
      let intoRad : q.ker →ₗ⁅ℂ⁆ z27 :=
        { toFun := fun x =>
            ⟨e (incl_s x.1), by
              rw [← z53, LieHom.mem_ker]
              exact x.2⟩
          map_add' := fun _ _ => by ext : 1; simp
          map_smul' := fun _ _ => by ext : 1; simp
          map_lie' := fun {_ _} => by
            apply Subtype.ext
            change e (incl_s ⁅_, _⁆) = ⁅e (incl_s _), e (incl_s _)⁆
            rw [LieHom.map_lie, LieEquiv.map_lie] }
      have hintoRad_inj : Function.Injective intoRad := by
        intro x y hxy
        ext1
        exact hincl_inj (e.injective (congr_arg Subtype.val hxy))
      exact hintoRad_inj.lieAlgebra_isSolvable
    exact LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable q.ker
  have hq_inj : Function.Injective q := by
    rwa [← LieHom.ker_eq_bot]
  have hs₀_le : Module.finrank ℝ s₀ ≤ 3 := by
    rw [← z11, ← z36]
    exact LinearMap.finrank_le_finrank_of_injective (f := q.toLinearMap) hq_inj
  -- Step 3: Dimension count gives finrank ℝ r₀ = 2, finrank ℝ s₀ = 3, and I_map = z27.
  have hsum : Module.finrank ℝ r₀ + Module.finrank ℝ s₀ = 5 := by
    rw [← hg₀_dim]
    exact Submodule.finrank_add_eq_of_isCompl hlevi.2
  have hr₀_dim : Module.finrank ℝ r₀ = 2 := by omega
  have hs₀_dim : Module.finrank ℝ s₀ = 3 := by omega
  have hr₀_map_eq : I_map = z27 := by
    apply LieSubmodule.toSubmodule_injective
    apply Submodule.eq_of_le_of_finrank_eq hr₀_map_le
    change Module.finrank ℂ I_map = Module.finrank ℂ z27
    rw [hr₀_map_finrank, hr₀_dim, z30]
  -- Step 4: Adjoint representation φ : s₀ →ₗ⁅ℝ⁆ End ℝ r₀ is faithful and trace-free.
  let φ : s₀ →ₗ⁅ℝ⁆ Module.End ℝ r₀ := LieModule.toEnd ℝ s₀ r₀
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hcomm_r₀ : ∀ y : r₀, ⁅(x : g₀), (y : g₀)⁆ = 0 := by
      intro y
      have hxy := LinearMap.congr_fun hx y
      exact congr_arg Subtype.val hxy
    have hcomm_bc : ∀ w ∈ r₀.baseChange ℂ, ⁅(1 : ℂ) ⊗ₜ[ℝ] (x : g₀), w⁆ = 0 := by
      intro w hw
      rw [z05 w, LieRing.lie_add]
      have hre := (z08 hw).1
      have him := (z08 hw).2
      simp [hcomm_r₀ ⟨z01 g₀ w, hre⟩, hcomm_r₀ ⟨z02 g₀ w, him⟩]
    have hcomm_radG : ∀ z ∈ z27, ⁅e ((1 : ℂ) ⊗ₜ[ℝ] (x : g₀)), z⁆ = 0 := by
      intro z hz
      rw [← hr₀_map_eq] at hz
      obtain ⟨w, rfl⟩ := LieIdeal.mem_map_of_surjective e.surjective hz
      change ⁅e ((1 : ℂ) ⊗ₜ[ℝ] (x : g₀)), e w.1⁆ = 0
      rw [← e.map_lie, hcomm_bc w.1 w.2, map_zero]
    have hx_in_radG : e ((1 : ℂ) ⊗ₜ[ℝ] (x : g₀)) ∈ z27 :=
      z33 _ hcomm_radG
    rw [← hr₀_map_eq] at hx_in_radG
    obtain ⟨w, hwe⟩ := LieIdeal.mem_map_of_surjective e.surjective hx_in_radG
    have h1x : (1 : ℂ) ⊗ₜ[ℝ] (x : g₀) ∈ (r₀.toSubmodule).baseChange ℂ := by
      have : w.1 = (1 : ℂ) ⊗ₜ[ℝ] (x : g₀) := e.injective hwe
      rw [← this]
      exact w.2
    have hx_in_r₀ : (x : g₀) ∈ r₀.toSubmodule := z09 h1x
    have hx_zero : (x : g₀) = 0 := by
      have hmem : (x : g₀) ∈ r₀.toSubmodule ⊓ s₀.toSubmodule := ⟨hx_in_r₀, x.2⟩
      rwa [hlevi.2.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hx_zero
  have hφ_trace : ∀ x : s₀, LinearMap.trace ℝ r₀ (φ x) = 0 := by
    intro x
    have hx_lcs : x ∈ LieModule.lowerCentralSeries ℝ s₀ s₀ 1 := by
      have htop : LieAlgebra.derivedSeries ℝ s₀ 1 = ⊤ := z82
      have heq : LieModule.lowerCentralSeries ℝ s₀ s₀ 1 = LieAlgebra.derivedSeries ℝ s₀ 1 := by
        simp [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      rw [heq, htop]
      exact LieSubmodule.mem_top x
    exact LieModule.trace_toEnd_eq_zero_of_mem_lcs ℝ s₀ r₀ (le_refl 1) hx_lcs
  -- Step 5: Promote φ to a Lie isomorphism e_sl : s₀ ≃ₗ⁅ℝ⁆ z67.
  let br : Module.Basis (Fin 2) ℝ r₀ := Module.finBasisOfFinrankEq ℝ r₀ hr₀_dim
  let toMat : Module.End ℝ r₀ ≃ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℝ :=
    br.equivFun.lieConj.trans lieEquivMatrix'
  let ψ : s₀ →ₗ⁅ℝ⁆ z67 :=
    { toFun := fun x =>
        ⟨toMat (φ x), by
          change Matrix.trace (toMat (φ x)) = 0
          have htr : Matrix.trace (toMat (φ x)) = LinearMap.trace ℝ r₀ (φ x) := by
            change Matrix.trace (LinearMap.toMatrix' (br.equivFun.conj (φ x))) = _
            rw [← LinearMap.toMatrix_eq_toMatrix',
              ← LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2)),
              LinearMap.trace_conj']
          rw [htr, hφ_trace x]⟩
      map_add' := fun _ _ => by ext : 1; simp
      map_smul' := fun _ _ => by ext : 1; simp
      map_lie' := fun {x y} => by
        apply Subtype.ext
        change toMat (φ ⁅x, y⁆) = ⁅toMat (φ x), toMat (φ y)⁆
        rw [LieHom.map_lie, LieEquiv.map_lie] }
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    exact hφ_inj (toMat.injective (congr_arg Subtype.val hxy))
  have hψ_surj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hs₀_dim.trans z76.symm)).mp hψ_inj
  let e_sl : s₀ ≃ₗ⁅ℝ⁆ z67 := LieEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  -- Step 6: Contradict negative definiteness of the Killing form using z70.
  let x : s₀ := e_sl.symm z70
  have hx0 : x ≠ 0 := by
    intro hx
    apply z71
    have := congr_arg e_sl hx
    simpa [x] using this
  have hkf : killingForm ℝ s₀ x x = 8 := by
    rw [← LieAlgebra.killingForm_of_equiv_apply e_sl x x]
    simp [x, z80]
  linarith [hneg x hx0]

end MainDisproof

end

end OMA.P433132

open OMA.P433132 OMA.S_mo_433132 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433132.main) := by
  intro h
  obtain ⟨g₀, hring, halg, s₀, ⟨e⟩, hlevi, ⟨_, hneg⟩⟩ :=
    h z22 z34 z32 z56 z66
  let _ := hring
  let _ := halg
  exact z84 g₀ s₀ e hlevi hneg
