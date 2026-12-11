import OMAStatements.S_mo_136381

/-!
# Proof of mo-136381: Product of Fixed points and kernel of Frobenius morphism

Source: https://mathoverflow.net/questions/136381
-/

namespace MO136381Proof

open scoped TensorProduct
open OMA.S_mo_136381

universe u

section Part1

variable {k C Γ : Type u} [Field k] [CommRing C] [Bialgebra k C] [Group Γ]

lemma monoidHom_linearEquiv_mul_inv {V : Type u} [AddCommGroup V] [Module k V]
    (σ : Γ →* (V ≃ₗ[k] V)) (g : Γ) (v : V) : σ g (σ g⁻¹ v) = v := by
  have h : σ g * σ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact congrArg (fun e : V ≃ₗ[k] V => e v) h

lemma monoidHom_linearEquiv_inv_mul {V : Type u} [AddCommGroup V] [Module k V]
    (σ : Γ →* (V ≃ₗ[k] V)) (g : Γ) (v : V) : σ g⁻¹ (σ g v) = v := by
  have h : σ g⁻¹ * σ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  exact congrArg (fun e : V ≃ₗ[k] V => e v) h

/-- Coordinate extraction `V ⊗[k] C →ₗ[k] V` along a linear functional `φ : C →ₗ[k] k`. -/
def comodCoord {V A : Type u} [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
    (φ : A →ₗ[k] k) : V ⊗[k] A →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ φ.lTensor V

@[simp]
lemma comodCoord_tmul {V A : Type u} [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
    (φ : A →ₗ[k] k) (v : V) (a : A) :
    comodCoord φ (v ⊗ₜ[k] a) = φ a • v := by
  simp [comodCoord]

/-- Left-factor coordinate extraction `A ⊗[k] V →ₗ[k] V` along `φ : A →ₗ[k] k`. -/
def leftCoord {V A : Type u} [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
    (φ : A →ₗ[k] k) : A ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ φ.rTensor V

@[simp]
lemma leftCoord_tmul {V A : Type u} [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
    (φ : A →ₗ[k] k) (a : A) (v : V) :
    leftCoord φ (a ⊗ₜ[k] v) = φ a • v := by
  simp [leftCoord]

lemma comodCoord_rTensor {V₁ V₂ A : Type u} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup A] [Module k A]
    (f : V₁ →ₗ[k] V₂) (φ : A →ₗ[k] k) (x : V₁ ⊗[k] A) :
    comodCoord φ (f.rTensor A x) = f (comodCoord φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v a => simp [map_smul]
  | add x y hx hy => simp [hx, hy]

lemma comodCoord_map {V₁ V₂ A₁ A₂ : Type u}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [AddCommGroup A₁] [Module k A₁] [AddCommGroup A₂] [Module k A₂]
    (f : V₁ →ₗ[k] V₂) (g : A₁ →ₗ[k] A₂) (φ : A₂ →ₗ[k] k) (x : V₁ ⊗[k] A₁) :
    comodCoord φ (TensorProduct.map f g x) = f (comodCoord (φ ∘ₗ g) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v a => simp [map_smul]
  | add x y hx hy => simp [hx, hy]

lemma comodCoord_sum_basis_of_not_mem {ι : Type*} {V A : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
    (b : Module.Basis ι k A) (t : Finset ι) (f : ι → V) {j : ι} (hj : j ∉ t) :
    comodCoord (b.coord j) (∑ i ∈ t, f i ⊗ₜ[k] b i) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hji : j ≠ i := fun h => hj (h ▸ hi)
  rw [comodCoord_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne hji, zero_smul]

lemma exists_finset_eq_sum_comodCoord {ι : Type*} {V A : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
    [DecidableEq ι] (b : Module.Basis ι k A) (x : V ⊗[k] A) :
    ∃ s : Finset ι, x = ∑ i ∈ s, comodCoord (b.coord i) x ⊗ₜ[k] b i := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, by simp⟩
  | tmul v a =>
    refine ⟨(b.repr a).support, ?_⟩
    have ha : ∑ i ∈ (b.repr a).support, b.repr a i • b i = a := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr a
    calc
      v ⊗ₜ[k] a = v ⊗ₜ[k] (∑ i ∈ (b.repr a).support, b.repr a i • b i) := by rw [ha]
      _ = ∑ i ∈ (b.repr a).support, v ⊗ₜ[k] (b.repr a i • b i) := by
        rw [TensorProduct.tmul_sum]
      _ = ∑ i ∈ (b.repr a).support, comodCoord (b.coord i) (v ⊗ₜ[k] a) ⊗ₜ[k] b i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [comodCoord_tmul, Module.Basis.coord_apply, TensorProduct.smul_tmul]
  | add x y hx hy =>
    rcases hx with ⟨sx, hsx⟩
    rcases hy with ⟨sy, hsy⟩
    refine ⟨sx ∪ sy, ?_⟩
    have hx' : ∑ i ∈ sx ∪ sy, comodCoord (b.coord i) x ⊗ₜ[k] b i = x := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · exact hsx.symm
      · intro j _ hj
        have h0 : comodCoord (b.coord j) x = 0 := by
          rw [hsx]
          exact comodCoord_sum_basis_of_not_mem b sx _ hj
        rw [h0, TensorProduct.zero_tmul]
    have hy' : ∑ i ∈ sx ∪ sy, comodCoord (b.coord i) y ⊗ₜ[k] b i = y := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · exact hsy.symm
      · intro j _ hj
        have h0 : comodCoord (b.coord j) y = 0 := by
          rw [hsy]
          exact comodCoord_sum_basis_of_not_mem b sy _ hj
        rw [h0, TensorProduct.zero_tmul]
    calc
      x + y = (∑ i ∈ sx ∪ sy, comodCoord (b.coord i) x ⊗ₜ[k] b i) +
          (∑ i ∈ sx ∪ sy, comodCoord (b.coord i) y ⊗ₜ[k] b i) := by rw [hx', hy']
      _ = ∑ i ∈ sx ∪ sy, comodCoord (b.coord i) (x + y) ⊗ₜ[k] b i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, TensorProduct.add_tmul]

lemma sum_comodCoord_finBasis {n : ℕ} {V A : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
    (b : Module.Basis (Fin n) k A) (x : V ⊗[k] A) :
    ∑ i : Fin n, comodCoord (b.coord i) x ⊗ₜ[k] b i = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v a =>
    calc
      ∑ i : Fin n, comodCoord (b.coord i) (v ⊗ₜ[k] a) ⊗ₜ[k] b i
          = ∑ i : Fin n, v ⊗ₜ[k] (b.repr a i • b i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [comodCoord_tmul, Module.Basis.coord_apply, TensorProduct.smul_tmul]
      _ = v ⊗ₜ[k] (∑ i : Fin n, b.repr a i • b i) := by rw [← TensorProduct.tmul_sum]
      _ = v ⊗ₜ[k] a := by rw [b.sum_repr a]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

lemma mem_range_rTensor_subtype_iff {V A : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
    (W : Submodule k V) (x : V ⊗[k] A) :
    x ∈ LinearMap.range (W.subtype.rTensor A) ↔ ∀ φ : A →ₗ[k] k, comodCoord φ x ∈ W := by
  constructor
  · rintro ⟨y, rfl⟩ φ
    rw [comodCoord_rTensor]
    exact (comodCoord φ y).2
  · intro h
    classical
    let b := Module.Basis.ofVectorSpace k A
    obtain ⟨s, hs⟩ := exists_finset_eq_sum_comodCoord b x
    refine ⟨∑ i ∈ s, (⟨comodCoord (b.coord i) x, h (b.coord i)⟩ : W) ⊗ₜ[k] b i, ?_⟩
    rw [map_sum]
    calc
      ∑ i ∈ s, (W.subtype.rTensor A) ((⟨comodCoord (b.coord i) x, h (b.coord i)⟩ : W) ⊗ₜ[k] b i)
          = ∑ i ∈ s, comodCoord (b.coord i) x ⊗ₜ[k] b i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp
      _ = x := hs.symm

lemma mem_range_lTensor_subtype_imp_leftCoord {V A : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
    (W : Submodule k V) {x : A ⊗[k] V}
    (hx : x ∈ LinearMap.range (W.subtype.lTensor A)) (φ : A →ₗ[k] k) :
    leftCoord φ x ∈ W := by
  rcases hx with ⟨y, rfl⟩
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, leftCoord_tmul]
    exact W.smul_mem (φ a) w.2
  | add y₁ y₂ hy₁ hy₂ =>
    rw [map_add, map_add]
    exact W.add_mem hy₁ hy₂

lemma isSubcomod_iff_coord {V : Type u} [AddCommGroup V] [Module k V]
    (L : Comod k C V) (W : Submodule k V) :
    IsSubcomod L W ↔ ∀ v ∈ W, ∀ φ : C →ₗ[k] k, comodCoord φ (L.ρ v) ∈ W := by
  simp only [IsSubcomod, mem_range_rTensor_subtype_iff]

lemma isSubcomod_ker {V₁ V₂ : Type u} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] {L₁ : Comod k C V₁} {L₂ : Comod k C V₂}
    {f : V₁ →ₗ[k] V₂} (hf : f.rTensor C ∘ₗ L₁.ρ = L₂.ρ ∘ₗ f) :
    IsSubcomod L₁ (LinearMap.ker f) := by
  rw [isSubcomod_iff_coord]
  intro v hv φ
  rw [LinearMap.mem_ker] at hv ⊢
  have h1 : f (comodCoord φ (L₁.ρ v)) = comodCoord φ (L₂.ρ (f v)) := by
    rw [← comodCoord_rTensor]
    exact congrArg (comodCoord φ) (LinearMap.congr_fun hf v)
  rw [h1, hv, map_zero, map_zero]

lemma isSubcomod_range {V₁ V₂ : Type u} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] {L₁ : Comod k C V₁} {L₂ : Comod k C V₂}
    {f : V₁ →ₗ[k] V₂} (hf : f.rTensor C ∘ₗ L₁.ρ = L₂.ρ ∘ₗ f) :
    IsSubcomod L₂ (LinearMap.range f) := by
  rw [isSubcomod_iff_coord]
  rintro _ ⟨v, rfl⟩ φ
  refine ⟨comodCoord φ (L₁.ρ v), ?_⟩
  rw [← comodCoord_rTensor]
  exact congrArg (comodCoord φ) (LinearMap.congr_fun hf v)

lemma isSubcomod_map {V₁ V₂ : Type u} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] {L₁ : Comod k C V₁} {L₂ : Comod k C V₂}
    {f : V₁ →ₗ[k] V₂} (hf : f.rTensor C ∘ₗ L₁.ρ = L₂.ρ ∘ₗ f)
    {W : Submodule k V₁} (hW : IsSubcomod L₁ W) :
    IsSubcomod L₂ (W.map f) := by
  rw [isSubcomod_iff_coord] at hW ⊢
  rintro _ ⟨v, hv, rfl⟩ φ
  refine ⟨comodCoord φ (L₁.ρ v), hW v hv φ, ?_⟩
  rw [← comodCoord_rTensor]
  exact congrArg (comodCoord φ) (LinearMap.congr_fun hf v)

lemma isSubcomod_inf {V : Type u} [AddCommGroup V] [Module k V]
    {L : Comod k C V} {W₁ W₂ : Submodule k V}
    (h₁ : IsSubcomod L W₁) (h₂ : IsSubcomod L W₂) :
    IsSubcomod L (W₁ ⊓ W₂) := by
  rw [isSubcomod_iff_coord] at h₁ h₂ ⊢
  intro v hv φ
  exact ⟨h₁ v hv.1 φ, h₂ v hv.2 φ⟩

lemma isSubcomod_iInf {ι : Type*} {V : Type u} [AddCommGroup V] [Module k V]
    {L : Comod k C V} {W : ι → Submodule k V} (h : ∀ i, IsSubcomod L (W i)) :
    IsSubcomod L (⨅ i, W i) := by
  rw [isSubcomod_iff_coord]
  intro v hv φ
  rw [Submodule.mem_iInf] at hv ⊢
  intro i
  exact (isSubcomod_iff_coord L (W i)).mp (h i) v (hv i) φ

/-- Schur's lemma for finite-dimensional simple comodules over an algebraically closed field. -/
lemma schur_comod [IsAlgClosed k] {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {L : Comod k C V} (hL : IsSimpleComod L)
    {f : V →ₗ[k] V} (hf : f.rTensor C ∘ₗ L.ρ = L.ρ ∘ₗ f) :
    ∃ c : k, f = c • LinearMap.id := by
  have hnt : Nontrivial V := hL.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v₀, hv₀⟩ := hc.exists_hasUnifEigenvector
  refine ⟨c, ?_⟩
  have hsub : (f - c • LinearMap.id).rTensor C ∘ₗ L.ρ = L.ρ ∘ₗ (f - c • LinearMap.id) := by
    ext v
    have hfv := LinearMap.congr_fun hf v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul] at hfv ⊢
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.rTensor_id]
    simp [hfv]
  have hker : IsSubcomod L (LinearMap.ker (f - c • LinearMap.id)) := isSubcomod_ker hsub
  have hne : LinearMap.ker (f - c • LinearMap.id) ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨v₀, ?_, hv₀.2⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, hv₀.apply_eq_smul, LinearMap.smul_apply,
      LinearMap.id_apply, sub_self]
  have htop : LinearMap.ker (f - c • LinearMap.id) = ⊤ :=
    (hL.2 _ hker).resolve_left hne
  ext v
  have hv : v ∈ LinearMap.ker (f - c • LinearMap.id) := by rw [htop]; trivial
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv
  exact hv

/-- Construction of the tensor-product representation `L ⊗_k Inf(τ)` of `H = Γ ⋊ Spec C`. -/
def mkTensorInf {V M : Type u} [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    {α : Γ →* (C ≃ₐ[k] C)} (L : HRep k C Γ V α) (τ : Γ →* (M ≃ₗ[k] M)) :
    HRep k C Γ (V ⊗[k] M) α where
  ρ := tensorInfComodMap L.ρ
  coassoc := by
    apply TensorProduct.ext'
    intro v m
    have hco := LinearMap.congr_fun L.coassoc v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hco ⊢
    let Φ : (V ⊗[k] (C ⊗[k] C)) →ₗ[k] (V ⊗[k] M) ⊗[k] (C ⊗[k] C) :=
      (TensorProduct.assoc k V M (C ⊗[k] C)).symm.toLinearMap ∘ₗ
        (TensorProduct.comm k (C ⊗[k] C) M).toLinearMap.lTensor V ∘ₗ
        (TensorProduct.assoc k V (C ⊗[k] C) M).toLinearMap ∘ₗ
        (TensorProduct.mk k (V ⊗[k] (C ⊗[k] C)) M).flip m
    have hLHS : ∀ y : V ⊗[k] C,
        TensorProduct.assoc k (V ⊗[k] M) C C
          ((tensorInfComodMap L.ρ).rTensor C
            ((TensorProduct.assoc k V M C).symm
              ((TensorProduct.comm k C M).toLinearMap.lTensor V
                (TensorProduct.assoc k V C M (y ⊗ₜ[k] m))))) =
        Φ (TensorProduct.assoc k V C C (L.ρ.rTensor C y)) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp [Φ]
      | tmul v' c =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
          TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
          tensorInfComodMap, LinearMap.comp_apply]
        generalize L.ρ v' = z
        induction z using TensorProduct.induction_on with
        | zero => simp [Φ]
        | tmul v'' c' => simp [Φ]
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [TensorProduct.add_tmul, map_add, hz₁, hz₂]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [TensorProduct.add_tmul, map_add, hy₁, hy₂]
    have hRHS : ∀ y : V ⊗[k] C,
        ((Coalgebra.comul (R := k)).lTensor (V ⊗[k] M))
          ((TensorProduct.assoc k V M C).symm
            ((TensorProduct.comm k C M).toLinearMap.lTensor V
              (TensorProduct.assoc k V C M (y ⊗ₜ[k] m)))) =
        Φ ((Coalgebra.comul (R := k)).lTensor V y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp [Φ]
      | tmul v' c =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
          TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul]
        generalize Coalgebra.comul (R := k) c = z
        induction z using TensorProduct.induction_on with
        | zero => simp [Φ]
        | tmul c₁ c₂ => simp [Φ]
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [TensorProduct.tmul_add, map_add, hz₁, hz₂]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [TensorProduct.add_tmul, map_add, hy₁, hy₂]
    change TensorProduct.assoc k (V ⊗[k] M) C C
        ((tensorInfComodMap L.ρ).rTensor C
          ((TensorProduct.assoc k V M C).symm
            ((TensorProduct.comm k C M).toLinearMap.lTensor V
              (TensorProduct.assoc k V C M ((L.ρ v) ⊗ₜ[k] m))))) =
      ((Coalgebra.comul (R := k)).lTensor (V ⊗[k] M))
        ((TensorProduct.assoc k V M C).symm
          ((TensorProduct.comm k C M).toLinearMap.lTensor V
            (TensorProduct.assoc k V C M ((L.ρ v) ⊗ₜ[k] m))))
    rw [hLHS (L.ρ v), hRHS (L.ρ v), hco]
  counit := by
    apply TensorProduct.ext'
    intro v m
    have hcu := LinearMap.congr_fun L.counit v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap] at hcu ⊢
    change (TensorProduct.rid k (V ⊗[k] M))
        (((Coalgebra.counit (R := k)).lTensor (V ⊗[k] M))
          ((TensorProduct.assoc k V M C).symm
            ((TensorProduct.comm k C M).toLinearMap.lTensor V
              (TensorProduct.assoc k V C M ((L.ρ v) ⊗ₜ[k] m))))) = v ⊗ₜ[k] m
    have hstep : ∀ y : V ⊗[k] C,
        (TensorProduct.rid k (V ⊗[k] M))
          (((Coalgebra.counit (R := k)).lTensor (V ⊗[k] M))
            ((TensorProduct.assoc k V M C).symm
              ((TensorProduct.comm k C M).toLinearMap.lTensor V
                (TensorProduct.assoc k V C M (y ⊗ₜ[k] m))))) =
        ((TensorProduct.rid k V) ((Coalgebra.counit (R := k)).lTensor V y)) ⊗ₜ[k] m := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul v' c => simp [TensorProduct.smul_tmul']
      | add y₁ y₂ hy₁ hy₂ => simp [TensorProduct.add_tmul, hy₁, hy₂]
    rw [hstep (L.ρ v), hcu]
  σ :=
    { toFun := fun g => TensorProduct.congr (L.σ g) (τ g)
      map_one' := by
        apply LinearEquiv.toLinearMap_injective
        apply TensorProduct.ext'
        intro v m
        simp
      map_mul' := fun g₁ g₂ => by
        apply LinearEquiv.toLinearMap_injective
        apply TensorProduct.ext'
        intro v m
        simp }
  compat := fun g => by
    apply TensorProduct.ext'
    intro v m
    have hcg := LinearMap.congr_fun (L.compat g) v
    simp only [LinearMap.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul] at hcg ⊢
    change (TensorProduct.assoc k V M C).symm
        ((TensorProduct.comm k C M).toLinearMap.lTensor V
          (TensorProduct.assoc k V C M ((L.ρ (L.σ g v)) ⊗ₜ[k] τ g m))) =
      TensorProduct.map (TensorProduct.congr (L.σ g) (τ g)).toLinearMap (α g).toLinearMap
        ((TensorProduct.assoc k V M C).symm
          ((TensorProduct.comm k C M).toLinearMap.lTensor V
            (TensorProduct.assoc k V C M ((L.ρ v) ⊗ₜ[k] m))))
    rw [hcg]
    generalize L.ρ v = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v' c => simp
    | add y₁ y₂ hy₁ hy₂ => simp [TensorProduct.add_tmul, hy₁, hy₂]

lemma isTensorInf_mkTensorInf {V M : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] {α : Γ →* (C ≃ₐ[k] C)}
    (L : HRep k C Γ V α) (τ : Γ →* (M ≃ₗ[k] M)) :
    IsTensorInf L τ (mkTensorInf L τ) :=
  ⟨rfl, fun _ => rfl⟩

lemma comodCoord_tensorInf {V M : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] (ρ : V →ₗ[k] V ⊗[k] C)
    (φ : M →ₗ[k] k) (x : V ⊗[k] M) :
    ((comodCoord φ).rTensor C) (tensorInfComodMap ρ x) = ρ (comodCoord φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v m =>
    simp only [tensorInfComodMap, LinearMap.comp_apply, LinearMap.rTensor_tmul, comodCoord_tmul,
      map_smul]
    generalize ρ v = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v' c => simp [TensorProduct.smul_tmul']
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [LinearEquiv.coe_toLinearMap] at hy₁ hy₂ ⊢
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hy₁, hy₂, smul_add]
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]

lemma tensorInf_tmul_comodHom {V M : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] (ρ : V →ₗ[k] V ⊗[k] C) (m : M) :
    ((TensorProduct.mk k V M).flip m).rTensor C ∘ₗ ρ =
      tensorInfComodMap ρ ∘ₗ (TensorProduct.mk k V M).flip m := by
  ext v
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    tensorInfComodMap, LinearMap.rTensor_tmul]
  generalize ρ v = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul v' c => simp
  | add y₁ y₂ hy₁ hy₂ => simp [TensorProduct.add_tmul, hy₁, hy₂]

/-- Part (1a): If `L` is simple on `C` and `τ` is simple on `Γ`, then `L ⊗_k Inf(τ)` is a
simple `H`-representation. -/
lemma isSimpleHRep_of_isTensorInf [IsAlgClosed k] {V M : Type u}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup M] [Module k M] [Module.Finite k M]
    {α : Γ →* (C ≃ₐ[k] C)} {L : HRep k C Γ V α} {τ : Γ →* (M ≃ₗ[k] M)}
    {H : HRep k C Γ (V ⊗[k] M) α}
    (hL : IsSimpleComod L.toComod) (hτ : IsSimpleGrpRep τ) (hH : IsTensorInf L τ H) :
    IsSimpleHRep H := by
  let n := Module.finrank k M
  let b : Module.Basis (Fin n) k M := Module.finBasis k M
  have hntV : Nontrivial V := hL.1
  have hntM : Nontrivial M := hτ.1
  have hntTM : Nontrivial (V ⊗[k] M) := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
    have hrep : b.repr m₀ ≠ 0 := fun h => hm₀ (b.repr.injective (by simp [h]))
    obtain ⟨i, hi⟩ : ∃ i : Fin n, b.coord i m₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hrep
      ext i
      exact hall i
    refine ⟨⟨v₀ ⊗ₜ[k] m₀, 0, fun h => ?_⟩⟩
    have := congrArg (comodCoord (b.coord i)) h
    simp only [comodCoord_tmul, map_zero, smul_eq_zero] at this
    exact this.elim hi hv₀
  refine ⟨hntTM, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    classical
    let π : Fin n → (V ⊗[k] M →ₗ[k] V) := fun i => comodCoord (b.coord i)
    have hπ_hom : ∀ i : Fin n, (π i).rTensor C ∘ₗ H.ρ = L.ρ ∘ₗ π i := by
      intro i
      apply LinearMap.ext
      intro x
      change ((comodCoord (b.coord i)).rTensor C) (H.ρ x) = L.ρ (comodCoord (b.coord i) x)
      rw [hH.1]
      exact comodCoord_tensorInf L.ρ (b.coord i) x
    let supp : V ⊗[k] M → Finset (Fin n) := fun x =>
      Finset.univ.filter fun i => π i x ≠ 0
    have hsupp_zero : ∀ x : V ⊗[k] M, supp x = ∅ → x = 0 := by
      intro x hx
      rw [← sum_comodCoord_finBasis b x]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : π i x = 0 := by
        by_contra hne
        have : i ∈ supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hx] at this
        exact Finset.notMem_empty i this
      change π i x ⊗ₜ[k] b i = 0
      rw [hi, TensorProduct.zero_tmul]
    have hex : ∃ m : ℕ, ∃ w ∈ W, w ≠ 0 ∧ (supp w).card = m := by
      obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hbot
      exact ⟨(supp w).card, w, hwW, hw0, rfl⟩
    let m_min := Nat.find hex
    obtain ⟨w, hwW, hw0, hwcard⟩ := Nat.find_spec hex
    have hmin : ∀ u ∈ W, u ≠ 0 → m_min ≤ (supp u).card := fun u huW hu0 =>
      Nat.find_min' hex ⟨u, huW, hu0, rfl⟩
    let S := supp w
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hw0 (hsupp_zero w hempty)
    obtain ⟨i₀, hi₀S⟩ := hSne
    let W₀ : Submodule k (V ⊗[k] M) := W ⊓ ⨅ j : {j : Fin n // j ∉ S}, LinearMap.ker (π j.1)
    have hW₀_sub : IsSubcomod H.toComod W₀ :=
      isSubcomod_inf hW.1 (isSubcomod_iInf fun j => isSubcomod_ker (hπ_hom j.1))
    have hwW₀ : w ∈ W₀ := by
      refine ⟨hwW, ?_⟩
      rw [SetLike.mem_coe, Submodule.mem_iInf]
      rintro ⟨j, hj⟩
      rw [LinearMap.mem_ker]
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    have hp₀_inj : Function.Injective ((π i₀).domRestrict W₀) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨u, huW₀⟩ hu0
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hu0
      apply Subtype.ext
      by_contra hu_ne
      have hsubS : supp u ⊆ S.erase i₀ := by
        intro j hj
        have hjne : π j u ≠ 0 := (Finset.mem_filter.mp hj).2
        have hji₀ : j ≠ i₀ := fun h => hjne (h ▸ hu0)
        have hjS : j ∈ S := by
          by_contra hjnotS
          have hmem := huW₀.2
          rw [SetLike.mem_coe, Submodule.mem_iInf] at hmem
          exact hjne (LinearMap.mem_ker.mp (hmem ⟨j, hjnotS⟩))
        exact Finset.mem_erase.mpr ⟨hji₀, hjS⟩
      have hlt : (supp u).card < m_min := by
        calc
          (supp u).card ≤ (S.erase i₀).card := Finset.card_le_card hsubS
          _ < S.card := Finset.card_erase_lt_of_mem hi₀S
          _ = m_min := hwcard
      exact not_lt_of_ge (hmin u huW₀.1 hu_ne) hlt
    have hp₀_surj : Function.Surjective ((π i₀).domRestrict W₀) := by
      have hrange_eq : LinearMap.range ((π i₀).domRestrict W₀) = W₀.map (π i₀) := by
        ext v
        simp [Submodule.mem_map]
      have hsub : IsSubcomod L.toComod (W₀.map (π i₀)) :=
        isSubcomod_map (hπ_hom i₀) hW₀_sub
      have hne : W₀.map (π i₀) ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        exact ⟨π i₀ w, ⟨w, hwW₀, rfl⟩, (Finset.mem_filter.mp hi₀S).2⟩
      have htop : W₀.map (π i₀) = ⊤ := (hL.2 _ hsub).resolve_left hne
      rw [← LinearMap.range_eq_top, hrange_eq, htop]
    let p₀ : W₀ ≃ₗ[k] V := LinearEquiv.ofBijective ((π i₀).domRestrict W₀) ⟨hp₀_inj, hp₀_surj⟩
    have hc_exists : ∀ j : Fin n, ∃ c : k, ∀ u : W₀, π j u.1 = c • π i₀ u.1 := by
      intro j
      let fj : V →ₗ[k] V := (π j).domRestrict W₀ ∘ₗ p₀.symm.toLinearMap
      have hfj_hom : fj.rTensor C ∘ₗ L.ρ = L.ρ ∘ₗ fj := by
        ext v
        have h1 : ∀ u : W₀, (π j).rTensor C (H.ρ u.1) = L.ρ (π j u.1) := fun u =>
          LinearMap.congr_fun (hπ_hom j) u.1
        have h2 : ∀ u : W₀, (π i₀).rTensor C (H.ρ u.1) = L.ρ (π i₀ u.1) := fun u =>
          LinearMap.congr_fun (hπ_hom i₀) u.1
        have hW₀_mem : H.ρ (p₀.symm v).1 ∈ LinearMap.range (W₀.subtype.rTensor C) :=
          hW₀_sub (p₀.symm v).1 (p₀.symm v).2
        rcases hW₀_mem with ⟨z, hz⟩
        have hz_p0 : p₀.toLinearMap.rTensor C z = L.ρ v := by
          have := h2 (p₀.symm v)
          rw [← hz] at this
          have hpi : π i₀ (p₀.symm v).1 = v := p₀.apply_symm_apply v
          rw [hpi] at this
          have hcomp : (π i₀).rTensor C (W₀.subtype.rTensor C z) = p₀.toLinearMap.rTensor C z := by
            rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
            rfl
          rw [← hcomp, this]
        have hz_pj : ((π j).domRestrict W₀).rTensor C z = L.ρ (fj v) := by
          have := h1 (p₀.symm v)
          rw [← hz] at this
          have hcomp : (π j).rTensor C (W₀.subtype.rTensor C z) =
              ((π j).domRestrict W₀).rTensor C z := by
            rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
            rfl
          rw [← hcomp, this]
          rfl
        simp only [LinearMap.comp_apply, ← hz_p0, fj]
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        have hcancel : (p₀.symm.toLinearMap ∘ₗ p₀.toLinearMap) = LinearMap.id := by
          apply LinearMap.ext; intro u; exact p₀.symm_apply_apply u
        rw [LinearMap.comp_assoc, hcancel, LinearMap.comp_id]
        exact hz_pj
      obtain ⟨c, hc⟩ := schur_comod hL hfj_hom
      refine ⟨c, fun u => ?_⟩
      have hcu := LinearMap.congr_fun hc (p₀ u)
      have hp₀u : p₀ u = π i₀ u.1 := rfl
      simp only [LinearMap.smul_apply, LinearMap.id_apply, fj, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        LinearMap.domRestrict_apply] at hcu
      rwa [hp₀u] at hcu
    choose c hc using hc_exists
    let m₀ : M := ∑ j : Fin n, c j • b j
    have hci₀ : c i₀ = 1 := by
      have h1 := hc i₀ ⟨w, hwW₀⟩
      have hwne : π i₀ w ≠ 0 := (Finset.mem_filter.mp hi₀S).2
      have : (c i₀ - 1) • π i₀ w = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      rcases smul_eq_zero.mp this with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hwne
    have hm₀_ne : m₀ ≠ 0 := by
      intro h0
      have := congrArg (b.coord i₀) h0
      simp only [m₀, map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        smul_eq_mul, map_zero] at this
      rw [Finset.sum_eq_single i₀] at this
      · simp [hci₀] at this
      · intro j _ hji
        rw [Finsupp.single_eq_of_ne (Ne.symm hji), mul_zero]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    let M' : Submodule k M :=
      { carrier := { m : M | ∀ v : V, v ⊗ₜ[k] m ∈ W }
        add_mem' := fun {m₁ m₂} h₁ h₂ v => by
          rw [TensorProduct.tmul_add]; exact W.add_mem (h₁ v) (h₂ v)
        zero_mem' := fun v => by simp
        smul_mem' := fun a m hm v => by
          rw [TensorProduct.tmul_smul]; exact W.smul_mem a (hm v) }
    have hm₀_mem : m₀ ∈ M' := by
      intro v
      let u := p₀.symm v
      have hu : u.1 = v ⊗ₜ[k] m₀ := by
        rw [← sum_comodCoord_finBasis b u.1]
        have hv : π i₀ u.1 = v := p₀.apply_symm_apply v
        calc
          ∑ j : Fin n, π j u.1 ⊗ₜ[k] b j
              = ∑ j : Fin n, (c j • v) ⊗ₜ[k] b j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hc j u, hv]
          _ = ∑ j : Fin n, v ⊗ₜ[k] (c j • b j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [TensorProduct.smul_tmul]
          _ = v ⊗ₜ[k] m₀ := by rw [← TensorProduct.tmul_sum]
      rw [← hu]
      exact u.2.1
    have hM'_inv : ∀ (g : Γ), ∀ m ∈ M', τ g m ∈ M' := by
      intro g m hm v
      have h1 : L.σ g⁻¹ v ⊗ₜ[k] m ∈ W := hm (L.σ g⁻¹ v)
      have h2 := hW.2 g _ h1
      rw [hH.2 g, TensorProduct.congr_tmul] at h2
      have hcancel : L.σ g (L.σ g⁻¹ v) = v := monoidHom_linearEquiv_mul_inv L.σ g v
      rwa [hcancel] at h2
    have hM'_ne : M' ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨m₀, hm₀_mem, hm₀_ne⟩
    have hM'_top : M' = ⊤ := (hτ.2 M' hM'_inv).resolve_left hM'_ne
    rw [eq_top_iff]
    intro x hxtop
    clear hxtop
    induction x using TensorProduct.induction_on with
    | zero => exact W.zero_mem
    | tmul v m =>
      have hm : m ∈ M' := by rw [hM'_top]; trivial
      exact hm v
    | add x₁ x₂ hx₁ hx₂ => exact W.add_mem hx₁ hx₂

/-- The `k`-subspace `Hom_C(L, U)` of `C`-comodule homomorphisms from `L` to `U`. -/
def homComod {V V' : Type u} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    (L : Comod k C V) (U : Comod k C V') : Submodule k (V →ₗ[k] V') where
  carrier := { f : V →ₗ[k] V' | f.rTensor C ∘ₗ L.ρ = U.ρ ∘ₗ f }
  add_mem' := fun {f₁ f₂} h₁ h₂ => by
    ext v
    have e₁ := LinearMap.congr_fun h₁ v
    have e₂ := LinearMap.congr_fun h₂ v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.rTensor_add] at e₁ e₂ ⊢
    rw [e₁, e₂]
  zero_mem' := by
    ext v
    simp
  smul_mem' := fun a f hf => by
    ext v
    have ef := LinearMap.congr_fun hf v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearMap.rTensor_smul] at ef ⊢
    rw [ef]

/-- The conjugation action of `Γ` on `Hom_C(L, U)`: `(g · f)(v) = U.σ g (f (L.σ g⁻¹ v))`. -/
def homComodAct {V V' : Type u} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {α : Γ →* (C ≃ₐ[k] C)} (L : HRep k C Γ V α) (U : HRep k C Γ V' α) :
    Γ →* (homComod L.toComod U.toComod ≃ₗ[k] homComod L.toComod U.toComod) :=
  { toFun := fun g =>
      LinearEquiv.ofLinearMap
        { toFun := fun f =>
            ⟨(U.σ g).toLinearMap ∘ₗ f.1 ∘ₗ (L.σ g⁻¹).toLinearMap, by
              ext v
              have hU := LinearMap.congr_fun (U.compat g) (f.1 (L.σ g⁻¹ v))
              have hf := LinearMap.congr_fun f.2 (L.σ g⁻¹ v)
              have hL := LinearMap.congr_fun (L.compat g⁻¹) v
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hU hf hL ⊢
              rw [hU, ← hf, hL]
              generalize L.ρ v = y
              induction y using TensorProduct.induction_on with
              | zero => simp
              | tmul v' c => simp
              | add y₁ y₂ hy₁ hy₂ =>
                rw [map_add, map_add, map_add, map_add, hy₁, hy₂]⟩
          map_add' := fun f₁ f₂ => by ext v; simp
          map_smul' := fun a f => by ext v; simp }
        { toFun := fun f =>
            ⟨(U.σ g⁻¹).toLinearMap ∘ₗ f.1 ∘ₗ (L.σ g).toLinearMap, by
              ext v
              have hU := LinearMap.congr_fun (U.compat g⁻¹) (f.1 (L.σ g v))
              have hf := LinearMap.congr_fun f.2 (L.σ g v)
              have hL := LinearMap.congr_fun (L.compat g) v
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hU hf hL ⊢
              rw [hU, ← hf, hL]
              generalize L.ρ v = y
              induction y using TensorProduct.induction_on with
              | zero => simp
              | tmul v' c => simp
              | add y₁ y₂ hy₁ hy₂ =>
                rw [map_add, map_add, map_add, map_add, hy₁, hy₂]⟩
          map_add' := fun f₁ f₂ => by ext v; simp
          map_smul' := fun a f => by ext v; simp }
        (by
          ext f v
          simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
            LinearEquiv.coe_toLinearMap]
          rw [monoidHom_linearEquiv_mul_inv U.σ, monoidHom_linearEquiv_mul_inv L.σ])
        (by
          ext f v
          simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
            LinearEquiv.coe_toLinearMap]
          rw [monoidHom_linearEquiv_inv_mul U.σ, monoidHom_linearEquiv_inv_mul L.σ])
    map_one' := by
      ext f v
      simp
    map_mul' := fun g₁ g₂ => by
      ext f v
      simp [mul_inv_rev] }

/-- Thin wrapper around a `Submodule` so its `AddCommMonoid` instance is canonically
`AddCommGroup.toAddCommMonoid`. -/
structure SubWrap {E : Type u} [AddCommGroup E] [Module k E] (W : Submodule k E) where
  val : W

namespace SubWrap

variable {E : Type u} [AddCommGroup E] [Module k E] {W : Submodule k E}

instance : Zero (SubWrap (k := k) W) := ⟨⟨0⟩⟩
instance : Add (SubWrap (k := k) W) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (SubWrap (k := k) W) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (SubWrap (k := k) W) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul k (SubWrap (k := k) W) := ⟨fun a x => ⟨a • x.val⟩⟩

@[simp] lemma val_zero : (0 : SubWrap (k := k) W).val = 0 := rfl
@[simp] lemma val_add (x y : SubWrap (k := k) W) : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_neg (x : SubWrap (k := k) W) : (-x).val = -x.val := rfl
@[simp] lemma val_sub (x y : SubWrap (k := k) W) : (x - y).val = x.val - y.val := rfl
@[simp] lemma val_smul (a : k) (x : SubWrap (k := k) W) : (a • x).val = a • x.val := rfl

instance : AddCommGroup (SubWrap (k := k) W) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := congrArg SubWrap.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg SubWrap.mk (zero_add a.val)
  add_zero a := congrArg SubWrap.mk (add_zero a.val)
  add_comm a b := congrArg SubWrap.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg SubWrap.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg SubWrap.mk (sub_eq_add_neg a.val b.val)

instance : Module k (SubWrap (k := k) W) where
  one_smul x := congrArg SubWrap.mk (one_smul k x.val)
  mul_smul a b x := congrArg SubWrap.mk (mul_smul a b x.val)
  smul_zero a := congrArg SubWrap.mk (smul_zero a)
  smul_add a x y := congrArg SubWrap.mk (smul_add a x.val y.val)
  add_smul a b x := congrArg SubWrap.mk (add_smul a b x.val)
  zero_smul x := congrArg SubWrap.mk (zero_smul k x.val)

def equiv (W : Submodule k E) : SubWrap (k := k) W ≃ₗ[k] W where
  toFun := SubWrap.val
  invFun := SubWrap.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Finite k W] : Module.Finite k (SubWrap (k := k) W) :=
  Module.Finite.equiv (equiv W).symm

end SubWrap

/-- Every nonzero finite-dimensional `Γ`-representation contains a simple `Γ`-subrepresentation. -/
lemma exists_simple_sub_grpRep {M : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M]
    (τ : Γ →* (M ≃ₗ[k] M)) (hnt : Nontrivial M) :
    ∃ (W : Submodule k M), W ≠ ⊥ ∧ (∀ (g : Γ), ∀ m ∈ W, τ g m ∈ W) ∧
      ∀ W' : Submodule k M, W' ≤ W → (∀ (g : Γ), ∀ m ∈ W', τ g m ∈ W') → W' = ⊥ ∨ W' = W := by
  classical
  have hex : ∃ d : ℕ, ∃ W : Submodule k M,
      W ≠ ⊥ ∧ (∀ (g : Γ), ∀ m ∈ W, τ g m ∈ W) ∧ Module.finrank k W = d := by
    refine ⟨Module.finrank k (⊤ : Submodule k M), ⊤, ?_, fun _ _ _ => trivial, rfl⟩
    intro h
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hmem : m ∈ (⊥ : Submodule k M) := h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact hm hmem
  let d := Nat.find hex
  obtain ⟨W, hWne, hWinv, hWdim⟩ := Nat.find_spec hex
  refine ⟨W, hWne, hWinv, fun W' hle hW'inv => ?_⟩
  by_cases hbot : W' = ⊥
  · exact Or.inl hbot
  · right
    by_contra hne
    have hlt : W' < W := lt_of_le_of_ne hle hne
    have hdim_lt : Module.finrank k W' < d := by
      change Module.finrank k W' < Nat.find hex
      rw [← hWdim]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    exact Nat.find_min hex hdim_lt ⟨W', hbot, hW'inv, rfl⟩

/-- Part (1b): Completeness of the `L ⊗_k Inf(M)` classification. -/
lemma completeness_tensorInf [IsAlgClosed k] {V V' : Type u}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup V'] [Module k V'] [Module.Finite k V']
    {α : Γ →* (C ≃ₐ[k] C)} (L : HRep k C Γ V α) (U : HRep k C Γ V' α)
    (hL : IsSimpleComod L.toComod) (hU : IsSimpleHRep U)
    (hf₀ : ∃ f : V →ₗ[k] V', f ≠ 0 ∧ f.rTensor C ∘ₗ L.ρ = U.ρ ∘ₗ f) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Module.Finite k M)
      (τ : Γ →* (M ≃ₗ[k] M)) (H : HRep k C Γ (V ⊗[k] M) α),
      IsSimpleGrpRep τ ∧ IsTensorInf L τ H ∧ Nonempty (HRepEquiv H U) := by
  let E := homComod L.toComod U.toComod
  let τE := homComodAct L U
  have hntE : Nontrivial E := by
    rcases hf₀ with ⟨f₀, hf₀ne, hf₀hom⟩
    exact ⟨⟨⟨f₀, hf₀hom⟩, 0, fun h => hf₀ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨M₀, hM₀ne, hM₀inv, hM₀min⟩ := exists_simple_sub_grpRep τE hntE
  let M := SubWrap (k := k) M₀
  let τ : Γ →* (M ≃ₗ[k] M) :=
    { toFun := fun g =>
        LinearEquiv.ofLinearMap
          { toFun := fun m => ⟨⟨τE g m.val.1, hM₀inv g m.val.1 m.val.2⟩⟩
            map_add' := fun m₁ m₂ => by
              apply congrArg SubWrap.mk; ext v; simp [M, SubWrap.val_add]
            map_smul' := fun a m => by
              apply congrArg SubWrap.mk; ext v; simp [M, SubWrap.val_smul] }
          { toFun := fun m => ⟨⟨τE g⁻¹ m.val.1, hM₀inv g⁻¹ m.val.1 m.val.2⟩⟩
            map_add' := fun m₁ m₂ => by
              apply congrArg SubWrap.mk; ext v; simp [M, SubWrap.val_add]
            map_smul' := fun a m => by
              apply congrArg SubWrap.mk; ext v; simp [M, SubWrap.val_smul] }
          (by
            ext m
            apply congrArg SubWrap.mk
            ext v
            exact congrArg (fun x : E => x.1 v) (monoidHom_linearEquiv_mul_inv τE g m.val.1))
          (by
            ext m
            apply congrArg SubWrap.mk
            ext v
            exact congrArg (fun x : E => x.1 v) (monoidHom_linearEquiv_inv_mul τE g m.val.1))
      map_one' := by
        apply LinearEquiv.ext; intro m; apply congrArg SubWrap.mk; ext v; simp
      map_mul' := fun g₁ g₂ => by
        apply LinearEquiv.ext; intro m; apply congrArg SubWrap.mk; ext v; simp }
  have hτ_simple : IsSimpleGrpRep τ := by
    refine ⟨?_, fun W hW => ?_⟩
    · obtain ⟨m, hmM₀, hm0⟩ := (Submodule.ne_bot_iff M₀).mp hM₀ne
      exact ⟨⟨⟨⟨m, hmM₀⟩⟩, 0, fun h => hm0 (congrArg (fun x : M => x.val.1) h)⟩⟩
    · let W' : Submodule k E := (W.map (SubWrap.equiv M₀).toLinearMap).map M₀.subtype
      have hW'le : W' ≤ M₀ := by
        rintro _ ⟨m, _, rfl⟩; exact m.2
      have hW'inv : ∀ (g : Γ), ∀ m ∈ W', τE g m ∈ W' := by
        rintro g _ ⟨_, ⟨m, hmW, rfl⟩, rfl⟩
        exact ⟨(τ g m).val, ⟨τ g m, hW g m hmW, rfl⟩, rfl⟩
      rcases hM₀min W' hW'le hW'inv with hbot | htop
      · left
        rw [Submodule.eq_bot_iff]
        intro m hmW
        have : m.val.1 ∈ W' := ⟨m.val, ⟨m, hmW, rfl⟩, rfl⟩
        rw [hbot, Submodule.mem_bot] at this
        exact congrArg SubWrap.mk (Subtype.ext this)
      · right
        rw [eq_top_iff]
        intro m _
        have hmW' : m.val.1 ∈ W' := by rw [htop]; exact m.val.2
        rcases hmW' with ⟨_, ⟨m', hm'W, rfl⟩, hm'eq⟩
        have hmeq : m' = m := congrArg SubWrap.mk (Subtype.ext hm'eq)
        exact hmeq ▸ hm'W
  let H := mkTensorInf L τ
  have hH_inf : IsTensorInf L τ H := isTensorInf_mkTensorInf L τ
  have hH_simple : IsSimpleHRep H := isSimpleHRep_of_isTensorInf hL hτ_simple hH_inf
  -- Evaluation map `ev : V ⊗[k] M →ₗ[k] V'` sending `v ⊗ₜ m ↦ m.val.1.1 v`
  let ev : V ⊗[k] M →ₗ[k] V' :=
    TensorProduct.lift
      { toFun := fun v =>
          { toFun := fun m => m.val.1.1 v
            map_add' := fun m₁ m₂ => rfl
            map_smul' := fun a m => rfl }
        map_add' := fun v₁ v₂ => by ext m; simp
        map_smul' := fun a v => by ext m; simp }
  have hev_comod : ev.rTensor C ∘ₗ H.ρ = U.ρ ∘ₗ ev := by
    apply TensorProduct.ext'
    intro v m
    simp only [LinearMap.comp_apply, H, mkTensorInf, tensorInfComodMap, LinearMap.rTensor_tmul]
    change (ev.rTensor C) ((TensorProduct.assoc k V M C).symm
        ((TensorProduct.comm k C M).toLinearMap.lTensor V
          (TensorProduct.assoc k V C M ((L.ρ v) ⊗ₜ[k] m)))) = U.ρ (m.val.1.1 v)
    have hm_hom := LinearMap.congr_fun m.val.1.2 v
    simp only [LinearMap.comp_apply] at hm_hom
    rw [← hm_hom]
    generalize L.ρ v = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v' c => simp [ev]
    | add y₁ y₂ hy₁ hy₂ => simp [TensorProduct.add_tmul, hy₁, hy₂]
  have hev_grp : ∀ (g : Γ) (x : V ⊗[k] M), ev (H.σ g x) = U.σ g (ev x) := by
    intro g x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v m =>
      change (U.σ g (m.val.1.1 (L.σ g⁻¹ (L.σ g v)))) = U.σ g (m.val.1.1 v)
      rw [monoidHom_linearEquiv_inv_mul L.σ]
    | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  have hev_ne : ev ≠ 0 := by
    obtain ⟨m, hmM₀, hm0⟩ := (Submodule.ne_bot_iff M₀).mp hM₀ne
    have hfne : m.1 ≠ 0 := fun h => hm0 (Subtype.ext h)
    obtain ⟨v, hv⟩ : ∃ v : V, m.1 v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hfne
      ext v
      exact hall v
    intro h0
    have := LinearMap.congr_fun h0 (v ⊗ₜ[k] ⟨⟨m, hmM₀⟩⟩)
    exact hv this
  have hker_sub : IsSubHRep H (LinearMap.ker ev) := by
    refine ⟨isSubcomod_ker hev_comod, fun g x hx => ?_⟩
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hev_grp, hx, map_zero]
  have hrange_sub : IsSubHRep U (LinearMap.range ev) := by
    refine ⟨isSubcomod_range hev_comod, ?_⟩
    rintro g _ ⟨x, rfl⟩
    exact ⟨H.σ g x, hev_grp g x⟩
  have hker_bot : LinearMap.ker ev = ⊥ :=
    (hH_simple.2 _ hker_sub).resolve_right (fun htop => hev_ne (LinearMap.ker_eq_top.mp htop))
  have hrange_top : LinearMap.range ev = ⊤ :=
    (hU.2 _ hrange_sub).resolve_left (fun hbot => hev_ne (LinearMap.range_eq_bot.mp hbot))
  let e : (V ⊗[k] M) ≃ₗ[k] V' :=
    LinearEquiv.ofBijective ev
      ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrange_top⟩
  refine ⟨M, inferInstance, inferInstance, inferInstance, τ, H, hτ_simple, hH_inf,
    ⟨⟨e, hev_comod, hev_grp⟩⟩⟩

/-- Part (1c-i): Uniqueness of the `C`-comodule factor `L` up to `C`-comodule isomorphism. -/
lemma uniqueness_comod_factor {V₁ V₂ M₁ M₂ : Type u}
    [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁]
    [AddCommGroup V₂] [Module k V₂] [Module.Finite k V₂]
    [AddCommGroup M₁] [Module k M₁] [Module.Finite k M₁]
    [AddCommGroup M₂] [Module k M₂] [Module.Finite k M₂]
    {α : Γ →* (C ≃ₐ[k] C)}
    (L₁ : HRep k C Γ V₁ α) (L₂ : HRep k C Γ V₂ α)
    (τ₁ : Γ →* (M₁ ≃ₗ[k] M₁)) (τ₂ : Γ →* (M₂ ≃ₗ[k] M₂))
    (H₁ : HRep k C Γ (V₁ ⊗[k] M₁) α) (H₂ : HRep k C Γ (V₂ ⊗[k] M₂) α)
    (hL₁ : IsSimpleComod L₁.toComod) (hL₂ : IsSimpleComod L₂.toComod)
    (hτ₁ : IsSimpleGrpRep τ₁) (_hτ₂ : IsSimpleGrpRep τ₂)
    (hH₁ : IsTensorInf L₁ τ₁ H₁) (hH₂ : IsTensorInf L₂ τ₂ H₂)
    (e : HRepEquiv H₁ H₂) :
    Nonempty (ComodEquiv L₁.toComod L₂.toComod) := by
  have hntV₁ : Nontrivial V₁ := hL₁.1
  have hntM₁ : Nontrivial M₁ := hτ₁.1
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V₁)
  obtain ⟨m₁, hm₁⟩ := exists_ne (0 : M₁)
  let b₁ : Module.Basis (Fin (Module.finrank k M₁)) k M₁ := Module.finBasis k M₁
  let b₂ : Module.Basis (Fin (Module.finrank k M₂)) k M₂ := Module.finBasis k M₂
  have htmul_ne : v₁ ⊗ₜ[k] m₁ ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, b₁.coord i m₁ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hm₁ (b₁.repr.injective (by ext i; simpa [Module.Basis.coord_apply] using hall i))
    intro h0
    have := congrArg (comodCoord (b₁.coord i)) h0
    simp only [comodCoord_tmul, map_zero, smul_eq_zero] at this
    exact this.elim hi hv₁
  have he_ne : e.toLinearEquiv (v₁ ⊗ₜ[k] m₁) ≠ 0 :=
    fun h => htmul_ne (e.toLinearEquiv.injective (by simp [h]))
  obtain ⟨j, hj⟩ : ∃ j, comodCoord (b₂.coord j) (e.toLinearEquiv (v₁ ⊗ₜ[k] m₁)) ≠ 0 := by
    by_contra hall; push Not at hall
    apply he_ne
    rw [← sum_comodCoord_finBasis b₂ (e.toLinearEquiv (v₁ ⊗ₜ[k] m₁))]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hall j, TensorProduct.zero_tmul]
  let f : V₁ →ₗ[k] V₂ :=
    comodCoord (b₂.coord j) ∘ₗ e.toLinearEquiv.toLinearMap ∘ₗ (TensorProduct.mk k V₁ M₁).flip m₁
  have hf_hom : f.rTensor C ∘ₗ L₁.ρ = L₂.ρ ∘ₗ f := by
    have hι : ((TensorProduct.mk k V₁ M₁).flip m₁).rTensor C ∘ₗ L₁.ρ =
        H₁.ρ ∘ₗ (TensorProduct.mk k V₁ M₁).flip m₁ := by
      rw [hH₁.1]; exact tensorInf_tmul_comodHom L₁.ρ m₁
    have hπ : (comodCoord (b₂.coord j)).rTensor C ∘ₗ H₂.ρ = L₂.ρ ∘ₗ comodCoord (b₂.coord j) := by
      apply LinearMap.ext
      intro x
      change ((comodCoord (b₂.coord j)).rTensor C) (H₂.ρ x) = L₂.ρ (comodCoord (b₂.coord j) x)
      rw [hH₂.1]
      exact comodCoord_tensorInf L₂.ρ (b₂.coord j) x
    calc
      f.rTensor C ∘ₗ L₁.ρ
          = (comodCoord (b₂.coord j)).rTensor C ∘ₗ
              (e.toLinearEquiv.toLinearMap.rTensor C ∘ₗ
                (((TensorProduct.mk k V₁ M₁).flip m₁).rTensor C ∘ₗ L₁.ρ)) := by
            simp only [f, LinearMap.rTensor_comp, LinearMap.comp_assoc]
      _ = (comodCoord (b₂.coord j)).rTensor C ∘ₗ
            (e.toLinearEquiv.toLinearMap.rTensor C ∘ₗ
              (H₁.ρ ∘ₗ (TensorProduct.mk k V₁ M₁).flip m₁)) := by rw [hι]
      _ = (comodCoord (b₂.coord j)).rTensor C ∘ₗ
            ((e.toLinearEquiv.toLinearMap.rTensor C ∘ₗ H₁.ρ) ∘ₗ
              (TensorProduct.mk k V₁ M₁).flip m₁) := by
            simp only [LinearMap.comp_assoc]
      _ = (comodCoord (b₂.coord j)).rTensor C ∘ₗ
            ((H₂.ρ ∘ₗ e.toLinearEquiv.toLinearMap) ∘ₗ
              (TensorProduct.mk k V₁ M₁).flip m₁) := by rw [e.map_ρ]
      _ = ((comodCoord (b₂.coord j)).rTensor C ∘ₗ H₂.ρ) ∘ₗ
            (e.toLinearEquiv.toLinearMap ∘ₗ (TensorProduct.mk k V₁ M₁).flip m₁) := by
            simp only [LinearMap.comp_assoc]
      _ = L₂.ρ ∘ₗ f := by
            rw [hπ]; simp only [f, LinearMap.comp_assoc]
  have hf_ne : f ≠ 0 := fun h0 => hj (LinearMap.congr_fun h0 v₁)
  have hker : LinearMap.ker f = ⊥ :=
    (hL₁.2 _ (isSubcomod_ker hf_hom)).resolve_right (fun h => hf_ne (LinearMap.ker_eq_top.mp h))
  have hrange : LinearMap.range f = ⊤ :=
    (hL₂.2 _ (isSubcomod_range hf_hom)).resolve_left (fun h => hf_ne (LinearMap.range_eq_bot.mp h))
  exact ⟨⟨LinearEquiv.ofBijective f
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩,
    hf_hom⟩⟩

/-- Canonical `Γ`-equivariant linear equivalence `M ≃ₗ[k] Hom_C(L, L ⊗_k Inf(M))`. -/
lemma linearEquiv_homComod_tensorInf [IsAlgClosed k] {V M : Type u}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup M] [Module k M] [Module.Finite k M]
    {α : Γ →* (C ≃ₐ[k] C)} (L : HRep k C Γ V α) (τ : Γ →* (M ≃ₗ[k] M))
    (H : HRep k C Γ (V ⊗[k] M) α)
    (hL : IsSimpleComod L.toComod) (hH : IsTensorInf L τ H) :
    ∃ e : M ≃ₗ[k] homComod L.toComod H.toComod,
      ∀ (g : Γ) (m : M), e (τ g m) = homComodAct L H g (e m) := by
  let Φ : M →ₗ[k] homComod L.toComod H.toComod :=
    { toFun := fun m =>
        ⟨(TensorProduct.mk k V M).flip m, by
          show ((TensorProduct.mk k V M).flip m).rTensor C ∘ₗ L.ρ =
            H.ρ ∘ₗ (TensorProduct.mk k V M).flip m
          rw [hH.1]; exact tensorInf_tmul_comodHom L.ρ m⟩
      map_add' := fun m₁ m₂ => by ext v; simp
      map_smul' := fun a m => by ext v; simp }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hntV : Nontrivial V := hL.1
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let bV : Module.Basis (Fin (Module.finrank k V)) k V := Module.finBasis k V
    obtain ⟨i, hi⟩ : ∃ i, bV.coord i v₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv₀ (bV.repr.injective (by ext i; simpa [Module.Basis.coord_apply] using hall i))
    have h0 : v₀ ⊗ₜ[k] m = 0 := LinearMap.congr_fun (congrArg Subtype.val hm) v₀
    have h1 := congrArg (leftCoord (bV.coord i)) h0
    simp only [leftCoord_tmul, map_zero, smul_eq_zero] at h1
    exact h1.resolve_left hi
  have hΦ_surj : Function.Surjective Φ := by
    intro f
    let bM : Module.Basis (Fin (Module.finrank k M)) k M := Module.finBasis k M
    have hc_ex : ∀ j : Fin (Module.finrank k M),
        ∃ c : k, comodCoord (bM.coord j) ∘ₗ f.1 = c • LinearMap.id := by
      intro j
      refine schur_comod hL ?_
      have hπ : (comodCoord (bM.coord j)).rTensor C ∘ₗ H.ρ = L.ρ ∘ₗ comodCoord (bM.coord j) := by
        apply LinearMap.ext
        intro x
        change ((comodCoord (bM.coord j)).rTensor C) (H.ρ x) = L.ρ (comodCoord (bM.coord j) x)
        rw [hH.1]
        exact comodCoord_tensorInf L.ρ (bM.coord j) x
      calc
        (comodCoord (bM.coord j) ∘ₗ f.1).rTensor C ∘ₗ L.ρ
            = (comodCoord (bM.coord j)).rTensor C ∘ₗ (f.1.rTensor C ∘ₗ L.ρ) := by
              rw [LinearMap.rTensor_comp, LinearMap.comp_assoc]
        _ = (comodCoord (bM.coord j)).rTensor C ∘ₗ (H.ρ ∘ₗ f.1) := by rw [f.2]
        _ = ((comodCoord (bM.coord j)).rTensor C ∘ₗ H.ρ) ∘ₗ f.1 := by
              rw [LinearMap.comp_assoc]
        _ = L.ρ ∘ₗ (comodCoord (bM.coord j) ∘ₗ f.1) := by
              rw [hπ, LinearMap.comp_assoc]
    choose c hc using hc_ex
    refine ⟨∑ j, c j • bM j, ?_⟩
    apply Subtype.ext
    ext v
    change v ⊗ₜ[k] (∑ j, c j • bM j) = f.1 v
    rw [← sum_comodCoord_finBasis bM (f.1 v), TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := LinearMap.congr_fun (hc j) v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hj
    rw [hj, TensorProduct.smul_tmul]
  refine ⟨LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩, fun g m => ?_⟩
  apply Subtype.ext
  ext v
  change v ⊗ₜ[k] τ g m = H.σ g (L.σ g⁻¹ v ⊗ₜ[k] m)
  rw [hH.2 g, TensorProduct.congr_tmul, monoidHom_linearEquiv_mul_inv L.σ]

/-- Part (1c-ii): Uniqueness of the `Γ`-module factor `M` when `L` is fixed. -/
lemma uniqueness_grp_factor [IsAlgClosed k] {V M₁ M₂ : Type u}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup M₁] [Module k M₁] [Module.Finite k M₁]
    [AddCommGroup M₂] [Module k M₂] [Module.Finite k M₂]
    {α : Γ →* (C ≃ₐ[k] C)} (L : HRep k C Γ V α)
    (τ₁ : Γ →* (M₁ ≃ₗ[k] M₁)) (τ₂ : Γ →* (M₂ ≃ₗ[k] M₂))
    (H₁ : HRep k C Γ (V ⊗[k] M₁) α) (H₂ : HRep k C Γ (V ⊗[k] M₂) α)
    (hL : IsSimpleComod L.toComod)
    (hH₁ : IsTensorInf L τ₁ H₁) (hH₂ : IsTensorInf L τ₂ H₂)
    (e : HRepEquiv H₁ H₂) :
    Nonempty (GrpRepEquiv τ₁ τ₂) := by
  obtain ⟨e₁, he₁⟩ := linearEquiv_homComod_tensorInf L τ₁ H₁ hL hH₁
  obtain ⟨e₂, he₂⟩ := linearEquiv_homComod_tensorInf L τ₂ H₂ hL hH₂
  have e_inv_hom : e.toLinearEquiv.symm.toLinearMap.rTensor C ∘ₗ H₂.ρ =
      H₁.ρ ∘ₗ e.toLinearEquiv.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    have h1 := LinearMap.congr_fun e.map_ρ (e.toLinearEquiv.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at h1 ⊢
    rw [← h1, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have hc : e.toLinearEquiv.symm.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro y; exact e.toLinearEquiv.symm_apply_apply y
    rw [hc, LinearMap.rTensor_id, LinearMap.id_apply]
  let post : homComod L.toComod H₁.toComod ≃ₗ[k] homComod L.toComod H₂.toComod :=
    LinearEquiv.ofLinearMap
      { toFun := fun f =>
          ⟨e.toLinearEquiv.toLinearMap ∘ₗ f.1, by
            show (e.toLinearEquiv.toLinearMap ∘ₗ f.1).rTensor C ∘ₗ L.ρ =
              H₂.ρ ∘ₗ (e.toLinearEquiv.toLinearMap ∘ₗ f.1)
            rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, f.2,
              ← LinearMap.comp_assoc, e.map_ρ, LinearMap.comp_assoc]⟩
        map_add' := fun f₁ f₂ => by ext v; simp
        map_smul' := fun a f => by ext v; simp }
      { toFun := fun f =>
          ⟨e.toLinearEquiv.symm.toLinearMap ∘ₗ f.1, by
            show (e.toLinearEquiv.symm.toLinearMap ∘ₗ f.1).rTensor C ∘ₗ L.ρ =
              H₁.ρ ∘ₗ (e.toLinearEquiv.symm.toLinearMap ∘ₗ f.1)
            rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, f.2,
              ← LinearMap.comp_assoc, e_inv_hom, LinearMap.comp_assoc]⟩
        map_add' := fun f₁ f₂ => by ext v; simp
        map_smul' := fun a f => by ext v; simp }
      (by ext f v; simp)
      (by ext f v; simp)
  have hpost_act : ∀ (g : Γ) (f : homComod L.toComod H₁.toComod),
      post (homComodAct L H₁ g f) = homComodAct L H₂ g (post f) := by
    intro g f
    apply Subtype.ext
    ext v
    exact e.map_σ g (f.1 (L.σ g⁻¹ v))
  refine ⟨⟨(e₁.trans post).trans e₂.symm, fun g m => ?_⟩⟩
  simp only [LinearEquiv.trans_apply]
  rw [he₁, hpost_act]
  have h2 := he₂ g (e₂.symm (post (e₁ m)))
  rw [LinearEquiv.apply_symm_apply] at h2
  exact (e₂.symm_apply_eq).mpr h2.symm

end Part1

section Part2

/-- Frobenius additivity `(x + y)^p = x^p + y^p` on any commutative `k`-algebra in char `p`,
including the zero ring. -/
lemma add_pow_prime_of_algebra (k : Type u) {R : Type u} [Field k] [CommRing R] [Algebra k R]
    {p : ℕ} (hp : p.Prime) [CharP k p] (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have : Fact p.Prime := ⟨hp⟩
    have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
    exact add_pow_char x y p

lemma add_pow_prime_pow_of_algebra (k : Type u) {R : Type u} [Field k] [CommRing R] [Algebra k R]
    {p : ℕ} (hp : p.Prime) [CharP k p] :
    ∀ (n : ℕ) (x y : R), (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n)
  | 0, x, y => by simp
  | n + 1, x, y => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_prime_pow_of_algebra k hp n,
      add_pow_prime_of_algebra k hp]

/-- The `n`-th iterate of the Frobenius endomorphism on a commutative `k`-algebra `R` of
characteristic `p`. -/
def frobRingHom (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    (p : ℕ) (hp : p.Prime) [CharP k p] (n : ℕ) : R →+* R where
  toFun x := x ^ (p ^ n)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero n hp.ne_zero)
  map_add' x y := add_pow_prime_pow_of_algebra k hp n x y

/-- The `n`-th Frobenius endomorphism on `SL₂(R)`. -/
def frobSL2 (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    (p : ℕ) (hp : p.Prime) [CharP k p] (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) R →* Matrix.SpecialLinearGroup (Fin 2) R :=
  Matrix.SpecialLinearGroup.map (frobRingHom k R p hp n)

lemma inFrobKerSL2_iff (k : Type u) {R : Type u} [Field k] [CommRing R] [Algebra k R]
    {p : ℕ} (hp : p.Prime) [CharP k p] (r' : ℕ)
    (u : Matrix.SpecialLinearGroup (Fin 2) R) :
    InFrobKerSL2 p r' u ↔ frobSL2 k R p hp r' u = 1 := by
  constructor
  · intro h
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simpa [frobSL2, frobRingHom] using h i j
  · intro h i j
    have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) R => M.1 i j) h
    simpa [frobSL2, frobRingHom] using this

lemma pow_prime_mul_of_fixed {R : Type u} [CommRing R] {p r : ℕ} {a : R}
    (ha : a ^ (p ^ r) = a) :
    ∀ m : ℕ, 1 ≤ m → a ^ (p ^ (r * m)) = a
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simpa using ha
  | m + 2, _ => by
    have ih := pow_prime_mul_of_fixed ha (m + 1) (by omega)
    have hexp : p ^ (r * (m + 2)) = p ^ (r * (m + 1)) * p ^ r := by
      rw [← pow_add, show r * (m + 1) + r = r * (m + 2) by ring]
    rw [hexp, pow_mul, ih, ha]

lemma pow_prime_mul_of_frobKer {R : Type u} [CommRing R] {p r r' : ℕ}
    (hp : p.Prime) (hr : 1 ≤ r) {i j : Fin 2} {a : R}
    (ha : a ^ (p ^ r') = (1 : Matrix (Fin 2) (Fin 2) R) i j) :
    a ^ (p ^ (r * r')) = (1 : Matrix (Fin 2) (Fin 2) R) i j := by
  have hexp : p ^ (r * r') = p ^ r' * p ^ ((r - 1) * r') := by
    rw [← pow_add]
    congr 1
    have h1 : 1 + (r - 1) = r := by omega
    calc
      r * r' = (1 + (r - 1)) * r' := by rw [h1]
      _ = r' + (r - 1) * r' := by ring
  rw [hexp, pow_mul, ha]
  have hpos : p ^ ((r - 1) * r') ≠ 0 := pow_ne_zero _ hp.ne_zero
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, zero_pow hpos]

lemma sl2_norm_and_triv_inter (k : Type u) {R : Type u} [Field k] [CommRing R] [Algebra k R]
    {p : ℕ} (hp : p.Prime) [CharP k p] {r r' : ℕ} (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (g u : Matrix.SpecialLinearGroup (Fin 2) R) :
    (InFrobKerSL2 p r' u → InFrobKerSL2 p r' (g * u * g⁻¹)) ∧
    (InFixedSL2 p r u → InFrobKerSL2 p r' u → u = 1) := by
  constructor
  · intro hu
    rw [inFrobKerSL2_iff k hp] at hu ⊢
    rw [map_mul, map_mul, map_inv, hu, mul_one, mul_inv_cancel]
  · intro hfix hker
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have h1 : u.1 i j ^ (p ^ (r * r')) = u.1 i j :=
      pow_prime_mul_of_fixed (hfix i j) r' hr'
    have h2 : u.1 i j ^ (p ^ (r * r')) = (1 : Matrix (Fin 2) (Fin 2) R) i j :=
      pow_prime_mul_of_frobKer hp hr (hker i j)
    exact h1.symm.trans h2

/-- The 4-dimensional commutative `k`-algebra `E = k[u, v]/(u², v²)` represented as
`k × k × k × k` with basis `(1, u, v, uv)`. -/
structure Dual2 (k : Type u) where
  c1 : k
  cu : k
  cv : k
  cuv : k

namespace Dual2

lemma ext' {k : Type u} {x y : Dual2 k} (h1 : x.c1 = y.c1) (h2 : x.cu = y.cu)
    (h3 : x.cv = y.cv) (h4 : x.cuv = y.cuv) : x = y := by
  cases x; cases y; simp_all

variable {k : Type u} [Field k]

instance : Zero (Dual2 k) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Dual2 k) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Dual2 k) :=
  ⟨fun x y => ⟨x.c1 + y.c1, x.cu + y.cu, x.cv + y.cv, x.cuv + y.cuv⟩⟩
instance : Neg (Dual2 k) := ⟨fun x => ⟨-x.c1, -x.cu, -x.cv, -x.cuv⟩⟩
instance : Sub (Dual2 k) :=
  ⟨fun x y => ⟨x.c1 - y.c1, x.cu - y.cu, x.cv - y.cv, x.cuv - y.cuv⟩⟩
instance : Mul (Dual2 k) :=
  ⟨fun x y =>
    ⟨x.c1 * y.c1,
     x.c1 * y.cu + x.cu * y.c1,
     x.c1 * y.cv + x.cv * y.c1,
     x.c1 * y.cuv + x.cu * y.cv + x.cv * y.cu + x.cuv * y.c1⟩⟩

@[simp] lemma zero_c1 : (0 : Dual2 k).c1 = 0 := rfl
@[simp] lemma zero_cu : (0 : Dual2 k).cu = 0 := rfl
@[simp] lemma zero_cv : (0 : Dual2 k).cv = 0 := rfl
@[simp] lemma zero_cuv : (0 : Dual2 k).cuv = 0 := rfl
@[simp] lemma one_c1 : (1 : Dual2 k).c1 = 1 := rfl
@[simp] lemma one_cu : (1 : Dual2 k).cu = 0 := rfl
@[simp] lemma one_cv : (1 : Dual2 k).cv = 0 := rfl
@[simp] lemma one_cuv : (1 : Dual2 k).cuv = 0 := rfl
@[simp] lemma add_c1 (x y : Dual2 k) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_cu (x y : Dual2 k) : (x + y).cu = x.cu + y.cu := rfl
@[simp] lemma add_cv (x y : Dual2 k) : (x + y).cv = x.cv + y.cv := rfl
@[simp] lemma add_cuv (x y : Dual2 k) : (x + y).cuv = x.cuv + y.cuv := rfl
@[simp] lemma neg_c1 (x : Dual2 k) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_cu (x : Dual2 k) : (-x).cu = -x.cu := rfl
@[simp] lemma neg_cv (x : Dual2 k) : (-x).cv = -x.cv := rfl
@[simp] lemma neg_cuv (x : Dual2 k) : (-x).cuv = -x.cuv := rfl
@[simp] lemma sub_c1 (x y : Dual2 k) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_cu (x y : Dual2 k) : (x - y).cu = x.cu - y.cu := rfl
@[simp] lemma sub_cv (x y : Dual2 k) : (x - y).cv = x.cv - y.cv := rfl
@[simp] lemma sub_cuv (x y : Dual2 k) : (x - y).cuv = x.cuv - y.cuv := rfl
@[simp] lemma mul_c1 (x y : Dual2 k) : (x * y).c1 = x.c1 * y.c1 := rfl
@[simp] lemma mul_cu (x y : Dual2 k) : (x * y).cu = x.c1 * y.cu + x.cu * y.c1 := rfl
@[simp] lemma mul_cv (x y : Dual2 k) : (x * y).cv = x.c1 * y.cv + x.cv * y.c1 := rfl
@[simp] lemma mul_cuv (x y : Dual2 k) :
    (x * y).cuv = x.c1 * y.cuv + x.cu * y.cv + x.cv * y.cu + x.cuv * y.c1 := rfl

instance : CommRing (Dual2 k) where
  add_assoc a b c := by apply ext' <;> simp [add_assoc]
  zero_add a := by apply ext' <;> simp
  add_zero a := by apply ext' <;> simp
  add_comm a b := by apply ext' <;> simp [add_comm]
  neg_add_cancel a := by apply ext' <;> simp
  sub_eq_add_neg a b := by apply ext' <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by apply ext' <;> simp <;> ring
  one_mul a := by apply ext' <;> simp
  mul_one a := by apply ext' <;> simp
  left_distrib a b c := by apply ext' <;> simp <;> ring
  right_distrib a b c := by apply ext' <;> simp <;> ring
  zero_mul a := by apply ext' <;> simp
  mul_zero a := by apply ext' <;> simp
  mul_comm a b := by apply ext' <;> simp <;> ring

instance : SMul k (Dual2 k) :=
  ⟨fun a x => ⟨a * x.c1, a * x.cu, a * x.cv, a * x.cuv⟩⟩

@[simp] lemma smul_c1 (a : k) (x : Dual2 k) : (a • x).c1 = a * x.c1 := rfl
@[simp] lemma smul_cu (a : k) (x : Dual2 k) : (a • x).cu = a * x.cu := rfl
@[simp] lemma smul_cv (a : k) (x : Dual2 k) : (a • x).cv = a * x.cv := rfl
@[simp] lemma smul_cuv (a : k) (x : Dual2 k) : (a • x).cuv = a * x.cuv := rfl

instance : Algebra k (Dual2 k) where
  algebraMap :=
    { toFun := fun a => ⟨a, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by apply ext' <;> simp
      map_zero' := rfl
      map_add' := fun a b => by apply ext' <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' a x := by apply ext' <;> simp

@[simp] lemma algebraMap_c1 (a : k) : (algebraMap k (Dual2 k) a).c1 = a := rfl
@[simp] lemma algebraMap_cu (a : k) : (algebraMap k (Dual2 k) a).cu = 0 := rfl
@[simp] lemma algebraMap_cv (a : k) : (algebraMap k (Dual2 k) a).cv = 0 := rfl
@[simp] lemma algebraMap_cuv (a : k) : (algebraMap k (Dual2 k) a).cuv = 0 := rfl

def pr1 (k : Type u) [Field k] : Dual2 k →ₗ[k] k where
  toFun x := x.c1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pru (k : Type u) [Field k] : Dual2 k →ₗ[k] k where
  toFun x := x.cu
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def prv (k : Type u) [Field k] : Dual2 k →ₗ[k] k where
  toFun x := x.cv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pruv (k : Type u) [Field k] : Dual2 k →ₗ[k] k where
  toFun x := x.cuv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma u_pow_eq_zero {m : ℕ} (hm : 2 ≤ m) : (⟨0, 1, 0, 0⟩ : Dual2 k) ^ m = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add]
  have h2 : (⟨0, 1, 0, 0⟩ : Dual2 k) ^ 2 = 0 := by
    rw [sq]; apply ext' <;> simp
  rw [h2, zero_mul]

lemma v_pow_eq_zero {m : ℕ} (hm : 2 ≤ m) : (⟨0, 0, 1, 0⟩ : Dual2 k) ^ m = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add]
  have h2 : (⟨0, 0, 1, 0⟩ : Dual2 k) ^ 2 = 0 := by
    rw [sq]; apply ext' <;> simp
  rw [h2, zero_mul]

lemma one_add_uv_pow (m : ℕ) : (⟨1, 0, 0, 1⟩ : Dual2 k) ^ m = ⟨1, 0, 0, (m : k)⟩ := by
  induction m with
  | zero => apply ext' <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    apply ext'
    · change (1 : k) * 1 = 1; ring
    · change (1 : k) * 0 + 0 * 1 = 0; ring
    · change (1 : k) * 0 + 0 * 1 = 0; ring
    · change (1 : k) * 1 + 0 * 0 + 0 * 0 + (m : k) * 1 = ((m + 1 : ℕ) : k)
      push_cast; ring

end Dual2

/-- Canonical `R`-linear equivalence
`R ⊗[k] Matrix (Fin 2) (Fin 2) k ≃ₗ[R] Matrix (Fin 2) (Fin 2) R`. -/
def matTensorToFun (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    (R ⊗[k] Matrix (Fin 2) (Fin 2) k) →ₗ[R] Matrix (Fin 2) (Fin 2) R :=
  let fk : (R ⊗[k] Matrix (Fin 2) (Fin 2) k) →ₗ[k] Matrix (Fin 2) (Fin 2) R :=
    TensorProduct.lift
      { toFun := fun r =>
          { toFun := fun X => r • X.map (algebraMap k R)
            map_add' := fun X Y => by ext i j; simp [mul_add]
            map_smul' := fun a X => by
              ext i j
              simp only [Matrix.smul_apply, Matrix.map_apply, RingHom.id_apply, smul_eq_mul]
              rw [Algebra.smul_def, map_mul]
              ring }
        map_add' := fun r₁ r₂ => by ext X i j; simp [add_mul]
        map_smul' := fun a r => by
          ext X i j
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.map_apply,
            RingHom.id_apply, smul_eq_mul, LinearMap.smul_apply]
          rw [Algebra.smul_def, Algebra.smul_def]
          ring }
  { toFun := fk
    map_add' := fk.map_add
    map_smul' := fun s x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r X =>
        change fk ((s * r) ⊗ₜ[k] X) = s • fk (r ⊗ₜ[k] X)
        simp [fk, mul_smul]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [smul_add, map_add, map_add, smul_add, hx₁, hx₂] }

def matTensorEquiv (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    (R ⊗[k] Matrix (Fin 2) (Fin 2) k) ≃ₗ[R] Matrix (Fin 2) (Fin 2) R :=
  LinearEquiv.ofLinearMap
    (matTensorToFun k R)
    { toFun := fun Y =>
        ∑ i : Fin 2, ∑ j : Fin 2, Y i j ⊗ₜ[k] Matrix.single i j (1 : k)
      map_add' := fun Y₁ Y₂ => by
        simp only [Matrix.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun r Y => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rfl }
    (by
      ext Y i j
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        map_sum, matTensorToFun, TensorProduct.lift.tmul, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi)
    (by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r X =>
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          matTensorToFun, TensorProduct.lift.tmul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        have hX : X = ∑ i : Fin 2, ∑ j : Fin 2, X i j • Matrix.single i j (1 : k) := by
          ext i j
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hj'; simp [hj']
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun j' _ => ?_
            simp [hi']
          · intro hi; exact absurd (Finset.mem_univ i) hi
        conv_rhs => rw [hX]
        simp only [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, hx₁, hx₂])

@[simp]
lemma matTensorEquiv_tmul (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    (r : R) (X : Matrix (Fin 2) (Fin 2) k) :
    matTensorEquiv k R (r ⊗ₜ[k] X) = r • X.map (algebraMap k R) := by
  simp [matTensorEquiv, matTensorToFun]

/-- Linear equivalence `Y ↦ M * Y * (F^n(M)).transpose` on `Matrix (Fin 2) (Fin 2) R`. -/
def sl2MatLin (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    (p : ℕ) (hp : p.Prime) [CharP k p] (n : ℕ)
    (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R ≃ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun Y := M.1 * Y * (frobSL2 k R p hp n M).1.transpose
  invFun Y := (M⁻¹).1 * Y * (frobSL2 k R p hp n M⁻¹).1.transpose
  map_add' Y₁ Y₂ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r Y := by simp
  left_inv Y := by
    have hM : (M⁻¹).1 * M.1 = 1 := congrArg Subtype.val (inv_mul_cancel M)
    have hF : (frobSL2 k R p hp n M).1.transpose * (frobSL2 k R p hp n M⁻¹).1.transpose = 1 := by
      rw [← Matrix.transpose_mul]
      have h1 : (frobSL2 k R p hp n M⁻¹).1 * (frobSL2 k R p hp n M).1 = 1 := by
        change (frobSL2 k R p hp n M⁻¹ * frobSL2 k R p hp n M).1 = 1
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rw [h1, Matrix.transpose_one]
    calc
      (M⁻¹).1 * (M.1 * Y * (frobSL2 k R p hp n M).1.transpose) *
          (frobSL2 k R p hp n M⁻¹).1.transpose
          = ((M⁻¹).1 * M.1) * Y *
              ((frobSL2 k R p hp n M).1.transpose * (frobSL2 k R p hp n M⁻¹).1.transpose) := by
            simp only [Matrix.mul_assoc]
      _ = Y := by rw [hM, hF, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    have hM : M.1 * (M⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel M)
    have hF : (frobSL2 k R p hp n M⁻¹).1.transpose * (frobSL2 k R p hp n M).1.transpose = 1 := by
      rw [← Matrix.transpose_mul]
      have h1 : (frobSL2 k R p hp n M).1 * (frobSL2 k R p hp n M⁻¹).1 = 1 := by
        change (frobSL2 k R p hp n M * frobSL2 k R p hp n M⁻¹).1 = 1
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rw [h1, Matrix.transpose_one]
    calc
      M.1 * ((M⁻¹).1 * Y * (frobSL2 k R p hp n M⁻¹).1.transpose) *
          (frobSL2 k R p hp n M).1.transpose
          = (M.1 * (M⁻¹).1) * Y *
              ((frobSL2 k R p hp n M⁻¹).1.transpose * (frobSL2 k R p hp n M).1.transpose) := by
            simp only [Matrix.mul_assoc]
      _ = Y := by rw [hM, hF, Matrix.one_mul, Matrix.mul_one]

/-- Group homomorphism `SL₂(R) →* Aut_R(R ⊗_k Matrix (Fin 2) (Fin 2) k)` for the twisted
representation `k² ⊗_k (k²)^{(n)}`. -/
def sl2TwistedAct (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    (p : ℕ) (hp : p.Prime) [CharP k p] (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) R →*
      ((R ⊗[k] Matrix (Fin 2) (Fin 2) k) ≃ₗ[R] (R ⊗[k] Matrix (Fin 2) (Fin 2) k)) where
  toFun M :=
    (matTensorEquiv k R).trans ((sl2MatLin k R p hp n M).trans (matTensorEquiv k R).symm)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply (matTensorEquiv k R).injective
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    change (1 : Matrix (Fin 2) (Fin 2) R) * matTensorEquiv k R x *
        (frobSL2 k R p hp n 1).1.transpose = matTensorEquiv k R x
    rw [map_one]
    change (1 : Matrix (Fin 2) (Fin 2) R) * matTensorEquiv k R x *
        (1 : Matrix (Fin 2) (Fin 2) R).transpose = matTensorEquiv k R x
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  map_mul' M₁ M₂ := by
    apply LinearEquiv.ext
    intro x
    apply (matTensorEquiv k R).injective
    rw [LinearEquiv.mul_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    change (M₁ * M₂).1 * matTensorEquiv k R x * (frobSL2 k R p hp n (M₁ * M₂)).1.transpose =
      M₁.1 * (M₂.1 * matTensorEquiv k R x * (frobSL2 k R p hp n M₂).1.transpose) *
        (frobSL2 k R p hp n M₁).1.transpose
    rw [map_mul]
    change (M₁.1 * M₂.1) * matTensorEquiv k R x *
        ((frobSL2 k R p hp n M₁).1 * (frobSL2 k R p hp n M₂).1).transpose =
      M₁.1 * (M₂.1 * matTensorEquiv k R x * (frobSL2 k R p hp n M₂).1.transpose) *
        (frobSL2 k R p hp n M₁).1.transpose
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

lemma sl2TwistedAct_eval {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {p : ℕ} (hp : p.Prime) [CharP k p] (n : ℕ)
    (M : Matrix.SpecialLinearGroup (Fin 2) R) (x : R ⊗[k] Matrix (Fin 2) (Fin 2) k) :
    matTensorEquiv k R (sl2TwistedAct k R p hp n M x) =
      M.1 * matTensorEquiv k R x * (frobSL2 k R p hp n M).1.transpose := by
  change matTensorEquiv k R
      ((matTensorEquiv k R).symm (sl2MatLin k R p hp n M (matTensorEquiv k R x))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The twisted tensor-product rational representation `k² ⊗_k (k²)^{(n)}` of `SL₂`,
realized on `Matrix (Fin 2) (Fin 2) k` by `M · X = M * X * (F^n(M)).transpose`. -/
def sl2TwistedRep (k : Type u) [Field k] (p : ℕ) (hp : p.Prime) [CharP k p] (n : ℕ) :
    SL2Rep k (Matrix (Fin 2) (Fin 2) k) where
  act := fun R _ _ => sl2TwistedAct k R p hp n
  naturality := fun {R S} _ _ _ _ f g r X => by
    apply (matTensorEquiv k S).injective
    have hcomm : ∀ y : R ⊗[k] Matrix (Fin 2) (Fin 2) k,
        matTensorEquiv k S (TensorProduct.map f.toLinearMap LinearMap.id y) =
          (matTensorEquiv k R y).map f.toRingHom := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul r' X' =>
        ext i j
        simp [AlgHom.commutes]
      | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂, Matrix.map_add]
    rw [hcomm, sl2TwistedAct_eval, sl2TwistedAct_eval, matTensorEquiv_tmul, matTensorEquiv_tmul]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, frobSL2, frobRingHom, Matrix.SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, AlgHom.coe_toRingHom, map_pow, AlgHom.commutes]

lemma sl2TwistedRep_act_eval {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {p : ℕ} (hp : p.Prime) [CharP k p] (n : ℕ)
    (M : Matrix.SpecialLinearGroup (Fin 2) R) (x : R ⊗[k] Matrix (Fin 2) (Fin 2) k) :
    matTensorEquiv k R ((sl2TwistedRep k p hp n).act R M x) =
      M.1 * matTensorEquiv k R x * (frobSL2 k R p hp n M).1.transpose :=
  sl2TwistedAct_eval hp n M x

lemma leftCoord_matTensorEquiv_symm {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (φ : R →ₗ[k] k) (Y : Matrix (Fin 2) (Fin 2) R) :
    leftCoord φ ((matTensorEquiv k R).symm Y) = Y.map φ := by
  change leftCoord φ (∑ i : Fin 2, ∑ j : Fin 2, Y i j ⊗ₜ[k] Matrix.single i j (1 : k)) = Y.map φ
  simp only [map_sum, leftCoord_tmul]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Irreducibility of `sl2TwistedRep k p hp (r * r')` on `H = SL₂^{F^r} ⋊ (SL₂)_{r'}`. -/
lemma sl2TwistedRep_irreducible_H (k : Type u) [Field k]
    (p : ℕ) (hp : p.Prime) [CharP k p] (r r' : ℕ) (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (W : Submodule k (Matrix (Fin 2) (Fin 2) k))
    (hW : IsSemidirectInvariant p r r' (sl2TwistedRep k p hp (r * r')) W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    let n := r * r'
    let Grep := sl2TwistedRep k p hp n
    let uE : Dual2 k := ⟨0, 1, 0, 0⟩
    let vE : Dual2 k := ⟨0, 0, 1, 0⟩
    let uvE : Dual2 k := ⟨0, 0, 0, 1⟩
    let ME_mat : Matrix (Fin 2) (Fin 2) (Dual2 k) := ![![1 + uvE, uE], ![vE, 1]]
    have hME_det : ME_mat.det = 1 := by
      rw [Matrix.det_fin_two]
      apply Dual2.ext' <;> simp [ME_mat, uE, vE, uvE]
    let ME : Matrix.SpecialLinearGroup (Fin 2) (Dual2 k) := ⟨ME_mat, hME_det⟩
    have hME_ker : InFrobKerSL2 p r' ME := by
      have hpr'_ge2 : 2 ≤ p ^ r' :=
        le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hpr'_cast : ((p ^ r' : ℕ) : k) = 0 := by
        have hdvd : p ∣ p ^ r' := dvd_pow_self p (by omega)
        exact (CharP.cast_eq_zero_iff k p (p ^ r')).mpr hdvd
      intro i j
      fin_cases i <;> fin_cases j
      · have h1uv : (1 : Dual2 k) + uvE = ⟨1, 0, 0, 1⟩ := by
          apply Dual2.ext' <;> simp [uvE]
        change ((1 : Dual2 k) + uvE) ^ (p ^ r') = 1
        rw [h1uv, Dual2.one_add_uv_pow, hpr'_cast]; rfl
      · exact Dual2.u_pow_eq_zero hpr'_ge2
      · exact Dual2.v_pow_eq_zero hpr'_ge2
      · exact one_pow _
    have hME_frob : frobSL2 k (Dual2 k) p hp n ME = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      exact pow_prime_mul_of_frobKer hp hr (hME_ker i j)
    let rw0 (w : Fin 2 → k) : Matrix (Fin 2) (Fin 2) k := ![![w 0, w 1], ![0, 0]]
    let rw1 (w : Fin 2 → k) : Matrix (Fin 2) (Fin 2) k := ![![0, 0], ![w 0, w 1]]
    have hrow_split : ∀ X ∈ W,
        rw0 (X 0) ∈ W ∧ rw0 (X 1) ∈ W ∧ rw1 (X 0) ∈ W ∧ rw1 (X 1) ∈ W := by
      intro X hXW
      have h1_fix : InFixedSL2 p r (1 : Matrix.SpecialLinearGroup (Fin 2) (Dual2 k)) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [zero_pow (pow_ne_zero r hp.ne_zero)]
      have hact := hW (Dual2 k) 1 ME h1_fix hME_ker (1 ⊗ₜ[k] ⟨X, hXW⟩)
      rw [one_mul] at hact
      have heval : Grep.act (Dual2 k) ME (W.subtype.lTensor (Dual2 k) (1 ⊗ₜ[k] ⟨X, hXW⟩)) =
          (matTensorEquiv k (Dual2 k)).symm (ME.1 * X.map (algebraMap k (Dual2 k))) := by
        apply (matTensorEquiv k (Dual2 k)).injective
        rw [LinearEquiv.apply_symm_apply, sl2TwistedRep_act_eval, hME_frob]
        simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, matTensorEquiv_tmul, one_smul]
        change ME.1 * X.map (algebraMap k (Dual2 k)) *
            (1 : Matrix (Fin 2) (Fin 2) (Dual2 k)).transpose =
          ME.1 * X.map (algebraMap k (Dual2 k))
        rw [Matrix.transpose_one, Matrix.mul_one]
      rw [heval] at hact
      have h_uv := mem_range_lTensor_subtype_imp_leftCoord W hact (Dual2.pruv k)
      have h_u := mem_range_lTensor_subtype_imp_leftCoord W hact (Dual2.pru k)
      have h_v := mem_range_lTensor_subtype_imp_leftCoord W hact (Dual2.prv k)
      have h_1 := mem_range_lTensor_subtype_imp_leftCoord W hact (Dual2.pr1 k - Dual2.pruv k)
      rw [leftCoord_matTensorEquiv_symm] at h_uv h_u h_v h_1
      have eq_uv : (ME.1 * X.map (algebraMap k (Dual2 k))).map (Dual2.pruv k) = rw0 (X 0) := by
        ext i j
        rw [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [rw0, ME, ME_mat, uE, vE, uvE, Dual2.pruv]
      have eq_u : (ME.1 * X.map (algebraMap k (Dual2 k))).map (Dual2.pru k) = rw0 (X 1) := by
        ext i j
        rw [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [rw0, ME, ME_mat, uE, vE, uvE, Dual2.pru]
      have eq_v : (ME.1 * X.map (algebraMap k (Dual2 k))).map (Dual2.prv k) = rw1 (X 0) := by
        ext i j
        rw [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [rw1, ME, ME_mat, uE, vE, uvE, Dual2.prv]
      have eq_1 : (ME.1 * X.map (algebraMap k (Dual2 k))).map (Dual2.pr1 k - Dual2.pruv k) =
          rw1 (X 1) := by
        ext i j
        rw [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;>
          simp [rw1, ME, ME_mat, uE, vE, uvE, Dual2.pr1, Dual2.pruv]
      exact ⟨eq_uv ▸ h_uv, eq_u ▸ h_u, eq_v ▸ h_v, eq_1 ▸ h_1⟩
    let W₂ : Submodule k (Fin 2 → k) :=
      { carrier := { w | rw0 w ∈ W }
        add_mem' := fun {w₁ w₂} h₁ h₂ => by
          show rw0 (w₁ + w₂) ∈ W
          have heq : rw0 (w₁ + w₂) = rw0 w₁ + rw0 w₂ := by
            ext i j; rw [Matrix.add_apply]; fin_cases i <;> fin_cases j <;> simp [rw0]
          rw [heq]; exact W.add_mem h₁ h₂
        zero_mem' := by
          show rw0 0 ∈ W
          have heq : rw0 0 = 0 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [rw0]
          rw [heq]; exact W.zero_mem
        smul_mem' := fun a w hw => by
          show rw0 (a • w) ∈ W
          have heq : rw0 (a • w) = a • rw0 w := by
            ext i j; rw [Matrix.smul_apply]; fin_cases i <;> fin_cases j <;> simp [rw0]
          rw [heq]; exact W.smul_mem a hw }
    have hW₂_ne : W₂ ≠ ⊥ := by
      obtain ⟨X, hXW, hX0⟩ := (Submodule.ne_bot_iff W).mp hbot
      obtain ⟨hr00, hr10, _, _⟩ := hrow_split X hXW
      rw [Submodule.ne_bot_iff]
      by_cases h0 : X 0 ≠ 0
      · exact ⟨X 0, hr00, h0⟩
      · push Not at h0
        have h1 : X 1 ≠ 0 := by
          intro h10
          apply hX0
          ext i j
          fin_cases i
          · exact congrFun h0 j
          · exact congrFun h10 j
        exact ⟨X 1, hr10, h1⟩
    have hfix_k : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) k), InFixedSL2 p r g →
        ∀ X ∈ W, g.1 * X * g.1.transpose ∈ W := by
      intro g hg X hXW
      have h1_ker : InFrobKerSL2 p r' (1 : Matrix.SpecialLinearGroup (Fin 2) k) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [zero_pow (pow_ne_zero r' hp.ne_zero)]
      have hact := hW k g 1 hg h1_ker (1 ⊗ₜ[k] ⟨X, hXW⟩)
      rw [mul_one] at hact
      have hgfrob : frobSL2 k k p hp n g = g := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        exact pow_prime_mul_of_fixed (hg i j) r' hr'
      have heval : Grep.act k g (W.subtype.lTensor k (1 ⊗ₜ[k] ⟨X, hXW⟩)) =
          (matTensorEquiv k k).symm (g.1 * X * g.1.transpose) := by
        apply (matTensorEquiv k k).injective
        rw [LinearEquiv.apply_symm_apply, sl2TwistedRep_act_eval, hgfrob]
        simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, matTensorEquiv_tmul, one_smul]
        have hXmap : X.map (algebraMap k k) = X := by ext i j; simp
        rw [hXmap]
      rw [heval] at hact
      have hmem := mem_range_lTensor_subtype_imp_leftCoord W hact LinearMap.id
      rw [leftCoord_matTensorEquiv_symm] at hmem
      have hmap : (g.1 * X * g.1.transpose).map (LinearMap.id : k →ₗ[k] k) =
          g.1 * X * g.1.transpose := by ext i j; simp
      rwa [hmap] at hmem
    let T₁_mat : Matrix (Fin 2) (Fin 2) k := ![![1, 1], ![0, 1]]
    let T₂_mat : Matrix (Fin 2) (Fin 2) k := ![![1, 0], ![1, 1]]
    let T₁ : Matrix.SpecialLinearGroup (Fin 2) k :=
      ⟨T₁_mat, by rw [Matrix.det_fin_two]; simp [T₁_mat]⟩
    let T₂ : Matrix.SpecialLinearGroup (Fin 2) k :=
      ⟨T₂_mat, by rw [Matrix.det_fin_two]; simp [T₂_mat]⟩
    have hT₁_fix : InFixedSL2 p r T₁ := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [T₁, T₁_mat, zero_pow (pow_ne_zero r hp.ne_zero)]
    have hT₂_fix : InFixedSL2 p r T₂ := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [T₂, T₂_mat, zero_pow (pow_ne_zero r hp.ne_zero)]
    have hT₁_W₂ : ∀ w ∈ W₂, (![w 0 + w 1, w 1] : Fin 2 → k) ∈ W₂ := by
      intro w hw
      have h1 : rw0 ((T₁.1 * rw0 w * T₁.1.transpose) 0) ∈ W :=
        (hrow_split _ (hfix_k T₁ hT₁_fix _ hw)).1
      show rw0 ![w 0 + w 1, w 1] ∈ W
      have heq : (T₁.1 * rw0 w * T₁.1.transpose) 0 = ![w 0 + w 1, w 1] := by
        ext j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.transpose_apply]
        fin_cases j <;> simp [T₁, T₁_mat, rw0]
      rwa [heq] at h1
    have hT₂_W₂ : ∀ w ∈ W₂, (![w 0, w 0 + w 1] : Fin 2 → k) ∈ W₂ := by
      intro w hw
      have h1 : rw0 ((T₂.1 * rw0 w * T₂.1.transpose) 0) ∈ W :=
        (hrow_split _ (hfix_k T₂ hT₂_fix _ hw)).1
      show rw0 ![w 0, w 0 + w 1] ∈ W
      have heq : (T₂.1 * rw0 w * T₂.1.transpose) 0 = ![w 0, w 0 + w 1] := by
        ext j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.transpose_apply]
        fin_cases j <;> simp [T₂, T₂_mat, rw0]
      rwa [heq] at h1
    have he0_e1 : (![1, 0] : Fin 2 → k) ∈ W₂ ∧ (![0, 1] : Fin 2 → k) ∈ W₂ := by
      obtain ⟨w, hwW₂, hw0⟩ := (Submodule.ne_bot_iff W₂).mp hW₂_ne
      have hd1 : (![w 1, 0] : Fin 2 → k) ∈ W₂ := by
        have h := W₂.sub_mem (hT₁_W₂ w hwW₂) hwW₂
        have heq : (![w 0 + w 1, w 1] : Fin 2 → k) - w = ![w 1, 0] := by
          ext i; fin_cases i <;> simp
        rwa [heq] at h
      have hd2 : (![0, w 0] : Fin 2 → k) ∈ W₂ := by
        have h := W₂.sub_mem (hT₂_W₂ w hwW₂) hwW₂
        have heq : (![w 0, w 0 + w 1] : Fin 2 → k) - w = ![0, w 0] := by
          ext i; fin_cases i <;> simp
        rwa [heq] at h
      by_cases h1 : w 1 ≠ 0
      · have he0 : (![1, 0] : Fin 2 → k) ∈ W₂ := by
          have h := W₂.smul_mem (w 1)⁻¹ hd1
          have heq : (w 1)⁻¹ • (![w 1, 0] : Fin 2 → k) = ![1, 0] := by
            ext i; fin_cases i <;> simp [inv_mul_cancel₀ h1]
          rwa [heq] at h
        have he1 : (![0, 1] : Fin 2 → k) ∈ W₂ := by
          have h := W₂.sub_mem (hT₂_W₂ _ he0) he0
          have heq : (![1, 1 + 0] : Fin 2 → k) - ![1, 0] = ![0, 1] := by
            ext i; fin_cases i <;> simp
          simpa using (heq ▸ h)
        exact ⟨he0, he1⟩
      · push Not at h1
        have h0 : w 0 ≠ 0 := by
          intro h00; apply hw0; ext i; fin_cases i <;> assumption
        have he1 : (![0, 1] : Fin 2 → k) ∈ W₂ := by
          have h := W₂.smul_mem (w 0)⁻¹ hd2
          have heq : (w 0)⁻¹ • (![0, w 0] : Fin 2 → k) = ![0, 1] := by
            ext i; fin_cases i <;> simp [inv_mul_cancel₀ h0]
          rwa [heq] at h
        have he0 : (![1, 0] : Fin 2 → k) ∈ W₂ := by
          have h := W₂.sub_mem (hT₁_W₂ _ he1) he1
          have heq : (![0 + 1, 1] : Fin 2 → k) - ![0, 1] = ![1, 0] := by
            ext i; fin_cases i <;> simp
          simpa using (heq ▸ h)
        exact ⟨he0, he1⟩
    have hW₂_top : ∀ w : Fin 2 → k, w ∈ W₂ := by
      intro w
      have h := W₂.add_mem (W₂.smul_mem (w 0) he0_e1.1) (W₂.smul_mem (w 1) he0_e1.2)
      have heq : w 0 • (![1, 0] : Fin 2 → k) + w 1 • (![0, 1] : Fin 2 → k) = w := by
        ext i; fin_cases i <;> simp
      rwa [heq] at h
    rw [eq_top_iff]
    intro X _
    have hr0 : rw0 (X 0) ∈ W := hW₂_top (X 0)
    have hr1 : rw1 (X 1) ∈ W := (hrow_split _ (hW₂_top (X 1))).2.2.1
    have hsum := W.add_mem hr0 hr1
    have heq : rw0 (X 0) + rw1 (X 1) = X := by
      ext i j; rw [Matrix.add_apply]; fin_cases i <;> fin_cases j <;> simp [rw0, rw1]
    rwa [heq] at hsum

/-- Reducibility of `sl2TwistedRep k p hp (r * r')` on `(SL₂)_{r'}`. -/
lemma sl2TwistedRep_reducible_frobKer (k : Type u) [Field k]
    (p : ℕ) (hp : p.Prime) [CharP k p] (r r' : ℕ) (hr : 1 ≤ r) :
    ∃ W : Submodule k (Matrix (Fin 2) (Fin 2) k),
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsFrobKerInvariant p r' (sl2TwistedRep k p hp (r * r')) W := by
  let W_ker : Submodule k (Matrix (Fin 2) (Fin 2) k) :=
    { carrier := { X | ∀ i : Fin 2, X i 1 = 0 }
      add_mem' := fun {X Y} hX hY i => by simp [hX i, hY i]
      zero_mem' := fun _ => rfl
      smul_mem' := fun a X hX i => by simp [hX i] }
  refine ⟨W_ker, ?_, ?_, ?_⟩
  · rw [Submodule.ne_bot_iff]
    refine ⟨![![1, 0], ![0, 0]], fun i => by fin_cases i <;> rfl, ?_⟩
    intro h; exact one_ne_zero (congrFun (congrFun h 0) 0)
  · intro htop
    have hmem : (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) k) ∈ W_ker := by
      rw [htop]; trivial
    exact one_ne_zero (hmem 0)
  · intro R _ _ u hu w
    have hufrob : frobSL2 k R p hp (r * r') u = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      exact pow_prime_mul_of_frobKer hp hr (hu i j)
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul s X =>
      let Y : Matrix (Fin 2) (Fin 2) R := u.1 * (s • X.1.map (algebraMap k R))
      have hY1 : ∀ i : Fin 2, Y i 1 = 0 := by
        intro i
        simp only [Y, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [X.2 a, map_zero, mul_zero, mul_zero]
      refine ⟨∑ i : Fin 2, Y i 0 ⊗ₜ[k] ⟨Matrix.single i 0 (1 : k), fun a => by simp⟩, ?_⟩
      apply (matTensorEquiv k R).injective
      rw [sl2TwistedRep_act_eval, hufrob]
      simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, matTensorEquiv_tmul, map_sum]
      have hR : u.1 * (s • X.1.map (algebraMap k R)) *
          (1 : Matrix (Fin 2) (Fin 2) R).transpose = Y := by
        rw [Matrix.transpose_one, Matrix.mul_one]
      change ∑ i : Fin 2, Y i 0 • (Matrix.single i 0 (1 : k)).map (algebraMap k R) =
        u.1 * (s • X.1.map (algebraMap k R)) * (1 : Matrix (Fin 2) (Fin 2) R).transpose
      rw [hR]
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      fin_cases j
      · rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [hi']
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · change ∑ i' : Fin 2, Y i' 0 * (algebraMap k R) (Matrix.single i' 0 (1 : k) i 1) = Y i 1
        rw [hY1 i]
        refine Finset.sum_eq_zero fun i' _ => ?_
        simp
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hw₁ hw₂

/-- Reducibility of `sl2TwistedRep k p hp (r * r')` on `SL₂^{F^r}`. -/
lemma sl2TwistedRep_reducible_fixed (k : Type u) [Field k]
    (p : ℕ) (hp : p.Prime) [CharP k p] (r r' : ℕ) (hr' : 1 ≤ r') :
    ∃ W : Submodule k (Matrix (Fin 2) (Fin 2) k),
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsFixedInvariant p r (sl2TwistedRep k p hp (r * r')) W := by
  let J : Matrix (Fin 2) (Fin 2) k := ![![0, 1], ![-1, 0]]
  let W_fix : Submodule k (Matrix (Fin 2) (Fin 2) k) := Submodule.span k {J}
  refine ⟨W_fix, ?_, ?_, ?_⟩
  · rw [Submodule.ne_bot_iff]
    refine ⟨J, Submodule.subset_span (Set.mem_singleton J), ?_⟩
    intro h; exact one_ne_zero (congrFun (congrFun h 0) 1)
  · intro htop
    let E00 : Matrix (Fin 2) (Fin 2) k := Matrix.single 0 0 1
    have hmem : E00 ∈ W_fix := by rw [htop]; trivial
    rcases (Submodule.mem_span_singleton (R := k) (M := Matrix (Fin 2) (Fin 2) k)).mp hmem with
      ⟨a, ha⟩
    have h00 : (a • J) 0 0 = E00 0 0 :=
      congrArg (fun X : Matrix (Fin 2) (Fin 2) k => X 0 0) ha
    rw [Matrix.smul_apply] at h00
    simp [J, E00] at h00
  · intro R _ _ g hg w
    have hgfrob : frobSL2 k R p hp (r * r') g = g := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      exact pow_prime_mul_of_fixed (hg i j) r' hr'
    have hJinv : g.1 * J.map (algebraMap k R) * g.1.transpose = J.map (algebraMap k R) := by
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact g.2
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.transpose_apply, Matrix.map_apply]
      fin_cases i <;> fin_cases j <;> simp [J]
      · ring
      · linear_combination hdet
      · linear_combination -hdet
      · ring
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul s X =>
      rcases Submodule.mem_span_singleton.mp X.2 with ⟨a, ha⟩
      refine ⟨(s * algebraMap k R a) ⊗ₜ[k] ⟨J, Submodule.subset_span (Set.mem_singleton J)⟩, ?_⟩
      apply (matTensorEquiv k R).injective
      rw [sl2TwistedRep_act_eval, hgfrob]
      simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, matTensorEquiv_tmul, ← ha]
      have hmap : (a • J).map (algebraMap k R) = algebraMap k R a • J.map (algebraMap k R) := by
        ext i j; simp
      rw [hmap, smul_smul, Matrix.mul_smul, Matrix.smul_mul, hJinv]
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hw₁ hw₂

/-- Complete proof of Part 2 for `G = SL₂` over any algebraically closed field `k` of
characteristic `p > 0` and any `r, r' ≥ 1`. -/
lemma sl2_new_irreducible (k : Type u) [Field k] [IsAlgClosed k]
    (p : ℕ) (hp : p.Prime) [CharP k p] (r r' : ℕ) (hr : 1 ≤ r) (hr' : 1 ≤ r') :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V)
      (Grep : SL2Rep k V),
      Nontrivial V ∧
      (∀ W : Submodule k V, IsSemidirectInvariant p r r' Grep W → W = ⊥ ∨ W = ⊤) ∧
      (∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsFrobKerInvariant p r' Grep W) ∧
      (∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsFixedInvariant p r Grep W) :=
  ⟨Matrix (Fin 2) (Fin 2) k, inferInstance, inferInstance, inferInstance,
    sl2TwistedRep k p hp (r * r'), ⟨⟨1, 0, one_ne_zero⟩⟩,
    sl2TwistedRep_irreducible_H k p hp r r' hr hr',
    sl2TwistedRep_reducible_frobKer k p hp r r' hr,
    sl2TwistedRep_reducible_fixed k p hp r r' hr'⟩

end Part2

end MO136381Proof

theorem OMA.solution : type_of% @OMA.S_mo_136381.main := by
  refine ⟨?_, ?_⟩
  · intro k C Γ _ _ _ _ _ α _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro V M _ _ _ _ _ _ L τ
      exact ⟨⟨MO136381Proof.mkTensorInf L τ, MO136381Proof.isTensorInf_mkTensorInf L τ⟩,
        fun hL hτ H hH => MO136381Proof.isSimpleHRep_of_isTensorInf hL hτ hH⟩
    · intro V V' _ _ _ _ _ _ L U hL hU hf
      exact MO136381Proof.completeness_tensorInf L U hL hU hf
    · intro V₁ V₂ M₁ M₂ _ _ _ _ _ _ _ _ _ _ _ _ L₁ L₂ τ₁ τ₂ H₁ H₂ hL₁ hL₂ hτ₁ hτ₂ hH₁ hH₂ ⟨e⟩
      exact MO136381Proof.uniqueness_comod_factor L₁ L₂ τ₁ τ₂ H₁ H₂ hL₁ hL₂ hτ₁ hτ₂ hH₁ hH₂ e
    · intro V M₁ M₂ _ _ _ _ _ _ _ _ _ L τ₁ τ₂ H₁ H₂ hL _ _ hH₁ hH₂ ⟨e⟩
      exact MO136381Proof.uniqueness_grp_factor L τ₁ τ₂ H₁ H₂ hL hH₁ hH₂ e
  · intro k _ _ p hp hchar r r' hr hr'
    exact ⟨fun R _ _ g u => MO136381Proof.sl2_norm_and_triv_inter k hp hr hr' g u,
      MO136381Proof.sl2_new_irreducible k p hp r r' hr hr'⟩
