import OMAStatements.S_arxiv_2302_11625
import Mathlib

open OMA.S_arxiv_2302_11625

theorem OMA.aux_normal {K R : Type*} [Field K] [Ring R] [Algebra K R] (ψ : R ≃ₐ[K] R) (x : R)
    (hx : IsNormalElement x) : IsNormalElement (ψ x) := by
  unfold IsNormalElement at hx ⊢
  ext z
  constructor
  · rintro ⟨r, rfl⟩
    have h : x * ψ.symm r ∈ Set.range (x * ·) := ⟨ψ.symm r, rfl⟩
    rw [hx] at h
    obtain ⟨r', hr'⟩ := h
    refine ⟨ψ r', ?_⟩
    simp only at hr' ⊢
    rw [← map_mul, hr', map_mul, ψ.apply_symm_apply]
  · rintro ⟨r, rfl⟩
    have h : ψ.symm r * x ∈ Set.range (· * x) := ⟨ψ.symm r, rfl⟩
    rw [← hx] at h
    obtain ⟨r', hr'⟩ := h
    refine ⟨ψ r', ?_⟩
    simp only at hr' ⊢
    rw [← map_mul, hr', map_mul, ψ.apply_symm_apply]

theorem OMA.aux_adjoin {K R : Type*} [Field K] [Ring R] [Algebra K R] (ψ : R ≃ₐ[K] R) (y : R)
    (hy : y ∈ Algebra.adjoin K {x : R | IsNormalElement x}) :
    ψ y ∈ Algebra.adjoin K {x : R | IsNormalElement x} := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (OMA.aux_normal ψ x hx)
  | algebraMap r => rw [ψ.commutes]; exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

theorem OMA.aux_S {K R : Type*} [Field K] [Ring R] [Algebra K R] (grade : ℕ → Submodule K R)
    (ψ : R ≃ₐ[K] R) (hψ : ∀ d x, ψ x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (y : R)
    (hy : y ∈ normalPiece grade d) : ψ y ∈ normalPiece grade d := by
  unfold normalPiece at hy ⊢
  rw [Submodule.mem_inf] at hy ⊢
  exact ⟨(Subalgebra.mem_toSubmodule _).2 (OMA.aux_adjoin ψ y ((Subalgebra.mem_toSubmodule _).1 hy.1)),
    (hψ d y).2 hy.2⟩

theorem OMA.aux_symm {K R : Type*} [Field K] [Ring R] [Algebra K R] (grade : ℕ → Submodule K R)
    (ψ : R ≃ₐ[K] R) (hψ : ∀ d x, ψ x ∈ grade d ↔ x ∈ grade d) :
    ∀ d x, ψ.symm x ∈ grade d ↔ x ∈ grade d := by
  intro d x
  have h := hψ d (ψ.symm x)
  rw [ψ.apply_symm_apply] at h
  exact h.symm

theorem OMA.aux_comm {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (ψ : R ≃ₐ[K] R) (c : K) (x y : R) (h : x * y = c • (y * x)) :
    ψ x * ψ y = c • (ψ y * ψ x) := by
  rw [← map_mul, h, map_smul, map_mul]

theorem OMA.aux_C {K R : Type*} [Field K] [Ring R] [Algebra K R] (T S : Submodule K R)
    (ψ : R ≃ₐ[K] R) (hT : ∀ x, x ∈ T → ψ x ∈ T) (hS : ∀ y, y ∈ S → ψ.symm y ∈ S) (c : K) (x : R)
    (hx : x ∈ commonCommuting T S c) : ψ x ∈ commonCommuting T S c := by
  obtain ⟨hxT, hxS⟩ := hx
  refine ⟨hT x hxT, fun y hy => ?_⟩
  have h := OMA.aux_comm ψ c x (ψ.symm y) (hxS _ (hS y hy))
  rwa [ψ.apply_symm_apply] at h

theorem OMA.aux_rank {K R : Type*} [Field K] [Ring R] [Algebra K R] (S : Submodule K R)
    (ψ : R ≃ₐ[K] R) (hS : ∀ y, y ∈ S → ψ y ∈ S) (hS' : ∀ y, y ∈ S → ψ.symm y ∈ S) (c : K)
    (x : R) :
    Module.rank K (commutingWith S c (ψ x)) = Module.rank K (commutingWith S c x) := by
  have e : commutingWith S c x ≃ₗ[K] commutingWith S c (ψ x) :=
    { toFun := fun y => ⟨ψ y, hS _ y.2.1, OMA.aux_comm ψ c x y y.2.2⟩
      map_add' := fun a b => Subtype.ext (map_add ψ _ _)
      map_smul' := fun t a => Subtype.ext (map_smul ψ _ _)
      invFun := fun y => ⟨ψ.symm y, hS' _ y.2.1, by
        have h := OMA.aux_comm ψ.symm c (ψ x) y y.2.2
        rwa [ψ.symm_apply_apply] at h⟩
      left_inv := fun y => Subtype.ext (ψ.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (ψ.apply_symm_apply _) }
  exact e.rank_eq.symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11625.main := by
  intro K R _ _ _ grade _ φ hφ q d ℓ m S c C γ
  have hφ' := OMA.aux_symm grade φ hφ
  have hS : ∀ y, y ∈ S → φ y ∈ S := fun y hy => OMA.aux_S grade φ hφ d y hy
  have hS' : ∀ y, y ∈ S → φ.symm y ∈ S := fun y hy => OMA.aux_S grade φ.symm hφ' d y hy
  have hS'' : ∀ y, y ∈ S → φ.symm.symm y ∈ S := fun y hy => hS y hy
  have hC : ∀ x, x ∈ C → φ x ∈ C := fun x hx =>
    OMA.aux_C (grade 1) S φ (fun x hx => (hφ 1 x).2 hx) hS' c x hx
  have hC' : ∀ x, x ∈ C → φ.symm x ∈ C := fun x hx =>
    OMA.aux_C (grade 1) S φ.symm (fun x hx => (hφ' 1 x).2 hx) hS'' c x hx
  have hγ : ∀ x, x ∈ γ → φ x ∈ γ := fun x hx =>
    ⟨(hφ 1 x).2 hx.1, (OMA.aux_rank S φ hS hS' c x).trans hx.2⟩
  have hγ' : ∀ x, x ∈ γ → φ.symm x ∈ γ := fun x hx =>
    ⟨(hφ' 1 x).2 hx.1, (OMA.aux_rank S φ.symm hS' hS'' c x).trans hx.2⟩
  constructor
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hC x hx
    · intro x hx
      exact ⟨φ.symm x, hC' x hx, φ.apply_symm_apply x⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hγ x hx
    · intro x hx
      exact ⟨φ.symm x, hγ' x hx, φ.apply_symm_apply x⟩
