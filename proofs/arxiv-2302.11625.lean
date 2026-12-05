import OMAStatements.S_arxiv_2302_11625
import Mathlib
open OMA.S_arxiv_2302_11625 in
theorem normal_map_2302 {K R : Type*} [Field K] [Ring R] [Algebra K R] (f : R ≃ₐ[K] R) (x : R)
    (hx : IsNormalElement x) : IsNormalElement (f x) := by
  unfold IsNormalElement at *
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    have : x * f.symm z ∈ Set.range (fun y => y * x) := hx ▸ ⟨f.symm z, rfl⟩
    obtain ⟨t, ht⟩ := this
    refine ⟨f t, ?_⟩
    simp only at ht ⊢
    rw [← map_mul, ht, map_mul, AlgEquiv.apply_symm_apply]
  · rintro ⟨z, rfl⟩
    have : f.symm z * x ∈ Set.range (fun y => x * y) := hx ▸ ⟨f.symm z, rfl⟩
    obtain ⟨t, ht⟩ := this
    refine ⟨f t, ?_⟩
    simp only at ht ⊢
    rw [← map_mul, ht, map_mul, AlgEquiv.apply_symm_apply]

open OMA.S_arxiv_2302_11625 in
theorem adj_map_2302 {K R : Type*} [Field K] [Ring R] [Algebra K R] (f : R ≃ₐ[K] R) (y : R)
    (hy : y ∈ Algebra.adjoin K {x : R | IsNormalElement x}) :
    f y ∈ Algebra.adjoin K {x : R | IsNormalElement x} := by
  have h : (Algebra.adjoin K {x : R | IsNormalElement x}).map (f : R →ₐ[K] R) ≤
      Algebra.adjoin K {x : R | IsNormalElement x} := by
    rw [AlgHom.map_adjoin]
    apply Algebra.adjoin_mono
    rintro _ ⟨z, hz, rfl⟩
    exact normal_map_2302 f z hz
  exact h ⟨y, hy, rfl⟩

open OMA.S_arxiv_2302_11625 in
theorem S_iff_2302 {K R : Type*} [Field K] [Ring R] [Algebra K R] (grade : ℕ → Submodule K R)
    (φ : R ≃ₐ[K] R) (hφ : ∀ d x, φ x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (y : R) :
    φ y ∈ normalPiece grade d ↔ y ∈ normalPiece grade d := by
  simp only [normalPiece, Submodule.mem_inf, Subalgebra.mem_toSubmodule, hφ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := adj_map_2302 φ.symm _ h1
    simpa using this
  · rintro ⟨h1, h2⟩
    exact ⟨adj_map_2302 φ _ h1, h2⟩

open OMA.S_arxiv_2302_11625 in
theorem cw_map_2302 {K R : Type*} [Field K] [Ring R] [Algebra K R] (S : Submodule K R)
    (φ : R ≃ₐ[K] R) (hS : ∀ y, φ y ∈ S ↔ y ∈ S) (c : K) (x : R) :
    commutingWith S c (φ x) = (commutingWith S c x).map φ.toLinearEquiv.toLinearMap := by
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply]
  constructor
  · rintro ⟨hy, e⟩
    refine ⟨φ.symm y, ⟨?_, ?_⟩, by simp⟩
    · rw [← hS]; simpa using hy
    · apply φ.injective
      rw [map_mul, map_smul, map_mul]
      simpa using e
  · rintro ⟨z, ⟨hz, e⟩, rfl⟩
    refine ⟨(hS z).2 hz, ?_⟩
    rw [← map_mul, e, map_smul, map_mul]

open OMA.S_arxiv_2302_11625 in
theorem cc_iff_2302 {K R : Type*} [Field K] [Ring R] [Algebra K R] (T S : Submodule K R)
    (φ : R ≃ₐ[K] R) (hT : ∀ y, φ y ∈ T ↔ y ∈ T) (hS : ∀ y, φ y ∈ S ↔ y ∈ S) (c : K) (x : R) :
    φ x ∈ commonCommuting T S c ↔ x ∈ commonCommuting T S c := by
  show (φ x ∈ T ∧ ∀ y ∈ S, φ x * y = c • (y * φ x)) ↔ (x ∈ T ∧ ∀ y ∈ S, x * y = c • (y * x))
  rw [hT]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    apply φ.injective
    rw [map_mul, map_smul, map_mul]
    exact h2 (φ y) ((hS y).2 hy)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    have hy' : φ.symm y ∈ S := by rw [← hS]; simpa using hy
    have := congrArg φ (h2 _ hy')
    rw [map_mul, map_smul, map_mul] at this
    simpa using this

theorem img_2302 {R : Type*} (f : R ≃ R) (P : R → Prop) (h : ∀ y, P (f y) ↔ P y) :
    f '' {x | P x} = {x | P x} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).2 hx
  · intro hz
    refine ⟨f.symm z, ?_, by simp⟩
    show P (f.symm z)
    rw [← h]; simpa using hz

open OMA.S_arxiv_2302_11625 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11625.main := by
  intro K R _ _ _ grade _ φ hφ q d ℓ m S c C γ
  have hS : ∀ y, φ y ∈ S ↔ y ∈ S := S_iff_2302 grade φ hφ d
  have hC : ∀ y, φ y ∈ C ↔ y ∈ C := cc_iff_2302 (grade 1) S φ (hφ 1) hS c
  refine ⟨?_, ?_⟩
  · ext z
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hC x).2 hx
    · intro hz
      exact ⟨φ.symm z, (hC _).1 (by simpa using hz), by simp⟩
  · have := img_2302 φ.toEquiv
      (fun x => x ∈ grade 1 ∧ Module.rank K (commutingWith S c x) = (ℓ : Cardinal)) ?_
    · exact this
    intro y
    have hr : Module.rank K (commutingWith S c (φ y)) = Module.rank K (commutingWith S c y) :=
      (LinearEquiv.ofEq _ _ (cw_map_2302 S φ hS c y)).rank_eq.trans (LinearEquiv.rank_map_eq _ _)
    show (φ y ∈ grade 1 ∧ Module.rank K (commutingWith S c (φ y)) = (ℓ : Cardinal)) ↔ _
    rw [hφ, hr]
