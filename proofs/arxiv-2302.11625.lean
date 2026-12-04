import OMAStatements.S_arxiv_2302_11625

namespace OMA.X_arxiv_2302_11625

open OMA.S_arxiv_2302_11625

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

lemma image_eq_of_mem_iff (φ : R ≃ₐ[K] R) (s t : Set R)
    (h : ∀ x, φ x ∈ t ↔ x ∈ s) : φ '' s = t := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  constructor
  · rintro ⟨z, hz, he⟩
    exact (h x).2 (φ.injective he ▸ hz)
  · intro hx
    exact ⟨x, (h x).1 hx, rfl⟩

lemma normal_iff (φ : R ≃ₐ[K] R) (x : R) :
    IsNormalElement (φ x) ↔ IsNormalElement x := by
  have left : Set.range (φ x * ·) = φ '' Set.range (x * ·) := by
    rw [← φ.surjective.range_comp (φ x * ·), ← Set.range_comp]
    simp [Function.comp_def, map_mul]
  have right : Set.range (· * φ x) = φ '' Set.range (· * x) := by
    rw [← φ.surjective.range_comp (· * φ x), ← Set.range_comp]
    simp [Function.comp_def, map_mul]
  unfold IsNormalElement
  rw [left, right, Set.image_eq_image φ.injective]

lemma normal_piece_iff (grade : ℕ → Submodule K R) (φ : R ≃ₐ[K] R)
    (hg : ∀ d x, φ x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (x : R) :
    φ x ∈ normalPiece grade d ↔ x ∈ normalPiece grade d := by
  let N := Algebra.adjoin K {x : R | IsNormalElement x}
  have hN : N.map φ.toAlgHom = N := by
    unfold N
    rw [AlgHom.map_adjoin]
    congr 1
    exact image_eq_of_mem_iff φ _ _ (normal_iff φ)
  change (φ x ∈ N ∧ φ x ∈ grade d) ↔ (x ∈ N ∧ x ∈ grade d)
  rw [hg, ← hN]
  have hm : φ x ∈ N.map φ.toAlgHom ↔ x ∈ N := by
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨z, hz, he⟩
      exact φ.injective he ▸ hz
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [hm, hN]

lemma commute_iff (φ : R ≃ₐ[K] R) (c : K) (x y : R) :
    φ x * φ y = c • (φ y * φ x) ↔ x * y = c • (y * x) := by
  have hm : φ (c • (y * x)) = c • (φ y * φ x) := by
    change φ.toLinearEquiv (c • (y * x)) = _
    rw [map_smul]
    change c • φ (y * x) = _
    rw [map_mul]
  rw [← map_mul, ← hm, φ.injective.eq_iff]

end OMA.X_arxiv_2302_11625

open OMA.S_arxiv_2302_11625 OMA.X_arxiv_2302_11625

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11625.main := by
  intro K R _ _ _ grade _ φ hg q d ℓ m
  dsimp only
  let S := normalPiece grade d
  let c : K := ↑(q ^ m)
  let C := commonCommuting (grade 1) S c
  let γ := {x : R | x ∈ grade 1 ∧ Module.rank K (commutingWith S c x) = (ℓ : Cardinal)}
  change C.map φ.toLinearEquiv.toLinearMap = C ∧ φ '' γ = γ
  have hS (x : R) : φ x ∈ S ↔ x ∈ S := normal_piece_iff grade φ hg d x
  refine ⟨?_, ?_⟩
  · apply SetLike.coe_injective
    apply image_eq_of_mem_iff φ
    intro x
    change (φ x ∈ grade 1 ∧ ∀ y ∈ S, φ x * y = c • (y * φ x)) ↔
      (x ∈ grade 1 ∧ ∀ y ∈ S, x * y = c • (y * x))
    rw [hg]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro hx y hy
      exact (commute_iff φ c x y).1 (hx (φ y) ((hS y).2 hy))
    · intro hx y hy
      obtain ⟨z, rfl⟩ := φ.surjective y
      exact (commute_iff φ c x z).2 (hx z ((hS z).1 hy))
  · apply image_eq_of_mem_iff φ
    intro x
    have hmap : (commutingWith S c x).map φ.toLinearEquiv.toLinearMap =
        commutingWith S c (φ x) := by
      apply SetLike.coe_injective
      apply image_eq_of_mem_iff φ
      intro y
      change (φ y ∈ S ∧ φ x * φ y = c • (φ y * φ x)) ↔
        (y ∈ S ∧ x * y = c • (y * x))
      rw [hS, commute_iff]
    have hr := (φ.toLinearEquiv.ofSubmodules _ _ hmap).rank_eq
    change (φ x ∈ grade 1 ∧ Module.rank K (commutingWith S c (φ x)) = (ℓ : Cardinal)) ↔
      (x ∈ grade 1 ∧ Module.rank K (commutingWith S c x) = (ℓ : Cardinal))
    rw [hg, ← hr]
