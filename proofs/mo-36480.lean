import OMAStatements.S_mo_36480

namespace OMA.X_mo_36480
open OMA.S_mo_36480

noncomputable def phi {n d : ℕ} (a : Fin n × Fin d → K) : J n d →ₗ[K] K where
  toFun x := ∑ p, a p * x p
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm]

lemma dual_apply {n d : ℕ} (φ : Module.Dual K (J n d)) (x : J n d) :
    ∑ p, φ (Pi.single p 1) * x p = φ x := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ φ x]
  apply Finset.sum_congr rfl
  intro p _
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext q
  simp [Pi.single_apply, eq_comm]

end OMA.X_mo_36480

open OMA.S_mo_36480 OMA.X_mo_36480 in
theorem OMA.solution : type_of% @OMA.S_mo_36480.main := by
  intro n V
  constructor
  · rintro ⟨m, d, a, h⟩
    refine ⟨d, fun f hf => ?_⟩
    unfold jetRank
    apply Submodule.finrank_lt_finrank_of_lt
    rw [Set.image_insert_eq]
    refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) ?_
    intro heq
    have hmem : jet d f ∈ Submodule.span K (jet d '' (V : Set (Fin n → K))) := by
      rw [heq]; exact Submodule.subset_span (Set.mem_insert _ _)
    apply hf
    rw [h]
    intro i
    have hle : Submodule.span K (jet d '' (V : Set (Fin n → K))) ≤ LinearMap.ker (phi (a i)) := by
      rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      exact (h g).1 hg i
    exact hle hmem
  · rintro ⟨d, h⟩
    classical
    let S : Submodule K (J n d) := Submodule.span K (jet d '' (V : Set (Fin n → K)))
    let b := Module.finBasis K S.dualAnnihilator
    have key : ∀ x : J n d,
        (∀ i, ∑ p, (b i : Module.Dual K (J n d)) (Pi.single p 1) * x p = 0) ↔ x ∈ S := by
      intro x
      have hS : x ∈ S ↔ ∀ φ ∈ S.dualAnnihilator, (φ : Module.Dual K (J n d)) x = 0 := by
        rw [← Submodule.mem_dualCoannihilator, Subspace.dualAnnihilator_dualCoannihilator_eq]
      rw [hS]
      constructor
      · intro hx φ hφ
        have hrep := b.sum_repr ⟨φ, hφ⟩
        have h2 := congrArg (fun ψ : S.dualAnnihilator => (ψ : Module.Dual K (J n d)) x) hrep
        simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h2
        rw [← h2]
        apply Finset.sum_eq_zero
        intro i _
        have := hx i
        rw [dual_apply] at this
        rw [this, smul_zero]
      · intro hx i
        rw [dual_apply]
        exact hx _ (b i).2
    refine ⟨Module.finrank K S.dualAnnihilator, d,
      fun i p => (b i : Module.Dual K (J n d)) (Pi.single p 1), fun f => ?_⟩
    rw [key]
    constructor
    · intro hf
      exact Submodule.subset_span ⟨f, hf, rfl⟩
    · intro hf
      by_contra hfV
      have hlt := h f hfV
      unfold jetRank at hlt
      rw [Set.image_insert_eq, Submodule.span_insert_eq_span hf] at hlt
      exact lt_irrefl _ hlt
