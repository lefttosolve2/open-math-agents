import OMAStatements.S_mo_396525
import Mathlib

namespace OMA.P_mo_396525
open Matrix

/-- Real square matrices all of whose row sums and column sums vanish. -/
def W (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | (∀ i, ∑ j, M i j = 0) ∧ (∀ j, ∑ i, M i j = 0)}
  add_mem' := by
    rintro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp [Finset.sum_add_distrib, hA1, hB1]
    · simp [Finset.sum_add_distrib, hA2, hB2]
  zero_mem' := by
    refine ⟨fun i => ?_, fun j => ?_⟩ <;> simp
  smul_mem' := by
    rintro c A ⟨hA1, hA2⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp [← Finset.mul_sum, hA1]
    · simp [← Finset.mul_sum, hA2]

lemma mem_W {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ W n ↔ (∀ i, ∑ j, M i j = 0) ∧ (∀ j, ∑ i, M i j = 0) := Iff.rfl

/-- A matrix with vanishing row and column sums is determined by its top left block. -/
lemma finrank_W_le (m : ℕ) : Module.finrank ℝ (W (m + 1)) ≤ m ^ 2 := by
  let f : W (m + 1) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := fun M => (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix Fin.castSucc Fin.castSucc
      map_add' := by intro A B; rfl
      map_smul' := by intro c A; rfl }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨M, hM1, hM2⟩ h0
    have h00 : ∀ i j : Fin m, M i.castSucc j.castSucc = 0 := by
      intro i j
      exact congrFun (congrFun h0 i) j
    have hcol : ∀ i : Fin m, M i.castSucc (Fin.last m) = 0 := by
      intro i
      have := hM1 i.castSucc
      rw [Fin.sum_univ_castSucc] at this
      simpa [h00] using this
    have hrow : ∀ j : Fin m, M (Fin.last m) j.castSucc = 0 := by
      intro j
      have := hM2 j.castSucc
      rw [Fin.sum_univ_castSucc] at this
      simpa [h00] using this
    have hlast : M (Fin.last m) (Fin.last m) = 0 := by
      have := hM1 (Fin.last m)
      rw [Fin.sum_univ_castSucc] at this
      simpa [hrow] using this
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using hlast
    · simpa using hrow j
    · simpa using hcol i
    · simpa using h00 i j
  have h := LinearMap.finrank_le_finrank_of_injective hf
  have h2 : Module.finrank ℝ (Matrix (Fin m) (Fin m) ℝ) = m ^ 2 := by
    simp [Module.finrank_matrix, sq]
  omega

lemma finrank_W_int (n : ℕ) : ((Module.finrank ℝ (W n) : ℕ) : ℤ) ≤ ((n : ℤ) - 1) ^ 2 := by
  cases n with
  | zero =>
    have h : Module.finrank ℝ (W 0) = 0 := by
      have h1 : Module.finrank ℝ (W 0) ≤ Module.finrank ℝ (Matrix (Fin 0) (Fin 0) ℝ) :=
        Submodule.finrank_le _
      have h2 : Module.finrank ℝ (Matrix (Fin 0) (Fin 0) ℝ) = 0 := by
        simp [Module.finrank_matrix]
      omega
    rw [h]; norm_num
  | succ m =>
    have h := finrank_W_le m
    push_cast
    have : ((Module.finrank ℝ (W (m + 1)) : ℕ) : ℤ) ≤ (m : ℤ) ^ 2 := by exact_mod_cast h
    simpa using this

end OMA.P_mo_396525

open OMA.S_mo_396525 OMA.P_mo_396525 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_396525.main := by
  intro n M h0 hr hc
  have hM : M ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    mem_doublyStochastic_iff_sum.2 ⟨h0, hr, hc⟩
  rw [doublyStochastic_eq_convexHull_permMatrix] at hM
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hM
  have hzW : ∀ i j, z i - z j ∈ W n := by
    intro i j
    obtain ⟨σ, hσ⟩ := hz (Set.mem_range_self i)
    obtain ⟨τ, hτ⟩ := hz (Set.mem_range_self j)
    have h1 : z i ∈ doublyStochastic ℝ (Fin n) := hσ ▸ permMatrix_mem_doublyStochastic
    have h2 : z j ∈ doublyStochastic ℝ (Fin n) := hτ ▸ permMatrix_mem_doublyStochastic
    rw [mem_doublyStochastic_iff_sum] at h1 h2
    refine ⟨fun a => ?_, fun b => ?_⟩
    · simp [Finset.sum_sub_distrib, h1.2.1, h2.2.1]
    · simp [Finset.sum_sub_distrib, h1.2.2, h2.2.2]
  have hle : vectorSpan ℝ (Set.range z) ≤ W n := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact hzW i j
  have hcard : Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
    hai.card_le_finrank_succ
  have hfin : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (W n) :=
    Submodule.finrank_mono hle
  have hW := finrank_W_int n
  choose σ hσ using fun i => hz (Set.mem_range_self i)
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => w (e.symm i), fun i => σ (e.symm i), ?_, ?_, ?_, ?_⟩
  · have : (Fintype.card ι : ℤ) ≤ (Module.finrank ℝ (W n) : ℤ) + 1 := by exact_mod_cast hcard.trans (by omega)
    linarith
  · intro i; exact (hw _).le
  · rw [← hw1]; exact Fintype.sum_equiv e.symm _ _ (fun i => rfl)
  · rw [← hsum]
    refine Fintype.sum_equiv e.symm _ _ (fun i => ?_)
    simp only [hσ]
