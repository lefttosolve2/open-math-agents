import OMAStatements.S_mo_104179
import Mathlib

namespace OMA.Aux104179

theorem key {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : A.rank = 1) :
    ∃ u : Fin n → K, ∃ c : Fin n → K, ∀ i j, A i j = c j * u i := by
  rw [Matrix.rank_eq_finrank_span_cols] at hA
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hA
  have hmem : ∀ j, A.col j ∈ Submodule.span K (Set.range A.col) :=
    fun j => Submodule.subset_span ⟨j, rfl⟩
  refine ⟨(v : Fin n → K), fun j => (hv ⟨A.col j, hmem j⟩).choose, ?_⟩
  intro i j
  have h := (hv ⟨A.col j, hmem j⟩).choose_spec
  have h2 := congrArg (fun w : (Submodule.span K (Set.range A.col)) => (w : Fin n → K) i) h
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at h2
  exact h2.symm

end OMA.Aux104179

theorem OMA.solution : type_of% @OMA.S_mo_104179.main := by
  intro K _ n A hA
  obtain ⟨u, c, h⟩ := OMA.Aux104179.key A hA
  have hAA : A * A = A.trace • A := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag, h, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [Matrix.rank_zero] at hA
    exact zero_ne_one hA
  rw [hAA]
  constructor
  · intro h1
    by_contra hne
    apply hA0
    have h3 : (A.trace - 1) • A = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · exact absurd (sub_eq_zero.mp h4) hne
    · exact h4
  · intro h1
    rw [h1, one_smul]
