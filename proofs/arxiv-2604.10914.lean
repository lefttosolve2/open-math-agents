import OMAStatements.S_arxiv_2604_10914
import Mathlib

open scoped MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_10914.main := by
  intro d hd h8
  set k := d / 2 with hk
  have hk3 : 3 ≤ k := by omega
  have hke : Even k := ⟨d / 4, by omega⟩
  have h1 := ModularForm.rank_eq_one_add_rank_cuspForm hk3 hke
  have h2 := ModularForm.dimension_level_one k hke
  have h12 : ¬ k ≡ 2 [MOD 12] := by
    unfold Nat.ModEq; omega
  rw [if_neg h12] at h2
  rw [h2] at h1
  have hlt : Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) < Cardinal.aleph0 := by
    have : Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) ≤ ((k / 12 + 1 : ℕ) : Cardinal) := by
      rw [h1]; exact le_add_self
    exact lt_of_le_of_lt this Cardinal.natCast_lt_aleph0
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
  rw [hm] at h1 ⊢
  have : m = k / 12 := by
    have h1' : ((1 + m : ℕ) : Cardinal) = ((k / 12 + 1 : ℕ) : Cardinal) := by
      rw [Nat.cast_add, Nat.cast_one]; exact h1.symm
    have := Nat.cast_injective h1'
    omega
  subst this
  rw [show (1 : Cardinal) = ((1 : ℕ) : Cardinal) by simp, Nat.cast_le]
  omega
