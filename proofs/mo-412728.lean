import OMAStatements.S_mo_412728
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Proof of MathOverflow 412728 (`OMA.S_mo_412728.main`).
We show that `OMA.S_mo_412728.minimumRows` returns the least cardinality of a row
subset meeting every column of a Boolean matrix, or `none` if no such subset exists. -/

namespace OMA.P_mo_412728

private lemma sum_toNat_pos_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (s : Finset (Fin m)) (j : Fin n) :
    (0 < ∑ i ∈ s, (A i j).toNat) ↔ ∃ i ∈ s, A i j = true := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨i, hi, hne⟩
    refine ⟨i, hi, ?_⟩
    cases h : A i j <;> simp [h] at hne ⊢
  · rintro ⟨i, hi, htrue⟩
    exact ⟨i, hi, by simp [htrue]⟩

end OMA.P_mo_412728

theorem OMA.solution : type_of% @OMA.S_mo_412728.main := by
  intro m n A _ _ _
  unfold OMA.S_mo_412728.minimumRows
  split_ifs with h
  · constructor
    · have hmem : (OMA.S_mo_412728.sizes A).min' h ∈ OMA.S_mo_412728.sizes A :=
        Finset.min'_mem _ h
      generalize (OMA.S_mo_412728.sizes A).min' h = k at hmem ⊢
      rw [OMA.S_mo_412728.sizes, Finset.mem_image] at hmem
      rcases hmem with ⟨s, hs, hcard⟩
      rw [Finset.mem_filter] at hs
      refine ⟨s, hcard, fun j => ?_⟩
      exact (OMA.P_mo_412728.sum_toNat_pos_iff A s j).mpr (hs.2 j)
    · intro s hs
      apply Finset.min'_le
      rw [OMA.S_mo_412728.sizes, Finset.mem_image]
      refine ⟨s, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ s, fun j => (OMA.P_mo_412728.sum_toNat_pos_iff A s j).mp (hs j)⟩
  · rintro ⟨s, hs⟩
    apply h
    refine ⟨s.card, ?_⟩
    rw [OMA.S_mo_412728.sizes, Finset.mem_image]
    refine ⟨s, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ s, fun j => (OMA.P_mo_412728.sum_toNat_pos_iff A s j).mp (hs j)⟩
