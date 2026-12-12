import OMAStatements.S_mo_365264
import Mathlib

-- Proof of mo-365264
-- Credit: @shingokmg
-- Method: in (u v) i j = ∑ k, u i k * v k j only indices i ≤ k ≤ j contribute; hence the product
-- is upper unitriangular, and the (i, i+1) entry is u i i * v i (i+1) + u i (i+1) * v (i+1) (i+1).

namespace OMA.P_mo_365264

open OMA.S_mo_365264

theorem mul_apply_eq {R : Type} [CommRing R] {n : ℕ}
    (u v : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hu : IsUnitriangular u)
    (hv : IsUnitriangular v) (i j : Fin (n + 1)) :
    (u * v) i j = ∑ k ∈ Finset.univ.filter (fun k => i ≤ k ∧ k ≤ j), u i k * v k j := by
  rw [Matrix.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rfl
  · rcases not_and_or.1 h with h | h
    · rw [hu.2 i k (lt_of_not_ge h), zero_mul]
    · rw [hv.2 k j (lt_of_not_ge h), mul_zero]

theorem main_aux :
    ∀ (R : Type) [CommRing R] (n : ℕ) (u v : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
      IsUnitriangular u → IsUnitriangular v →
      IsUnitriangular (u * v) ∧ superdiagSum (u * v) = superdiagSum u + superdiagSum v := by
  intro R _ n u v hu hv
  refine ⟨⟨fun i => ?_, fun i j hji => ?_⟩, ?_⟩
  · rw [mul_apply_eq u v hu hv]
    have : Finset.univ.filter (fun k : Fin (n + 1) => i ≤ k ∧ k ≤ i) = {i} := by
      ext k; simp [le_antisymm_iff, and_comm]
    rw [this, Finset.sum_singleton, hu.1, hv.1, mul_one]
  · rw [mul_apply_eq u v hu hv]
    have : Finset.univ.filter (fun k : Fin (n + 1) => i ≤ k ∧ k ≤ j) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, not_le]
      intro hik; exact lt_of_lt_of_le hji hik
    rw [this, Finset.sum_empty]
  · unfold superdiagSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq u v hu hv]
    have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ (i := i)
    have : Finset.univ.filter (fun k : Fin (n + 1) => i.castSucc ≤ k ∧ k ≤ i.succ) =
        {i.castSucc, i.succ} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with h | h
        · exact Or.inl h.symm
        · right
          apply le_antisymm h2
          rw [Fin.lt_def] at h
          rw [Fin.le_def]
          simp only [Fin.val_castSucc] at h
          simp only [Fin.val_succ]
          omega
      · rintro (rfl | rfl)
        · exact ⟨le_rfl, hlt.le⟩
        · exact ⟨hlt.le, le_rfl⟩
    rw [this, Finset.sum_pair hlt.ne, hu.1, hv.1, one_mul, mul_one, add_comm]

end OMA.P_mo_365264

theorem OMA.solution : type_of% @OMA.S_mo_365264.main := OMA.P_mo_365264.main_aux
