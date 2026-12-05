import OMAStatements.S_mo_320658
import Mathlib

namespace OMA.P320658
open OMA.S_mo_320658

variable {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ)

lemma t_one : IsType blk (1 : Matrix (Fin n) (Fin n) K) := by
  refine ⟨fun i j h => ?_, fun i j _ => by simp⟩
  by_cases hij : i = j
  · subst hij; exact ⟨rfl, le_rfl⟩
  · simp [Matrix.one_apply_ne hij] at h

lemma t_add {M N : Matrix (Fin n) (Fin n) K} (hM : IsType blk M) (hN : IsType blk N) :
    IsType blk (M + N) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · by_cases hm : M i j = 0
    · have : N i j ≠ 0 := by simpa [Matrix.add_apply, hm] using h
      exact hN.1 i j this
    · exact hM.1 i j hm
  · simp [Matrix.add_apply, hM.2 i j h, hN.2 i j h]

lemma t_smul (a : K) {M : Matrix (Fin n) (Fin n) K} (hM : IsType blk M) :
    IsType blk (a • M) := by
  refine ⟨fun i j h => hM.1 i j ?_, fun i j h => ?_⟩
  · intro h'; apply h; simp [h']
  · simp [hM.2 i j h]

lemma t_mul {M N : Matrix (Fin n) (Fin n) K} (hM : IsType blk M) (hN : IsType blk N) :
    IsType blk (M * N) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · rw [Matrix.mul_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hm : M i k ≠ 0 := fun h0 => hk (by simp [h0])
    have hn : N k j ≠ 0 := fun h0 => hk (by simp [h0])
    obtain ⟨b1, l1⟩ := hM.1 i k hm
    obtain ⟨b2, l2⟩ := hN.1 k j hn
    exact ⟨b1.trans b2, l1.trans l2⟩
  · have hd : ∀ z, (M * N) z z = M z z * N z z := by
      intro z
      rw [Matrix.mul_apply, Finset.sum_eq_single z]
      · intro k _ hkz
        by_cases hm : M z k = 0
        · simp [hm]
        · by_cases hn : N k z = 0
          · simp [hn]
          · exact absurd (le_antisymm (hN.1 k z hn).2 (hM.1 z k hm).2) hkz
      · intro h; exact absurd (Finset.mem_univ z) h
    rw [hd, hd, hM.2 i j h, hN.2 i j h]

end OMA.P320658

theorem OMA.solution : type_of% @OMA.S_mo_320658.main := by
  intro K _ n blk _ M hM p
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact OMA.P320658.t_smul blk a (OMA.P320658.t_one blk)
  | add p q hp hq =>
    rw [map_add]
    exact OMA.P320658.t_add blk hp hq
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact OMA.P320658.t_mul blk ih hM
