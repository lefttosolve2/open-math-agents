import OMAReductions.R_Erdos782_erdos_782_parts_i_R1
import Mathlib

namespace OMA.Aux_Erdos782_erdos_782_parts_i_R1_H1

lemma sq_split (a b : ℕ) (h : b < a) : a ^ 2 = b ^ 2 + (a - b) * (a + b) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [Nat.add_sub_cancel_left]
  ring

end OMA.Aux_Erdos782_erdos_782_parts_i_R1_H1

open OMA.Aux_Erdos782_erdos_782_parts_i_R1_H1 in
theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_i_R1.H1 := by
  rintro ⟨C, hC, h⟩
  refine ⟨C, hC, fun k => ?_⟩
  by_cases hk : 2 ≤ k
  · obtain ⟨r, hr, hgap⟩ := h k hk
    let x : ℕ → ℕ := fun i => if hi : i < k then (r ⟨i, hi⟩) ^ 2 else 0
    let P : ℕ → ℕ := fun i =>
      if hi : i + 1 < k then
        (r ⟨i + 1, hi⟩ - r ⟨i, by omega⟩) * (r ⟨i + 1, hi⟩ + r ⟨i, by omega⟩)
      else 0
    have hx : ∀ i, i + 1 < k → x (i + 1) = x i + P i ∧ 0 < P i := by
      intro i hi
      have hlt : r ⟨i, by omega⟩ < r ⟨i + 1, hi⟩ := hr _ _ (by simp [Fin.lt_def])
      have hi' : i < k := by omega
      simp only [x, P, dif_pos hi, dif_pos hi']
      refine ⟨sq_split _ _ hlt, ?_⟩
      exact Nat.mul_pos (Nat.sub_pos_of_lt hlt) (by omega)
    have hP : ∀ i j, i + 1 < k → j + 1 < k → P i ≤ P j + C := by
      intro i j hi hj
      simp only [P, dif_pos hi, dif_pos hj]
      exact hgap i j hi hj
    obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image (Finset.range (k - 1)) P
      ⟨0, by simp; omega⟩
    have hj0' : j0 + 1 < k := by
      have := Finset.mem_range.mp hj0
      omega
    refine ⟨x, P j0, (hx j0 hj0').2, ?_, ?_⟩
    · intro i hi
      simp only [x, dif_pos hi]
      exact ⟨r ⟨i, hi⟩, by ring⟩
    · intro i hi
      have h1 := (hx i hi).1
      have h2 := hmin i (Finset.mem_range.mpr (by omega))
      have h3 := hP i j0 hi hj0'
      omega
  · refine ⟨fun _ => 0, 1, by norm_num, ?_, ?_⟩
    · intro i _
      exact ⟨0, by norm_num⟩
    · intro i hi
      omega
