import OMAReductions.R_oeis_a179240_R1
import Mathlib

namespace A179240Pos

open OMA.S_oeis_a179240

private theorem row_pos (m x : ℕ) (hx : x ∈ fareyRow m) : 1 ≤ x := by
  unfold fareyRow at hx
  rw [List.mem_map] at hx
  obtain ⟨q, -, rfl⟩ := hx
  exact q.den_pos

private theorem row_len (m : ℕ) (hm : 1 ≤ m) : 1 ≤ (fareyRow m).length := by
  unfold fareyRow
  rw [List.length_map, Finset.length_sort]
  apply Finset.card_pos.2
  refine ⟨((0 : ℕ) : ℚ) / ((1 : ℕ) : ℚ), ?_⟩
  rw [Finset.mem_image]
  refine ⟨(0, 1), ?_, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

end A179240Pos

open A179240Pos OMA.S_oeis_a179240 in
theorem OMA.solution : OMA.R_oeis_a179240_R1.H2 := by
  unfold OMA.R_oeis_a179240_R1.H2
  intro n
  unfold A006843
  rw [Nat.add_sub_cancel]
  set L := (List.range (n + 1 + 1)).flatMap (fun m => fareyRow (m + 1)) with hL
  have hlen : n < L.length := by
    rw [hL, List.length_flatMap]
    have h1 : ((List.range (n + 1 + 1)).map (fun m => (fareyRow (m + 1)).length)).length ≤
        ((List.range (n + 1 + 1)).map (fun m => (fareyRow (m + 1)).length)).sum := by
      apply List.length_le_sum_of_one_le
      intro i hi
      rw [List.mem_map] at hi
      obtain ⟨m, -, rfl⟩ := hi
      exact row_len (m + 1) (by omega)
    rw [List.length_map, List.length_range] at h1
    omega
  rw [List.getD_eq_getElem _ _ hlen]
  have hmem : L[n] ∈ L := List.getElem_mem hlen
  obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 hmem
  exact row_pos (m + 1) _ hm
