import OMAReductions.R_oeis_a179240_R1
import Mathlib

open OMA.S_oeis_a179240 in
theorem OMA.solution : OMA.R_oeis_a179240_R1.H2 := by
  have row_length_pos (m : ℕ) : 0 < (fareyRow (m + 1)).length := by
    unfold fareyRow
    rw [List.length_map, Finset.length_sort, Finset.card_pos]
    refine ⟨(0 : ℚ), Finset.mem_image.mpr ⟨(0, 1), ?_, by norm_num⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  intro n
  let flattened := (List.range (n + 2)).flatMap fun m => fareyRow (m + 1)
  have length_bound : n + 2 ≤ flattened.length := by
    have h := List.length_le_sum_of_one_le
      ((List.range (n + 2)).map fun m => (fareyRow (m + 1)).length) (by
        intro k hk
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hk
        exact row_length_pos m)
    simpa only [flattened, List.length_flatMap, List.length_map, List.length_range] using h
  have hn : n < flattened.length := by omega
  change 1 ≤ flattened.getD n 0
  rw [List.getD_eq_getElem flattened 0 hn]
  obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp (List.getElem_mem hn)
  unfold fareyRow at hm
  obtain ⟨q, _, hq⟩ := List.mem_map.mp hm
  exact hq ▸ q.den_pos
