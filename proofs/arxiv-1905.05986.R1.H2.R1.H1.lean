import OMAReductions.R_arxiv_1905_05986_R1_H2_R1

/-!
# The high-degree clique in a closed graph with one temporary vertex

Credit: @tyagishubham177

Choose a maximum degree b among endpoints of offending nonedges.
Its ordinary nonneighbors have degree at most min b (m-b).
If b itself is at most half the order parameter, count it too.
-/

open Finset

theorem OMA.solution : OMA.R_arxiv_1905_05986_R1_H2_R1.H1 := by
  classical
  intro m s d a F hm budget bound cond x hx y hy
  by_contra! high
  let Q := univ.filter fun z : Fin m => 3 ≤ d z ∧ ∃ u ∈ F z, 3 ≤ d u
  have startQ : x ∈ Q := mem_filter.mpr ⟨mem_univ _, hx, y, hy, high⟩
  obtain ⟨z, hQ, largest⟩ := exists_max_image Q d ⟨_, startQ⟩
  obtain ⟨hz, u, hu, hu'⟩ := (mem_filter.mp hQ).2
  obtain ⟨noLoop, many, edge⟩ := cond z
  have sumZY := (edge u hu).2
  let h := min (d z) (m - d z)
  let t := m - 2*s - h
  have h3 : 3 ≤ h := by dsimp [h]; omega
  have half : 2*h ≤ m := by dsimp [h]; omega
  have ht : 1 ≤ t := by dsimp [t]; omega
  have total : m = h + t + 2*s := by dsimp [t]; omega
  have low : ∀ w ∈ F z, d w ≤ h := by
    intro w hw
    obtain ⟨rev, add⟩ := edge w hw
    have dz : d w ≤ d z := by
      by_cases hd : 3 ≤ d w
      · exact largest w (mem_filter.mpr ⟨mem_univ _, hd, z, rev, hz⟩)
      · omega
    dsimp [h]
    omega
  have count : ∀ U : Finset (Fin m), (∀ w ∈ U, d w ≤ h) →
      U.card * t + 2*s + 2 ≤ m := by
    intro U small
    have sumLower : (∑ _w ∈ U, t) ≤ ∑ w ∈ U, a w := by
      apply sum_le_sum
      intro w hw
      have b := bound w
      have c := small w hw
      omega
    have sub : (∑ w ∈ U, a w) ≤ ∑ w, a w :=
      sum_le_sum_of_subset (subset_univ U)
    rw [sum_const, smul_eq_mul] at sumLower
    omega
  by_cases firstHalf : 2*d z ≤ m
  · have heq : h = d z := by dsimp [h]; omega
    have step := count (insert z (F z)) (by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact le_of_eq heq.symm
      · exact low w hw)
    rw [card_insert_of_notMem noLoop] at step
    have cards : h ≤ (F z).card + 1 := by omega
    have cmp := Nat.mul_le_mul_right t cards
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le ht
    have prod : h*t = 3 + p + 3*q + p*q := by rw [hp, hq]; ring
    omega
  · have ht2 : 2 ≤ t := by dsimp [t, h]; omega
    have cards : h ≤ (F z).card + 1 := by dsimp [h]; omega
    have cmp := Nat.mul_le_mul_right t cards
    have step := count (F z) low
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le ht2
    have prod : h*t = 6 + 2*p + 3*q + p*q := by rw [hp, hq]; ring
    rw [Nat.add_mul, one_mul] at cmp
    omega
