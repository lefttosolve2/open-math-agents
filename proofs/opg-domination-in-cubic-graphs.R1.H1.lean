import OMAReductions.R_opg_domination_in_cubic_graphs_R1

/-!
# Hamiltonian cubic graphs: every third cycle vertex dominates

Given a Hamiltonian cycle `c 0, c 1, ..., c m, c 0`, the vertices `c i` with `i % 3 = 0` form a
dominating set: `c i` with `i % 3 = 1` follows the chosen vertex `c (i - 1)`, and `c i` with
`i % 3 = 2` precedes `c (i + 1)`, whose index is `0 mod 3` (wrapping round to `c 0` at the end).
There are `m / 3 + 1 ≤ (m + 3) / 3` such indices.
-/

open OMA.S_opg_domination_in_cubic_graphs

theorem OMA.solution : OMA.R_opg_domination_in_cubic_graphs_R1.H1 := by
  intro V _ _ G _ _ _ hH
  obtain ⟨m, c, hc_bij, hc_adj⟩ := hH
  let I : Finset (Fin (m + 1)) := Finset.univ.filter (fun i : Fin (m + 1) => i.val % 3 = 0)
  refine ⟨I.image c, ?_, ?_⟩
  · intro v
    obtain ⟨i, rfl⟩ := hc_bij.2 v
    have hcases : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, rfl⟩
    · right
      have hi1 : 1 ≤ i.val := by omega
      have hm : 1 < m + 1 := by have := i.isLt; omega
      let j : Fin (m + 1) := ⟨i.val - 1, by omega⟩
      have hj : j + 1 = i := by
        apply Fin.ext
        rw [Fin.val_add]
        have h1v : ((1 : Fin (m + 1)) : ℕ) = 1 := by
          rw [Fin.val_one']
          exact Nat.mod_eq_of_lt hm
        rw [h1v]
        show (i.val - 1 + 1) % (m + 1) = i.val
        rw [Nat.sub_add_cancel hi1]
        exact Nat.mod_eq_of_lt i.isLt
      refine ⟨c j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, ?_⟩
      · show (i.val - 1) % 3 = 0
        omega
      · have hadj := hc_adj j
        rw [hj] at hadj
        exact hadj.symm
    · right
      refine ⟨c (i + 1), Finset.mem_image.mpr ⟨i + 1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, hc_adj i⟩
      rw [Fin.val_add]
      have hlt := i.isLt
      rcases Nat.lt_or_ge 0 m with hm | hm
      · have h1v : ((1 : Fin (m + 1)) : ℕ) = 1 := by
          rw [Fin.val_one']
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1v]
        by_cases hlast : i.val + 1 < m + 1
        · rw [Nat.mod_eq_of_lt hlast]
          omega
        · have heq : i.val + 1 = m + 1 := by omega
          rw [heq, Nat.mod_self]
      · have hm0 : m = 0 := by omega
        subst hm0
        simp
  · have hcardV : Fintype.card V = m + 1 := by
      rw [← Fintype.card_fin (m + 1)]
      exact (Fintype.card_of_bijective hc_bij).symm
    rw [hcardV]
    have hI : I.card ≤ (Finset.range ((m + 3) / 3)).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin (m + 1) => i.val / 3) ?_ ?_
      · intro i _
        simp only [Finset.coe_range, Set.mem_Iio]
        have := i.isLt
        omega
      · intro a ha b hb hab
        have ha0 : a.val % 3 = 0 := (Finset.mem_filter.mp ha).2
        have hb0 : b.val % 3 = 0 := (Finset.mem_filter.mp hb).2
        have hab' : a.val / 3 = b.val / 3 := hab
        apply Fin.ext
        omega
    rw [Finset.card_range] at hI
    have himg := Finset.card_image_le (s := I) (f := c)
    have h3 : (m + 3) / 3 = (m + 1 + 2) / 3 := by ring_nf
    omega
