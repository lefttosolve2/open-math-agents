import OMAStatements.S_arxiv_2611_20957
import Mathlib

/-!
# arxiv-2611.20957: exactness of a fixed-size clique formulation

AI-assisted (Claude). Credit @timlantin.

Source: https://arxiv.org/abs/2611.20957, Proposition 2.1
(Aida Abiad, Julian Golak, Arne Schulz).

Proof sketch. The selected neighbours of `i` lie in `C.erase i` (the graph is loopless).
* (→) If `C = ∅` then `q * z = 0`, so `z = 0`. Otherwise pick `i ∈ C`: then
  `q - 1 ≤ |C.erase i| = |C| - 1`, so `q ≤ |C|`, while `|C| = q z ≤ q`. Hence `|C| = q`,
  `z = 1`, and for every `a ∈ C` the selected neighbours of `a` are all of `C.erase a`
  (a subset of the same cardinality), which is the clique property.
* (←) Direct: in a clique every other selected vertex is a neighbour.
-/

open OMA.S_arxiv_2611_20957 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_20957.main := by
  classical
  intro V _ G C q z hq
  have hmem : ∀ i x, x ∈ selectedNeighbors G C i ↔ x ∈ C ∧ G.Adj i x := by
    intro i x
    unfold selectedNeighbors
    simp [Finset.mem_filter]
  have hsub : ∀ i, selectedNeighbors G C i ⊆ C.erase i := by
    intro i x hx
    rw [hmem] at hx
    rw [Finset.mem_erase]
    exact ⟨(G.ne_of_adj hx.2).symm, hx.1⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · rintro ⟨h0, h1, hc, hn⟩
    rcases C.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · left
      refine ⟨he, ?_⟩
      have h : (q : ℝ) * z = 0 := by rw [← hc, he]; simp
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hq'.ne'
      · exact h
    · right
      have hcard : (C.erase i).card = C.card - 1 := Finset.card_erase_of_mem hi
      have hpos : 0 < C.card := Finset.card_pos.mpr ⟨i, hi⟩
      have h2 := Finset.card_le_card (hsub i)
      have h3 := hn i hi
      have hge : q ≤ C.card := by omega
      have hle : (C.card : ℝ) ≤ q := by rw [hc]; nlinarith
      have hle' : C.card ≤ q := by exact_mod_cast hle
      have heq : C.card = q := le_antisymm hle' hge
      have hz : z = 1 := by
        have h : (q : ℝ) * z = q := by rw [← hc, heq]
        exact mul_left_cancel₀ hq'.ne' (h.trans (mul_one _).symm)
      refine ⟨heq, hz, ?_⟩
      intro a ha b hb hab
      have ha' : a ∈ C := ha
      have hb' : b ∈ C := hb
      have hE : selectedNeighbors G C a = C.erase a :=
        Finset.eq_of_subset_of_card_le (hsub a) (by
          rw [Finset.card_erase_of_mem ha']
          have := hn a ha'
          omega)
      have hba : b ∈ C.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb'⟩
      rw [← hE, hmem] at hba
      exact hba.2
  · rintro (⟨he, hz⟩ | ⟨hc, hz, hcl⟩)
    · subst he; subst hz; simp
    · subst hz
      refine ⟨by norm_num, le_refl _, by rw [hc]; simp, ?_⟩
      intro i hi
      have hs : C.erase i ⊆ selectedNeighbors G C i := by
        intro x hx
        rw [Finset.mem_erase] at hx
        rw [hmem]
        exact ⟨hx.2, hcl (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hx.2) (Ne.symm hx.1)⟩
      have h := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem hi, hc] at h
      exact h
