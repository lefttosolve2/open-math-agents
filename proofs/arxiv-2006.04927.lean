import OMAStatements.S_arxiv_2006_04927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04927.main := by
  intro a ha0 ha1
  have h1a : 0 < 1 - a := by linarith
  refine ⟨(1 - a) ^ 2 / 64, 4, by positivity, by norm_num, ?_⟩
  intro g hg
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  classical
  constructor
  · set t : ℝ := (1 - a) * (g:ℝ) with ht
    have htpos : 0 < t := by positivity
    have htg : t ≤ g := by nlinarith
    set m := ⌊t / 4⌋₊ with hm
    have hmt : (m:ℝ) ≤ t / 4 := Nat.floor_le (by positivity)
    have hmt2 : t / 4 < (m:ℝ) + 1 := Nat.lt_floor_add_one _
    have hmg : m ≤ g := by
      have : (m:ℝ) ≤ g := by linarith
      exact_mod_cast this
    have hone : 1 ≤ OMA.S_arxiv_2006_04927.latticeCount a g := by
      unfold OMA.S_arxiv_2006_04927.latticeCount
      apply Finset.one_le_card.mpr
      refine ⟨(g, 0), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      push_cast
      linarith
    have hsq : m ^ 2 ≤ OMA.S_arxiv_2006_04927.latticeCount a g := by
      unfold OMA.S_arxiv_2006_04927.latticeCount
      have hc : (Finset.range m ×ˢ Finset.range m).card = m ^ 2 := by simp [sq]
      rw [← hc]
      apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (g - p.1, p.2))
      · intro p hp
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
        obtain ⟨hp1, hp2⟩ := hp
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hi : p.1 ≤ g := by omega
        rw [Nat.cast_sub hi]
        have h1 : (p.1:ℝ) < m := by exact_mod_cast hp1
        have h2 : (p.2:ℝ) < m := by exact_mod_cast hp2
        have h3 : (p.1:ℝ) ≥ 0 := by positivity
        linarith
      · intro p hp q hq hpq
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
        simp only [Prod.mk.injEq] at hpq
        ext <;> omega
    have hone' : (1:ℝ) ≤ OMA.S_arxiv_2006_04927.latticeCount a g := by exact_mod_cast hone
    have hsq' : (m:ℝ) ^ 2 ≤ OMA.S_arxiv_2006_04927.latticeCount a g := by exact_mod_cast hsq
    have hcg : (1 - a) ^ 2 / 64 * (g:ℝ) ^ 2 = t ^ 2 / 64 := by rw [ht]; ring
    rw [hcg]
    by_cases h4 : t < 4
    · nlinarith
    · push Not at h4
      have hm0 : (0:ℝ) < m := by linarith
      have hm0' : 0 < m := by exact_mod_cast hm0
      have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm0'
      have hm8 : t / 8 ≤ (m:ℝ) := by
        by_cases h8 : t < 8
        · linarith
        · linarith
      nlinarith
  · unfold OMA.S_arxiv_2006_04927.latticeCount
    have hle := Finset.card_filter_le (Finset.range (g + 1) ×ˢ Finset.range (g + 1))
      (fun p : ℕ × ℕ => 2 * (p.2 : ℝ) < (p.1 : ℝ) - a * g)
    rw [Finset.card_product, Finset.card_range] at hle
    have : ((Finset.filter (fun p : ℕ × ℕ => 2 * (p.2 : ℝ) < (p.1 : ℝ) - a * g)
        (Finset.range (g + 1) ×ˢ Finset.range (g + 1))).card : ℝ) ≤ ((g + 1) * (g + 1) : ℕ) := by
      exact_mod_cast hle
    push_cast at this
    nlinarith
