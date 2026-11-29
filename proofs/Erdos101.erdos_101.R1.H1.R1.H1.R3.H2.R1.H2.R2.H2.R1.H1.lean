import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R1.H2.R2.H2.R1
-- Credit: @josusanmartin
-- A point outside B is determined by the two distinct lines through pairs of B on which it lies, hence by four points of B.

open EuclideanGeometry

lemma oma_mem_lines {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 S) :
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ affineSpan ℝ {a, b} = L) ∧ ((L : Set ℝ²) ∩ S).ncard = 4 := by
  obtain ⟨⟨a, ha, b, hb, hab, hL⟩, h4⟩ := h
  exact ⟨⟨a, ha, b, hb, hab, hL⟩, h4⟩

lemma oma_line_eq {L : AffineSubspace ℝ ℝ²} {a b p x : ℝ²} (hab : a ≠ b)
    (hL : affineSpan ℝ {a, b} = L) (hp : p ∈ L) (hx : x ∈ L) (hpx : p ≠ x) :
    L = affineSpan ℝ {p, x} := by
  subst hL
  have hcol := collinear_insert_insert_of_mem_affineSpan_pair hp hx
  have h1 := hcol.affineSpan_eq_of_ne (by simp) (by simp) hpx
  have h2 := hcol.affineSpan_eq_of_ne (by simp) (by simp) hab
  exact h2.trans h1.symm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro T B h
  choose! fa ha fb hb fc hc fd hd hab hcd hne hp1 hp2 using h
  have hinj : (T \ B).card ≤ ((B ×ˢ B) ×ˢ (B ×ˢ B)).card := by
    apply Finset.card_le_card_of_injOn (fun p => ((fa p, fb p), (fc p, fd p)))
    · intro p hp
      try simp only [Finset.mem_coe] at hp ⊢
      simp only [Finset.mem_product]
      exact ⟨⟨ha p hp, hb p hp⟩, hc p hp, hd p hp⟩
    · intro p hp q hq heq
      try simp only [Finset.mem_coe] at hp hq
      have hh : ((fa p, fb p), (fc p, fd p)) = ((fa q, fb q), (fc q, fd q)) := heq
      have e1 := (Prod.mk.inj (Prod.mk.inj hh).1).1
      have e2 := (Prod.mk.inj (Prod.mk.inj hh).1).2
      have e3 := (Prod.mk.inj (Prod.mk.inj hh).2).1
      have e4 := (Prod.mk.inj (Prod.mk.inj hh).2).2
      by_contra hpq
      have hq1 := hp1 q hq
      have hq2 := hp2 q hq
      rw [← e1, ← e2] at hq1
      rw [← e3, ← e4] at hq2
      have l1 := oma_line_eq (hab p hp) rfl (hp1 p hp) hq1 hpq
      have l2 := oma_line_eq (hcd p hp) rfl (hp2 p hp) hq2 hpq
      exact hne p hp (l1.trans l2.symm)
  simp only [Finset.card_product] at hinj
  exact hinj.trans (le_of_eq (by ring))
