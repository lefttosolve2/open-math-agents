import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H1 := by
  intro p q _ g hg hfree
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 0 ∨ q = 1 := by omega
    rcases hq1 with rfl | rfl
    · exact Nat.not_lt_zero _ (hg 0)
    · apply hfree
      refine ⟨0, 1, one_ne_zero, ?_⟩
      intro i _
      have h1 := hg (0 + (i : ZMod p) * 1)
      have h2 := hg 0
      omega
  refine ⟨hq2, ?_⟩
  have hsum : ∑ s ∈ Finset.range q, (Finset.univ.filter (fun x : ZMod p => g x = s)).card = p := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := g) (s := (Finset.univ : Finset (ZMod p)))
      (t := Finset.range q) (fun x _ => Finset.mem_range.mpr (hg x))
    rw [Finset.card_univ, ZMod.card] at hpart
    exact hpart.symm
  by_contra hno
  push_neg at hno
  have hlt_sum :
      q * (∑ s ∈ Finset.range q, (Finset.univ.filter (fun x : ZMod p => g x = s)).card) <
        ∑ _s ∈ Finset.range q, p := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun s hs =>
      hno s (Finset.mem_range.mp hs)
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt_sum
  omega
