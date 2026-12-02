import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H1 := by
  classical
  intro p q hp g hg hfree
  haveI : Fact p.Prime := hp
  have hqpos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (hg 0)
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by omega
    subst hq1
    apply hfree
    refine ⟨0, 1, one_ne_zero, fun i _ => ?_⟩
    have h1 := hg (0 + (i : ZMod p) * 1)
    have h2 := hg 0
    omega
  refine ⟨hq2, ?_⟩
  by_contra hno
  push_neg at hno
  have hsum_card :
      ∑ s ∈ Finset.range q, (Finset.univ.filter (fun x : ZMod p => g x = s)).card = p := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod p)))
      (t := Finset.range q) (f := g) (fun x _ => Finset.mem_range.mpr (hg x))
    rw [Finset.card_univ, ZMod.card] at hfib
    exact hfib.symm
  have hlt :
      ∑ s ∈ Finset.range q, q * (Finset.univ.filter (fun x : ZMod p => g x = s)).card <
        ∑ _s ∈ Finset.range q, p := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hqpos.ne') ?_
    intro s hs
    exact hno s (Finset.mem_range.mp hs)
  rw [← Finset.mul_sum, hsum_card, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
  exact (lt_irrefl _) hlt
