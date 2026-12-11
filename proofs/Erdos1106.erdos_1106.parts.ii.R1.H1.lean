import OMAReductions.R_Erdos1106_erdos_1106_parts_ii_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b8b2cf95134ba80ad68fb567f97de47e692f89a/proofs/Erdos1106.erdos_1106.parts.ii.R1.H1.lean#L5-L16 (via LTS Wiki)
-- @IgorReszczynski's prime-divisor argument, reduction by @Oceanswave.
theorem OMA.solution : OMA.R_Erdos1106_erdos_1106_parts_ii_R1.H1 := by
  rintro ⟨N, h⟩
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  obtain ⟨S, hs, hS⟩ := h n hn
  apply hs.trans_le (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hprime, i, lo, hi, hd⟩ := hS p hp
  exact Nat.mem_primeFactors.mpr ⟨hprime, hd.trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨lo, hi⟩)),
    by simp [Nat.partitionNumber, Finset.prod_ne_zero_iff]⟩
