import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H2_R1

open EllipticCurveRank

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro P _ H
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun a : ℕ ↦ ((a / 4 : ℕ) : ℤ)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hi, hm, hs, _, hp⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha₁, haH⟩ := Finset.mem_Icc.mp hi
    refine ⟨⟨?_, ?_⟩, Int.squarefree_natCast.mpr hs, hp⟩
    · omega
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast (Nat.div_le_self a 4).trans haH
  · intro a ha b hb he
    have h₁ := (Finset.mem_filter.mp ha).2.1
    have h₂ := (Finset.mem_filter.mp hb).2.1
    change ((a / 4 : ℕ) : ℤ) = ((b / 4 : ℕ) : ℤ) at he
    have h : a / 4 = b / 4 := by exact_mod_cast he
    omega
  · exact (Set.finite_Icc (-(H : ℤ)) H).subset fun _ h ↦ abs_le.mp h.1.2