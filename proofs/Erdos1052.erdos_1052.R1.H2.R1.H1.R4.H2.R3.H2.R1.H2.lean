import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3_H2_R1

-- The first reduction counts the even factors in the unitary divisor sum.
-- https://github.com/lefttosolve2/open-math-agents/blob/a713ec055a6ab19e86c4405caf4024b99e96fcbd/reductions/Erdos1052.erdos_1052.R1.lean#L273-L305
-- The bound is sharp at 90 = 2 * 3^2 * 5.
lemma unitaryPerfect_primeFactor_bound_iff (c : ℕ) :
    (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ padicValNat 2 n + c) ↔
      2 ≤ c := by
  constructor
  · intro h
    have h90 := h 90 Erdos1052.isUnitaryPerfect_90
    have hcard : (90 : ℕ).primeFactors.card = 3 := by decide +kernel
    have hval : padicValNat 2 90 < 2 := by
      rw [← not_le, ← padicValNat_dvd_iff_le (by decide : (90 : ℕ) ≠ 0)]
      decide
    omega
  · intro hc n hn
    exact (OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn).trans
      (Nat.add_le_add_left hc _)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3_H2_R1.H2 := by
  exact (unitaryPerfect_primeFactor_bound_iff 2).mpr le_rfl
