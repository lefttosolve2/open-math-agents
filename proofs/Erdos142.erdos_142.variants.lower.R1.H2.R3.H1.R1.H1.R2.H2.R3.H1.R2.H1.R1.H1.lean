import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R1.H1 := by
  intro p hp G B htotal
  by_contra! hsmall
  have hne : (Finset.univ : Finset (Fin 3 → ZMod p)).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  apply (not_lt_of_ge htotal)
  calc
    (∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, G x h) =
        ∑ h : Fin 3 → ZMod p, ∑ x : ZMod p, G x h := Finset.sum_comm
    _ < ∑ _h : Fin 3 → ZMod p, B * (p : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne (fun h _ => hsmall h)
    _ = B * (p : ℝ) ^ 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      ring
