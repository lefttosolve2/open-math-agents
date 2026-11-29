import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1

namespace OMA.S142win

theorem count (x y K M : ℕ) (hx : 1 ≤ x) (hxK : x ≤ K) (hy : 1 ≤ y) :
    ((Finset.Icc 1 (K+M)).filter
        (fun t => (x ≤ t ∧ t < x+M) ∧ (y ≤ t ∧ t < y+M))).card =
      min x y + M - max x y := by
  have e : (Finset.Icc 1 (K+M)).filter
        (fun t => (x ≤ t ∧ t < x+M) ∧ (y ≤ t ∧ t < y+M)) =
      Finset.Ico (max x y) (min x y + M) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e, Nat.card_Ico]

theorem sq_card (T : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (T.filter P).card ^ 2 = ∑ x ∈ T, ∑ y ∈ T, if P x ∧ P y then 1 else 0 := by
  rw [sq, Finset.card_filter, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : P x <;> by_cases hy : P y <;> simp [hx, hy]

end OMA.S142win

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1.H1 := by
  intro K M T hT hM
  simp only [OMA.S142win.sq_card]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hx' := Finset.mem_Icc.mp (hT hx)
  have hy' := Finset.mem_Icc.mp (hT hy)
  rw [← OMA.S142win.count x y K M hx'.1 hx'.2 hy'.1, Finset.card_filter]
