import InfoTheory.Solutions.ZeroErrorFeedbackVariableLengthSupport.Scheme

open scoped BigOperators

namespace InfoTheory.Solutions.ZeroErrorFeedbackVariableLength.Scheme

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] (G : Scheme α β)
variable {M : ℕ} {m : Fin M} {s : State M}

private def dataWeight (m : Fin M) (z : (Fin M → α) × β) : ℝ :=
  (columnLaw (Fin M) G.P).pmf z.1 * G.W.trans (G.letter (some z.1) m) z.2

private theorem dataWeight_sum (m : Fin M) :
    (∑ z : (Fin M → α) × β, G.dataWeight m z) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [dataWeight, ← Finset.mul_sum, G.W.sum_one, mul_one, (columnLaw (Fin M) G.P).sum_one]

private theorem mean_info (m : Fin M) :
    (∑ z : (Fin M → α) × β, G.dataWeight m z *
      logIncrement G.W G.P (G.letter (some z.1) m) z.2) = G.W.capacity := by
  rw [Fintype.sum_prod_type]
  simp only [dataWeight, mul_assoc, ← Finset.mul_sum]
  exact (mean_log_increment G.W G.P G.defaultLetter m).trans G.optimal

private theorem data_budget_step (hs : G.IsValid m s) :
    (∑ z : (Fin M → α) × β, G.dataWeight m z *
      G.dataBudget m (G.onData (some z.1) s z.2)) = G.dataBudget m s - 1 := by
  classical
  calc
    _ = ∑ z : (Fin M → α) × β,
        (G.dataWeight m z * G.dataBudget m s -
        (G.dataWeight m z * logIncrement G.W G.P (G.letter (some z.1) m) z.2) /
          G.W.capacity) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : 0 < G.W.trans (G.letter (some z.1) m) z.2
      · have hratio := G.ratio_pos (G.letter_pos (some z.1) m) hz
        simp only [dataBudget, onData, log2_mul_of_pos hs.2.1 hratio]
        change G.dataWeight m z *
            ((log2 (M : ℝ) + G.B -
              (log2 (s.score m) + logIncrement G.W G.P (G.letter (some z.1) m) z.2)) /
              G.W.capacity) = _
        ring
      · have hz0 := le_antisymm (le_of_not_gt hz) (G.W.nonneg (G.letter (some z.1) m) z.2)
        simp [dataWeight, hz0]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, G.dataWeight_sum,
        G.mean_info, div_self G.C_pos.ne', one_mul]

private theorem mean_false_score (m j : Fin M) (hj : j ≠ m) :
    (∑ z : (Fin M → α) × β, G.dataWeight m z * G.ratio (G.letter (some z.1) j) z.2) ≤ 1 := by
  rw [Fintype.sum_prod_type]
  simp only [dataWeight, mul_assoc, ← Finset.mul_sum]
  exact mean_false_ratio_le G.W G.P G.defaultLetter m j (Ne.symm hj)

private theorem false_budget_step (hs : G.IsValid m s) :
    (∑ z : (Fin M → α) × β, G.dataWeight m z *
      G.falseBudget m (G.onData (some z.1) s z.2)) ≤ G.falseBudget m s := by
  have hcoef : 0 ≤ G.reserve / (M : ℝ) :=
    div_nonneg (by linarith [G.two_le_reserve]) (Nat.cast_nonneg _)
  let scale := G.reserve / (M : ℝ)
  let others := Finset.univ.erase m
  let changeScore (j : Fin M) (z : (Fin M → α) × β) :=
    G.dataWeight m z * G.ratio (G.letter (some z.1) j) z.2
  calc
    _ = ∑ z : (Fin M → α) × β, scale * (∑ j ∈ others, s.score j * changeScore j z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      change G.dataWeight m z *
        (scale * ∑ j ∈ others, s.score j * G.ratio (G.letter (some z.1) j) z.2) = _
      simp only [changeScore, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = scale * ∑ j ∈ others, s.score j * (∑ z, changeScore j z) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      simp_rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hcoef
      refine Finset.sum_le_sum fun j hj => ?_
      simpa using mul_le_mul_of_nonneg_left (G.mean_false_score m j (Finset.ne_of_mem_erase hj))
        (hs.1 j)

/-- The true log-score spends one unit of expected time at each data use.
The total false likelihood budget is a supermartingale until a rejection pays
for confirmation. -/
theorem data_potential_step (hs : G.IsValid m s) (ha : s.accepted = none)
    (hp : pick s.score = none) :
    1 + (∑ c : Fin M → α, (columnLaw (Fin M) G.P).pmf c *
      ∑ y : β, G.W.trans (G.letter (some c) m) y *
        G.potential m (G.onData (some c) s y)) ≤ G.potential m s := by
  have hcurrent : G.potential m s = G.base m s := by
    simp [potential, ha, correction, hp]
  have hnext (z : (Fin M → α) × β) :
      G.potential m (G.onData (some z.1) s z.2) = G.base m (G.onData (some z.1) s z.2) := by
    simp [potential, onData, correction]
  rw [hcurrent]
  have hflatten :
      (∑ c : Fin M → α, (columnLaw (Fin M) G.P).pmf c *
        ∑ y : β, G.W.trans (G.letter (some c) m) y *
          G.potential m (G.onData (some c) s y)) =
      ∑ z : (Fin M → α) × β, G.dataWeight m z *
        G.potential m (G.onData (some z.1) s z.2) := by
    rw [Fintype.sum_prod_type]
    simp only [dataWeight, mul_assoc, ← Finset.mul_sum]
  rw [hflatten]
  simp_rw [hnext, base, mul_add, Finset.sum_add_distrib]
  rw [G.data_budget_step hs, ← Finset.sum_mul, G.dataWeight_sum, one_mul]
  linarith [G.false_budget_step hs]

end

end InfoTheory.Solutions.ZeroErrorFeedbackVariableLength.Scheme
