import InfoTheory.Bridge.ChannelCoding

/-! Finite entropy identities for the reset/erasure channel. All logarithms are in bits.
The slice formulae allow zero total mass. The reference laws in the divergence formulae
need only dominate the support of the first law. -/

namespace InfoTheory.Solutions.FSC

open scoped BigOperators

variable {V A B : Type*} [Fintype V] [Fintype A] [Fintype B]

/-- Entropy contributions of a row with mass `w` and conditional law `P`. -/
theorem entropy_slice_mul (w : ℝ) (hw : 0 ≤ w) (P : ProbDist V) :
    ∑ v, negPLogP (w * P.pmf v) = negPLogP w + w * shannonEntropy P := by
  unfold shannonEntropy
  simp_rw [Bridge.negPLogP_mul hw (P.nonneg _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, P.sum_one, one_mul, add_comm]

/-- Among unnormalized nonnegative rows with prescribed sum, the uniform row
maximizes the sum of their entropy contributions. -/
theorem entropy_slice_le [Nonempty V] (q : V → ℝ) (hq : ∀ v, 0 ≤ q v) :
    ∑ v, negPLogP (q v) ≤ negPLogP (∑ v, q v) + (∑ v, q v) * log2 (Fintype.card V) := by
  let w := ∑ v, q v
  have hw : 0 ≤ w := Finset.sum_nonneg fun v _ => hq v
  change _ ≤ negPLogP w + w * _
  rcases hw.eq_or_lt with hw0 | hpos
  · have hz (v : V) : q v = 0 :=
      le_antisymm ((Finset.single_le_sum (f := q) (fun i _ => hq i) (Finset.mem_univ v)).trans
        (le_of_eq hw0.symm)) (hq v)
    simp [hz, ← hw0, Bridge.negPLogP_zero]
  · let P : ProbDist V := {
      pmf := fun v => q v / w
      nonneg := fun v => div_nonneg (hq v) hw
      sum_one := by rw [← Finset.sum_div]; exact div_self hpos.ne' }
    have hfactor (v : V) : w * P.pmf v = q v := by
      change w * (q v / w) = q v
      field_simp [hpos.ne']
    calc
      ∑ v, negPLogP (q v) = ∑ v, negPLogP (w * P.pmf v) := by simp_rw [hfactor]
      _ = negPLogP w + w * shannonEntropy P := entropy_slice_mul w hw P
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
        (Bridge.shannonEntropy_le_log2_card P) hw) _

/-- A uniform row attains the slice entropy bound even when its total mass is zero. -/
theorem entropy_slice_uniform [Nonempty V] (w : ℝ) (hw : 0 ≤ w) :
    ∑ _v : V, negPLogP (w / (Fintype.card V : ℝ)) =
      negPLogP w + w * log2 (Fintype.card V) := by
  have h := entropy_slice_mul w hw (ProbDist.uniform : ProbDist V)
  rw [Known.shannonEntropy_uniform] at h
  simpa only [ProbDist.uniform, mul_one_div] using h

/-- Excess cross entropy is the catalogue's (support-qualified) KL divergence. -/
theorem klDivergence_eq_crossEntropy_sub (P Q : ProbDist V) (hac : AbsCont P Q) :
    klDivergence P Q = (∑ v, P.pmf v * (-log2 (Q.pmf v))) - shannonEntropy P := by
  unfold klDivergence shannonEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hp : P.pmf v ≤ 0
  · have hp0 := le_antisymm hp (P.nonneg v)
    simp [hp0, Bridge.negPLogP_zero]
  · have hp' := lt_of_not_ge hp
    have hq : 0 < Q.pmf v := lt_of_le_of_ne (Q.nonneg v)
      (fun h => hp'.ne' (hac v h.symm))
    simp only [negPLogP, ite_eq_right_iff.mpr (fun h => (hp h).elim),
      Bridge.log2_div_pos hp' hq]
    ring

theorem shannonEntropy_le_crossEntropy (P Q : ProbDist V) (hac : AbsCont P Q) :
    shannonEntropy P ≤ ∑ v, P.pmf v * (-log2 (Q.pmf v)) := by
  exact sub_nonneg.mp ((klDivergence_eq_crossEntropy_sub P Q hac) ▸
    (Bridge.klDivergence_nonneg P Q hac))

theorem shannonEntropy_eq_crossEntropy_iff (P Q : ProbDist V) (hac : AbsCont P Q) :
    shannonEntropy P = ∑ v, P.pmf v * (-log2 (Q.pmf v)) ↔ P = Q := by
  rw [← Bridge.klDivergence_eq_zero_iff P Q hac,
    klDivergence_eq_crossEntropy_sub P Q hac, sub_eq_zero, eq_comm]

theorem shannonEntropy_lt_crossEntropy (P Q : ProbDist V) (hac : AbsCont P Q) (h : P ≠ Q) :
    shannonEntropy P < ∑ v, P.pmf v * (-log2 (Q.pmf v)) :=
  lt_of_le_of_ne (shannonEntropy_le_crossEntropy P Q hac)
    (fun heq => h ((shannonEntropy_eq_crossEntropy_iff P Q hac).mp heq))

/-- Law of a prefix and a conditioned next block. -/
def jointLaw (P : ProbDist A) (K : A → ProbDist B) : ProbDist (A × B) where
  pmf ab := P.pmf ab.1 * (K ab.1).pmf ab.2
  nonneg ab := mul_nonneg (P.nonneg _) ((K _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (K _).sum_one, mul_one, P.sum_one]

theorem shannonEntropy_jointLaw (P : ProbDist A) (K : A → ProbDist B) :
    shannonEntropy (jointLaw P K) =
      shannonEntropy P + ∑ a, P.pmf a * shannonEntropy (K a) := by
  change (∑ ab : A × B, negPLogP (P.pmf ab.1 * (K ab.1).pmf ab.2)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [entropy_slice_mul _ (P.nonneg _) _, Finset.sum_add_distrib]
  rfl

/-- KL chain rule. Conditional rows after a zero-probability prefix may be arbitrary. -/
theorem klDivergence_jointLaw (P Q : ProbDist A) (K L : A → ProbDist B)
    (hPQ : AbsCont P Q) (hKL : ∀ a, P.pmf a ≠ 0 → AbsCont (K a) (L a)) :
    klDivergence (jointLaw P K) (jointLaw Q L) =
      klDivergence P Q + ∑ a, P.pmf a * klDivergence (K a) (L a) := by
  have hac : AbsCont (jointLaw P K) (jointLaw Q L) := by
    intro ⟨a, b⟩ h
    change Q.pmf a * (L a).pmf b = 0 at h
    change P.pmf a * (K a).pmf b = 0
    by_cases ha : P.pmf a = 0
    · simp [ha]
    · rcases mul_eq_zero.mp h with hq | hl
      · exact (ha (hPQ a hq)).elim
      · rw [hKL a ha b hl, mul_zero]
  have hlog (a : A) (b : B) :
      P.pmf a * (K a).pmf b * (-log2 (Q.pmf a * (L a).pmf b)) =
        (K a).pmf b * (P.pmf a * (-log2 (Q.pmf a))) +
        P.pmf a * ((K a).pmf b * (-log2 ((L a).pmf b))) := by
    by_cases ha : P.pmf a = 0
    · simp [ha]
    by_cases hb : (K a).pmf b = 0
    · simp [hb]
    have hq : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg _) (fun h => ha (hPQ a h.symm))
    have hl : 0 < (L a).pmf b := lt_of_le_of_ne ((L a).nonneg _)
      (fun h => hb (hKL a ha b h.symm))
    rw [Bridge.log2_mul_pos hq hl]
    ring
  have hs (a : A) :
      ∑ b, P.pmf a * (K a).pmf b * (-log2 (Q.pmf a * (L a).pmf b)) =
        P.pmf a * (-log2 (Q.pmf a)) +
        P.pmf a * ∑ b, (K a).pmf b * (-log2 ((L a).pmf b)) := by
    simp_rw [hlog a]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (K a).sum_one, one_mul]
  have hrow (a : A) :
      P.pmf a * klDivergence (K a) (L a) =
        P.pmf a * (∑ b, (K a).pmf b * (-log2 ((L a).pmf b))) -
        P.pmf a * shannonEntropy (K a) := by
    by_cases ha : P.pmf a = 0
    · simp [ha]
    · rw [klDivergence_eq_crossEntropy_sub _ _ (hKL a ha), mul_sub]
  rw [klDivergence_eq_crossEntropy_sub _ _ hac, shannonEntropy_jointLaw,
    klDivergence_eq_crossEntropy_sub _ _ hPQ]
  simp only [jointLaw, Fintype.sum_prod_type, hrow, hs, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

end InfoTheory.Solutions.FSC
