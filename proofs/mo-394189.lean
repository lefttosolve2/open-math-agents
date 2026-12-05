import OMAStatements.S_mo_394189
import Mathlib

/-!
Conjunct 1. If a reduction exists, its stationary vector is a positive multiple of p on the retained
vertices and sums to 1, so the retained mass is positive; each row of the reduced weights sums to 1,
so it has a nonzero entry, which must be an edge. Conversely, take follow = 0, restart = the
renormalised p, and weights a 0/1 row pointing to a chosen out-neighbour: the restart vector is then
stationary. Conjunct 2: the graph on Fin 2 whose only edges point to 1; after deleting 1, vertex 0
has no out-edge, so no stochastic row is supported.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394189.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ E D p hp v
    constructor
    · rintro ⟨D', q, ⟨⟨_, hqsum⟩, _⟩, c, hc, hq⟩
      refine ⟨?_, ?_⟩
      · have h1 : c * ∑ i : OMA.S_mo_394189.Retained v, p i.1 = 1 := by
          rw [Finset.mul_sum, ← hqsum]
          exact Finset.sum_congr rfl (fun i _ => (hq i).symm)
        by_contra hneg
        rw [not_lt] at hneg
        have := mul_nonpos_of_nonneg_of_nonpos hc.le hneg
        linarith
      · intro i
        have hrow := ((Matrix.mem_rowStochastic_iff_sum).1 D'.stochastic_weights).2 i
        by_contra hne
        rw [not_exists] at hne
        have h0 : ∑ j, D'.weights i j = 0 :=
          Finset.sum_eq_zero (fun j _ => D'.supported i j (hne j))
        linarith
    · rintro ⟨hσ, hE⟩
      choose j hj using hE
      have hσne : (∑ i : OMA.S_mo_394189.Retained v, p i.1) ≠ 0 := hσ.ne'
      have hsum : ∑ i : OMA.S_mo_394189.Retained v, p i.1 / (∑ i : OMA.S_mo_394189.Retained v, p i.1) = 1 := by
        rw [← Finset.sum_div, div_self hσne]
      have hqprob : OMA.S_mo_394189.Probability
          (fun i : OMA.S_mo_394189.Retained v => p i.1 / (∑ i : OMA.S_mo_394189.Retained v, p i.1)) :=
        ⟨fun i => div_nonneg (hp.1.1 _) hσ.le, hsum⟩
      refine ⟨⟨fun i => p i.1 / (∑ i : OMA.S_mo_394189.Retained v, p i.1), fun _ => 0,
        fun i k => if k = j i then 1 else 0, hqprob, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩,
        fun i => p i.1 / (∑ i : OMA.S_mo_394189.Retained v, p i.1), ⟨hqprob, ?_⟩,
        1 / (∑ i : OMA.S_mo_394189.Retained v, p i.1), by positivity, fun i => by ring⟩
      · exact (Matrix.mem_rowStochastic_iff_sum).2
          ⟨fun i k => by split_ifs <;> norm_num, fun i => by simp⟩
      · intro i k hk
        exact if_neg (by rintro rfl; exact hk (hj i))
      · funext k
        simp only [Matrix.vecMul, dotProduct, OMA.S_mo_394189.PageRankData.transition, zero_mul,
          zero_add, sub_zero, one_mul]
        rw [← Finset.sum_mul, hsum, one_mul]
  · refine ⟨fun _ b => b = 1, ⟨fun _ => 1 / 2, fun _ => 0, fun _ b => if b = 1 then 1 else 0,
      ⟨fun _ => by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩, fun _ => ⟨le_rfl, zero_le_one⟩,
      ?_, fun _ b hb => if_neg hb⟩, fun _ => 1 / 2, 1,
      ⟨⟨fun _ => by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩, ?_⟩, ?_, ?_⟩
    · exact (Matrix.mem_rowStochastic_iff_sum).2
        ⟨fun _ b => by split_ifs <;> norm_num, fun _ => by rw [Fin.sum_univ_two]; simp⟩
    · funext k
      simp only [Matrix.vecMul, dotProduct, OMA.S_mo_394189.PageRankData.transition,
        Fin.sum_univ_two]
      norm_num
    · exact Finset.sum_pos (fun i _ => by norm_num) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    · rintro ⟨D', q, _, c, _, _⟩
      have key : ∀ i : OMA.S_mo_394189.Retained (1 : Fin 2), ∑ j, D'.weights i j = 0 :=
        fun i => Finset.sum_eq_zero (fun j _ => D'.supported _ j (by
          rintro (h | ⟨_, h⟩) <;> exact j.2 h))
      have hrow := ((Matrix.mem_rowStochastic_iff_sum).1 D'.stochastic_weights).2 ⟨0, by decide⟩
      rw [key] at hrow
      exact zero_ne_one hrow
