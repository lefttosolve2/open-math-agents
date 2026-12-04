import OMAReductions.R_oeis_a361190_R1

open OMA.S_oeis_a361190

namespace A7A361190

def ex : Fin 3 → ℕ := ![2, 2, 1]

lemma wt (j : Fin 3) : (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) j = (1 / 2 : ℝ) ^ ex j := by
  fin_cases j <;> norm_num [ex]

lemma ex_step (j : Fin 3) : 2 * (ex j : ℤ) = (step j).1 + 3 := by
  fin_cases j <;> simp [ex, step]

lemma sum_ex {L : ℕ} (w : Fin L → Fin 3) (h : (pos w L).1 = 0) :
    2 * (∑ i, ex (w i)) = 3 * L := by
  have hp : (pos w L).1 = ∑ i : Fin L, (step (w i)).1 := by
    unfold pos
    rw [Prod.fst_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [i.isLt]
  have h3 : (2 * ∑ i, (ex (w i) : ℤ)) = 3 * (L : ℤ) := by
    calc 2 * ∑ i, (ex (w i) : ℤ) = ∑ i, (2 * (ex (w i) : ℤ)) := Finset.mul_sum _ _ _
      _ = ∑ i : Fin L, ((step (w i)).1 + 3) := Finset.sum_congr rfl (fun i _ => ex_step (w i))
      _ = (pos w L).1 + ∑ i : Fin L, (3 : ℤ) := by rw [Finset.sum_add_distrib, hp]
      _ = 3 * L := by
        rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  exact_mod_cast h3

end A7A361190

theorem OMA.solution : OMA.R_oeis_a361190_R1.H1 := by
  intro n
  rw [a, Finset.cast_card, Finset.sum_div]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hx : (pos w (4 * n)).1 = 0 := by rw [hw.2]
  have hs := A7A361190.sum_ex w hx
  simp_rw [A7A361190.wt]
  rw [Finset.prod_pow_eq_pow_sum]
  have : ∑ i, A7A361190.ex (w i) = 6 * n := by omega
  rw [this, one_div_pow]
