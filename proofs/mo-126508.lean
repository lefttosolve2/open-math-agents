import OMAStatements.S_mo_126508
import Mathlib
open OMA.S_mo_126508

theorem OMA.solution : type_of% @OMA.S_mo_126508.main := by
  intro n hn R h1 h2 h3 h4
  have hB (v : Fin n → ℝ) : Matrix.trace (Jac R v) = ∑ i, ∑ j, v i * v j * Ric R i j := by
    simp only [Matrix.trace, Matrix.diag, Jac, Ric, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  refine ⟨⟨fun h v => by simp [hB, h], fun h => ?_⟩, hB, fun i => rfl, ?_⟩
  · have hq v := (hB v).symm.trans (h v)
    have hd i : Ric R i i = 0 := by
      simpa [Pi.single_apply, ite_mul, Finset.sum_ite_eq'] using hq (Pi.single i 1)
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact hd i
    have hs : Ric R j i = Ric R i j := Finset.sum_congr rfl fun a _ => h3 a j a i
    have e := hq (Pi.single i 1 + Pi.single j 1)
    simp only [Pi.add_apply, Pi.single_apply, add_mul, mul_add, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hd i, hd j, hs] at e
    linarith
  · have hpt (i a : Fin n) : R a i a i = (if i < a then R i a i a else 0) +
        (if a < i then R a i a i else 0) := by
      rcases lt_trichotomy i a with h | rfl | h
      · simp only [h, h.le.not_gt, if_true, if_false, add_zero]
        linarith [h1 a i a i, h2 i a a i]
      · simp only [lt_irrefl, if_false, add_zero]
        linarith [h1 i i i i]
      · simp [h, h.le.not_gt]
    simp only [Ric, Finset.sum_filter]
    conv_lhs => enter [2, i, 2, a]; rw [hpt]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i a => if a < i then R a i a i else 0)]
    ring
