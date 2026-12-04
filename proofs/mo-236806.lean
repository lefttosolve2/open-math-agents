import OMAStatements.S_mo_236806
import Mathlib

namespace OMA.Am59b

lemma aux {K : Type*} [Field K] [CharZero K] (z : K) (N : ℕ) :
    (2 : K) ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j)
      = ∏ t ∈ Finset.Icc 1 N, (2 - z ^ t) := by
  induction N with
  | zero => simp; norm_num
  | succ N ih =>
    rw [show 1 + (N + 1) = (1 + N) + 1 by ring, Finset.prod_range_succ,
      Finset.prod_Icc_succ_top (by omega), ← ih, pow_succ]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp
    ring

lemma key {K : Type*} [Field K] [CharZero K] (N : ℕ) (z : K) :
    ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t)) =
      1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j)) := by
  have h1 : ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t)) = 1 / ∏ t ∈ Finset.Icc 1 N, (2 - z ^ t) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    simp only [one_div]
  rw [h1, aux]

end OMA.Am59b

theorem OMA.solution : type_of% @OMA.S_mo_236806.main := by
  intro N
  refine ⟨fun z => OMA.Am59b.key N z, fun k => ?_⟩
  congr 1
  funext z
  exact OMA.Am59b.key N z
