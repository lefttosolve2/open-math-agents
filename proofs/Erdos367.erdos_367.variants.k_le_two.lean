import FormalConjectures.ErdosProblems.«367»

/-! At most two factors contribute, bounded by the product of the consecutive indices. -/

-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/da5b8dfc73a679c317b0acb93f24d836c7989921/proofs/Erdos367.erdos_367.variants.k_le_two.lean
open Finset Erdos367 Nat Filter

theorem OMA.solution : type_of% @Erdos367.erdos_367.variants.k_le_two := by
  intro k hk
  refine .of_bound 2 (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have h {m} (hm : 0 < m) : B 2 m ≤ m := le_of_dvd hm
    ((prod_dvd_prod_of_subset _ _ _ (filter_subset ..)).trans (prod_factorization_pow_eq_self hm.ne').dvd)
  have := h n.succ_pos
  rw [Real.rpow_two]
  norm_cast
  interval_cases k <;> simp [prod_Ico_succ_top] <;> nlinarith [h hn]
