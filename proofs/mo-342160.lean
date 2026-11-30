import OMAStatements.S_mo_342160
import Mathlib

namespace OMA.P_mo_342160
open OMA.S_mo_342160 MeasureTheory

theorem cost_add {n : ℕ} (c z : Fin n → ℝ) (s : Finset (Fin n)) :
    cost (c + z) s = cost c s + cost z s := by
  simp [cost, Finset.sum_add_distrib]

theorem meas_cost {n : ℕ} (s : Finset (Fin n)) : Measurable fun z : Fin n → ℝ => cost z s := by
  unfold cost
  exact Finset.measurable_sum _ (fun e _ => measurable_pi_apply e)

end OMA.P_mo_342160

open MeasureTheory OMA.S_mo_342160 OMA.P_mo_342160 in
theorem OMA.solution : type_of% @OMA.S_mo_342160.main := by
  intro n F s c μ hμ hopt
  have hs : s ∈ F := hopt.1
  refine ⟨?_, ?_⟩
  · have hset : {z | ¬ optimal F s (c + z)} =
        (⋂ t ∈ F, {z | cost z s - cost z t ≤ cost c t - cost c s})ᶜ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iInter, optimal, cost_add]
      constructor
      · intro h hall
        apply h
        refine ⟨hs, fun t ht => ?_⟩
        have := hall t ht
        linarith
      · rintro h ⟨-, hall⟩
        apply h
        intro t ht
        have := hall t ht
        linarith
    rw [hset, prob_compl_eq_one_sub]
    exact Finset.measurableSet_biInter _
      (fun t _ => measurableSet_le ((meas_cost s).sub (meas_cost t)) measurable_const)
  · have hset : {z | ∃ t ∈ F, t ≠ s ∧ optimal F t (c + z)} =
        (⋂ t ∈ F.erase s, {z | cost z s - cost z t < cost c t - cost c s})ᶜ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iInter, Finset.mem_erase,
        not_forall, not_lt]
      constructor
      · rintro ⟨t, ht, hts, -, hall⟩
        refine ⟨t, ⟨hts, ht⟩, ?_⟩
        have := hall s hs
        rw [cost_add, cost_add] at this
        linarith
      · rintro ⟨t, ⟨hts, ht⟩, hle⟩
        obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image F (fun u => cost (c + z) u) ⟨s, hs⟩
        by_cases hms : m = s
        · refine ⟨t, ht, hts, ht, fun u hu => ?_⟩
          have h1 := hmin u hu
          rw [hms] at h1
          have h2 : cost (c + z) t ≤ cost (c + z) s := by
            rw [cost_add, cost_add]; linarith
          linarith
        · exact ⟨m, hm, hms, hm, hmin⟩
    rw [hset, prob_compl_eq_one_sub]
    exact Finset.measurableSet_biInter _
      (fun t _ => measurableSet_lt ((meas_cost s).sub (meas_cost t)) measurable_const)
