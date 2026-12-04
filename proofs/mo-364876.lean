import OMAStatements.S_mo_364876

namespace OMA.P_mo_364876

open OMA.S_mo_364876

theorem solution : ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p X : Ω → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ X i) → 0 < t →
    t * (∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i) ≤ ∑ i, p i * X i := by
  intro Ω _ _ p X t hp hX ht
  rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), t * p i
      ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * X i :=
        Finset.sum_le_sum fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          nlinarith [hp i]
    _ ≤ ∑ i, p i * X i :=
        Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hp i) (hX i)

end OMA.P_mo_364876

theorem OMA.solution : type_of% @OMA.S_mo_364876.main := OMA.P_mo_364876.solution
