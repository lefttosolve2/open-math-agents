import OMAStatements.S_mo_210671

open OMA.S_mo_210671

namespace OMA.P_mo_210671

theorem arrival_mono {Ω : Type} (G : ℕ → Ω → ℝ) (hG : ∀ n ω, 0 < G n ω) (ω : Ω) :
    Monotone (fun n => arrival G n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [arrival, Finset.sum_range_succ]
  linarith [hG n ω]

end OMA.P_mo_210671

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_210671.main := by
  intro Ω _ μ _ G T hG hT hpos hT0 h x
  have hmeas : ∀ n, Measurable (fun ω => arrival G n ω) := fun n => by
    unfold arrival; exact Finset.measurable_sum _ (fun j _ => hG j)
  have hS : ∀ n, {ω | arrival G n ω ≤ T ω ∧ T ω < arrival G (n + 1) ω ∧ arrival G (n + 1) ω ≤ x}
      = {ω | Nat.find (h ω) = n ∧ arrival G (n+1) ω ≤ x} := by
    intro n; ext ω
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h3⟩
      apply le_antisymm (Nat.find_min' (h ω) h2)
      by_contra hlt
      push_neg at hlt
      have h4 := Nat.find_spec (h ω)
      have h5 : arrival G (Nat.find (h ω) + 1) ω ≤ arrival G n ω :=
        OMA.P_mo_210671.arrival_mono G hpos ω (Nat.succ_le_of_lt hlt)
      linarith
    · rintro ⟨rfl, h3⟩
      refine ⟨?_, Nat.find_spec (h ω), h3⟩
      rcases Nat.eq_zero_or_pos (Nat.find (h ω)) with h0 | h0
      · rw [h0]; simpa [arrival] using hT0 ω
      · have h6 := Nat.find_min (h ω) (Nat.pred_lt (Nat.pos_iff_ne_zero.1 h0))
        rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel h0] at h6
        exact not_lt.1 h6
  have hL : {ω | retainedGap G T h ω ≤ x}
      = ⋃ n, {ω | Nat.find (h ω) = n ∧ arrival G (n+1) ω ≤ x} := by
    ext ω; simp [retainedGap]
  rw [hL, measure_iUnion]
  · simp_rw [hS]
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    exact hij (h1.symm.trans h2)
  · intro n
    rw [← hS n]
    exact (measurableSet_le (hmeas n) hT).inter
      ((measurableSet_lt hT (hmeas (n+1))).inter (measurableSet_le (hmeas (n+1)) measurable_const))
