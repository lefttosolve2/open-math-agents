import OMAStatements.S_mo_210671
open OMA.S_mo_210671
open MeasureTheory
namespace OMAAux_S_mo_210671

theorem main_aux : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : ℕ → Ω → ℝ) (T : Ω → ℝ),
    (∀ n, Measurable (G n)) → Measurable T →
    (∀ n ω, 0 < G n ω) → (∀ ω, 0 ≤ T ω) →
    ∀ (h : ∀ ω, ∃ n : ℕ, T ω < arrival G (n + 1) ω) (x : ℝ),
      μ {ω | retainedGap G T h ω ≤ x} =
        ∑' n : ℕ, μ {ω | arrival G n ω ≤ T ω ∧
          T ω < arrival G (n + 1) ω ∧ arrival G (n + 1) ω ≤ x}  := by
  intro Ω _ μ _ G T hG hT hpos hT0 h x
  have hmono : ∀ ω, Monotone (fun n => arrival G n ω) := by
    intro ω
    refine monotone_nat_of_le_succ (fun n => ?_)
    unfold arrival
    rw [Finset.sum_range_succ]
    linarith [hpos n ω]
  have hfind : ∀ ω n, Nat.find (h ω) = n ↔ arrival G n ω ≤ T ω ∧ T ω < arrival G (n+1) ω := by
    intro ω n
    rw [Nat.find_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      cases n with
      | zero => simpa [arrival] using hT0 ω
      | succ m => exact not_lt.mp (h2 m (by omega))
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun m hm => not_lt.mpr ((hmono ω (show m+1 ≤ n by omega)).trans h1)⟩
  have hset : {ω | retainedGap G T h ω ≤ x} = ⋃ n, {ω | arrival G n ω ≤ T ω ∧
      T ω < arrival G (n + 1) ω ∧ arrival G (n + 1) ω ≤ x} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro hx
      exact ⟨Nat.find (h ω), ((hfind ω _).mp rfl).1, ((hfind ω _).mp rfl).2, hx⟩
    · rintro ⟨n, h1, h2, h3⟩
      have := (hfind ω n).mpr ⟨h1, h2⟩
      unfold retainedGap
      rw [this]
      exact h3
  have hm : ∀ n, Measurable (fun ω => arrival G n ω) := fun n => Finset.measurable_sum _ (fun j _ => hG j)
  rw [hset, MeasureTheory.measure_iUnion]
  · intro m n hmn
    refine Set.disjoint_left.mpr ?_
    rintro ω ⟨a, b, _⟩ ⟨c, d, _⟩
    exact hmn (((hfind ω m).mpr ⟨a, b⟩).symm.trans ((hfind ω n).mpr ⟨c, d⟩))
  · intro n
    exact (measurableSet_le (hm n) hT).inter
      ((measurableSet_lt hT (hm _)).inter (measurableSet_le (hm _) measurable_const))
end OMAAux_S_mo_210671

theorem OMA.solution : type_of% @OMA.S_mo_210671.main := by exact @OMAAux_S_mo_210671.main_aux
