import OMAStatements.S_mo_210671

-- Credit: @Oceanswave

/-!
# First-crossing decomposition for retained renewal gaps

We prove MathOverflow 210671 (`OMA.S_mo_210671.main`): for strictly positive measurable
inter-arrival times `G n` and a nonnegative measurable aggregation window `T`, the partial sums
`arrival G n` are strictly increasing in `n`, so the first index `n` with `T < arrival G (n + 1)`
is uniquely characterized by `arrival G n ≤ T < arrival G (n + 1)`. Partitioning the event
`{ω | retainedGap G T h ω ≤ x}` into these pairwise disjoint measurable first-crossing events and
applying countable additivity (`MeasureTheory.measure_iUnion`) yields the desired CDF identity.
-/

namespace OMA.P_mo_210671

open MeasureTheory OMA.S_mo_210671

lemma arrival_strictMono {Ω : Type} {G : ℕ → Ω → ℝ}
    (hpos : ∀ n ω, 0 < G n ω) (ω : Ω) :
    StrictMono (fun n => arrival G n ω) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  change ∑ j ∈ Finset.range n, G j ω < ∑ j ∈ Finset.range (n + 1), G j ω
  rw [Finset.sum_range_succ]
  linarith [hpos n ω]

lemma find_eq_iff {Ω : Type} {G : ℕ → Ω → ℝ} {T : Ω → ℝ}
    (hpos : ∀ n ω, 0 < G n ω) (hT0 : ∀ ω, 0 ≤ T ω)
    (h : ∀ ω, ∃ n : ℕ, T ω < arrival G (n + 1) ω) (ω : Ω) (n : ℕ) :
    Nat.find (h ω) = n ↔ arrival G n ω ≤ T ω ∧ T ω < arrival G (n + 1) ω := by
  constructor
  · intro hn
    refine ⟨?_, hn ▸ Nat.find_spec (h ω)⟩
    cases n with
    | zero =>
      simpa only [arrival, Finset.range_zero, Finset.sum_empty] using hT0 ω
    | succ m =>
      have hlt : m < Nat.find (h ω) := by omega
      exact le_of_not_gt (Nat.find_min (h ω) hlt)
  · rintro ⟨hle, hlt⟩
    apply le_antisymm
    · exact Nat.find_min' (h ω) hlt
    · by_contra hnot
      have hlt' : Nat.find (h ω) + 1 ≤ n := by omega
      have hmono : arrival G (Nat.find (h ω) + 1) ω ≤ arrival G n ω :=
        (arrival_strictMono hpos ω).monotone hlt'
      exact not_lt_of_ge (hmono.trans hle) (Nat.find_spec (h ω))

lemma measurable_arrival {Ω : Type} [MeasurableSpace Ω] {G : ℕ → Ω → ℝ}
    (hG : ∀ n, Measurable (G n)) (n : ℕ) :
    Measurable (arrival G n) :=
  Finset.measurable_sum (Finset.range n) fun j _ => hG j

end OMA.P_mo_210671

open MeasureTheory OMA.S_mo_210671 OMA.P_mo_210671 in
theorem OMA.solution : type_of% @OMA.S_mo_210671.main := by
  intro Ω _ μ _ G T hG hT hpos hT0 h x
  let E : ℕ → Set Ω := fun n =>
    {ω | arrival G n ω ≤ T ω ∧ T ω < arrival G (n + 1) ω ∧ arrival G (n + 1) ω ≤ x}
  have hUnion : {ω | retainedGap G T h ω ≤ x} = ⋃ n : ℕ, E n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · intro hω
      refine ⟨Nat.find (h ω), ?_, ?_, hω⟩
      · exact ((find_eq_iff hpos hT0 h ω (Nat.find (h ω))).mp rfl).1
      · exact ((find_eq_iff hpos hT0 h ω (Nat.find (h ω))).mp rfl).2
    · rintro ⟨n, h1, h2, h3⟩
      have hn : Nat.find (h ω) = n := (find_eq_iff hpos hT0 h ω n).mpr ⟨h1, h2⟩
      simpa only [retainedGap, hn] using h3
  have hDisj : Pairwise (Function.onFun Disjoint E) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun ω hm hn => hmn ?_
    have hm' : Nat.find (h ω) = m := (find_eq_iff hpos hT0 h ω m).mpr ⟨hm.1, hm.2.1⟩
    have hn' : Nat.find (h ω) = n := (find_eq_iff hpos hT0 h ω n).mpr ⟨hn.1, hn.2.1⟩
    exact hm'.symm.trans hn'
  have hMeas : ∀ n, MeasurableSet (E n) := by
    intro n
    have hA := measurable_arrival hG
    exact (measurableSet_le (hA n) hT).inter
      ((measurableSet_lt hT (hA (n + 1))).inter (measurableSet_le (hA (n + 1)) measurable_const))
  rw [hUnion, measure_iUnion hDisj hMeas]
