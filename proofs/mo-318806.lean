import OMAStatements.S_mo_318806
import Mathlib

/-- Transition kernel: identity unless the scheduled draw at time one lies in `(s, t]`,
in which case the new state is a fair bit. -/
noncomputable def OMA.mo318806P (s t : ℝ) (i j : Bool) : ℝ :=
  if s < 1 ∧ 1 ≤ t then 1 / 2 else if i = j then 1 else 0

theorem OMA.mo318806_ck (s u t : ℝ) (hsu : s ≤ u) (hut : u ≤ t) (i j : Bool) :
    OMA.mo318806P s t i j =
      ∑ k : Bool, OMA.mo318806P s u i k * OMA.mo318806P u t k j := by
  unfold OMA.mo318806P
  rw [Fintype.sum_bool]
  by_cases h1 : s < 1 <;> by_cases h2 : 1 ≤ u <;> by_cases h3 : 1 ≤ t <;>
    by_cases h4 : u < 1 <;> simp only [h1, h2, h3, h4, true_and, and_true, and_false,
      false_and, if_true, if_false] <;>
    cases i <;> cases j <;> norm_num <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  refine ⟨OMA.mo318806P, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j
    unfold OMA.mo318806P
    split_ifs <;> norm_num
  · intro s t _ i
    unfold OMA.mo318806P
    rw [Fintype.sum_bool]
    split_ifs <;> cases i <;> simp_all <;> norm_num
  · intro t i j
    unfold OMA.mo318806P
    have : ¬ (t < 1 ∧ 1 ≤ t) := fun h => absurd h.2 (not_le.mpr h.1)
    simp [this]
  · intro s u t hsu hut i j
    exact OMA.mo318806_ck s u t hsu hut i j
  · intro hc
    have hlim : Filter.Tendsto (fun t : ℝ => OMA.mo318806P 0 t false true)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (OMA.mo318806P 0 1 false true)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have heq : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
        OMA.mo318806P 0 t false true = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : ¬ (1 ≤ t) := not_le.mpr ht
      simp [OMA.mo318806P, ht']
    have h0 : Filter.Tendsto (fun t : ℝ => OMA.mo318806P 0 t false true)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
      tendsto_const_nhds.congr' (heq.mono fun t ht => ht.symm)
    have := tendsto_nhds_unique h0 hlim
    simp [OMA.mo318806P] at this
