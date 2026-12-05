import OMAReductions.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1

/-!
Bridge step for Erdős 340 (`co_density_zero_sub`). Take `S` to be the set of positive `n` that
are not a difference `greedySidon (i + d) - greedySidon i` with `d ≥ 1`. Every `n` outside `S`
is either `0 = a - a` or such a difference, so lies in `A - A`. The counting hypothesis
`K * #(S ∩ [1, N)) ≤ N` for every `K` and large `N` makes the partial density of `S` at most
`1 / K` eventually, so the density of `S` is `0`.
-/

namespace OMAErdos340H1

open Filter Topology

/-- The missing-difference predicate. -/
abbrev P (n : ℕ) : Prop :=
  ∀ i d : ℕ, 1 ≤ d → Finset.greedySidon (i + d) ≠ Finset.greedySidon i + n

open Classical in
lemma ncard_eq (N : ℕ) :
    (({n : ℕ | 1 ≤ n ∧ P n} ∩ Set.univ) ∩ Set.Iio N).ncard =
      ((Finset.Ico 1 N).filter (fun n => P n)).card := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Set.inter_univ, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iio,
    Finset.coe_filter, Finset.mem_Ico]
  tauto

lemma ncard_Iio (N : ℕ) : (Set.univ ∩ Set.Iio N).ncard = N := by
  rw [Set.univ_inter, ← Finset.coe_range]
  · rw [Set.ncard_coe_finset, Finset.card_range]

end OMAErdos340H1

open OMAErdos340H1 Filter Topology in
theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1.H1 := by
  classical
  intro h
  refine ⟨{n : ℕ | 1 ≤ n ∧ P n}, ?_, ?_⟩
  · unfold Set.HasDensity
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₀, hN₀⟩ := h (K + 1) (by omega)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hc := hN₀ N (le_trans (le_max_left _ _) hN)
    simp only [Set.partialDensity]
    rw [ncard_eq, ncard_Iio, Real.dist_eq, sub_zero]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    set c := ((Finset.Ico 1 N).filter (fun n => P n)).card
    have hcR : ((K : ℝ) + 1) * c ≤ N := by exact_mod_cast hc
    rw [abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    have : (c : ℝ) ≤ N / (K + 1) := by
      rw [le_div_iff₀ hK1]; linarith
    calc (c : ℝ) ≤ N / (K + 1) := this
      _ = 1 / ((K : ℝ) + 1) * N := by ring
      _ < ε * N := by gcongr
  · intro n hn
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or] at hn
    rcases hn with hn | hn
    · have : n = 0 := by omega
      subst this
      exact ⟨_, ⟨0, rfl⟩, _, ⟨0, rfl⟩, Nat.sub_self _⟩
    · simp only [P, not_forall, not_not] at hn
      obtain ⟨i, d, _, hid⟩ := hn
      exact ⟨_, ⟨i + d, rfl⟩, _, ⟨i, rfl⟩, by simp [hid]⟩
