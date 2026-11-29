import OMAReductions.R_Erdos955_erdos_955_R1

/-! Proof of H1 for Erdos955.erdos_955.R1. -/

open Filter
open scoped Classical

private lemma s_eq_sum_properDivisors (x : ℕ) :
    Erdos955.s x = ∑ d ∈ x.properDivisors, d := by
  unfold Erdos955.s
  by_cases hx : x = 0
  · simp [hx]
  have h1 : ArithmeticFunction.sigma 1 x = ∑ d ∈ x.divisors, d := by
    simp [ArithmeticFunction.sigma_apply]
  rw [h1, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]

private lemma partialDensity_eq_range_card (S : Set ℕ) (N : ℕ) :
    S.partialDensity Set.univ N =
      (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ) := by
  unfold Set.partialDensity
  have h1 : ((S ∩ Set.univ) ∩ Set.Iio N) =
      (((Finset.range N).filter (fun n => n ∈ S) : Finset ℕ) : Set ℕ) := by
    ext n
    simp [Set.mem_Iio, and_comm]
  have h2 : (Set.univ ∩ Set.Iio N : Set ℕ) = ((Finset.range N : Finset ℕ) : Set ℕ) := by
    ext n
    simp [Set.mem_Iio]
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

theorem OMA.solution : OMA.R_Erdos955_erdos_955_R1.H1 := by
  intro h2 A hAdens
  have hA0 : ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((Finset.range N).filter (fun n => n ∈ A)).card ≤ N := by
    intro m hm1
    have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [Set.HasDensity, Metric.tendsto_atTop] at hAdens
    obtain ⟨N₀, hN₀⟩ := hAdens (1 / (m : ℝ)) (by positivity)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : 0 < N := le_trans (le_max_right _ _) hN
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hdist := hN₀ N hNN₀
    rw [partialDensity_eq_range_card, Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hdist
    have hmul : (m : ℝ) * (((Finset.range N).filter (fun n => n ∈ A)).card : ℝ) < (N : ℝ) := by
      have h1 := (div_lt_div_iff₀ hN_r hmp).mp hdist
      linarith
    have hmul' : ((m * ((Finset.range N).filter (fun n => n ∈ A)).card : ℕ) : ℝ) < (N : ℝ) := by
      simpa [Nat.cast_mul] using hmul
    exact le_of_lt (by exact_mod_cast hmul')
  have hpre := h2 A hA0
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm1 : 1 ≤ m := by
    have hpos : (0 : ℝ) < 1 / ε := by positivity
    have hlt : (0 : ℝ) < (m : ℝ) := lt_trans hpos hm
    have : 0 < m := by exact_mod_cast hlt
    omega
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨N₀, hN₀⟩ := hpre m hm1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : 0 < N := le_trans (le_max_right _ _) hN
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  rw [partialDensity_eq_range_card, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hflt : ((Finset.range N).filter (fun x => x ∈ {x | Erdos955.s x ∈ A})) =
      ((Finset.range N).filter (fun x => (∑ d ∈ x.properDivisors, d) ∈ A)) := by
    congr 1
    ext x
    simp [s_eq_sum_properDivisors]
  rw [hflt]
  have hnat := hN₀ N hNN₀
  have hreal : (m : ℝ) * (((Finset.range N).filter (fun x => (∑ d ∈ x.properDivisors, d) ∈ A)).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hnat
  have hle : (((Finset.range N).filter (fun x => (∑ d ∈ x.properDivisors, d) ∈ A)).card : ℝ) / (N : ℝ) ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ hN_r hmp]
    linarith
  have h1m : 1 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hmp]
    have := (div_lt_iff₀ hε).mp hm
    linarith
  exact lt_of_le_of_lt hle h1m
