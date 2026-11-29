import OMAReductions.R_Erdos1137_erdos_1137_R1

-- Credit: @Oceanswave
/-! Positivity of `max primeGap`, `Finset.sup`-elimination, and limit bridge
(`Erdos1137.erdos_1137.R1.H1`). -/

open Filter Finset
open scoped Topology Classical

private lemma primeGap_zero_pos : 0 < primeGap 0 := by
  unfold primeGap
  have hlt : (0 : ℕ).nth Nat.Prime < (0 + 1 : ℕ).nth Nat.Prime :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by norm_num)
  exact Nat.sub_pos_of_lt hlt

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R1.H1 := by
  intro h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℕ := max 1 ⌈2 / ε⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_inv : 1 / (K : ℝ) ≤ ε / 2 := by
    have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈2 / ε⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 : 2 / ε ≤ (K : ℝ) := h1.trans h2'
    rw [div_le_iff₀ hε] at h3
    rw [div_le_iff₀ hK_pos]
    linarith
  obtain ⟨X, hX⟩ := h2 K hK1
  refine ⟨max X 1, fun x hx => ?_⟩
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  obtain ⟨m, hmx, hbound⟩ := hX x hxX
  have hne : (Finset.range x).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨n0, hn0_mem, hn0_eq⟩ := Finset.exists_mem_eq_sup (Finset.range x) hne
    (fun n => primeGap n * primeGap (n - 1))
  have hn0_lt : n0 < x := Finset.mem_range.mp hn0_mem
  have hm_le_sup : primeGap m ≤ (Finset.range x).sup primeGap :=
    Finset.le_sup (Finset.mem_range.mpr hmx)
  have hsup_pos : 0 < (Finset.range x).sup primeGap :=
    primeGap_zero_pos.trans_le (Finset.le_sup (f := primeGap) (Finset.mem_range.mpr (by omega : 0 < x)))
  have hsup_rpos : (0 : ℝ) < (((Finset.range x).sup primeGap : ℕ) : ℝ) ^ 2 := by
    have : (0 : ℝ) < (((Finset.range x).sup primeGap : ℕ) : ℝ) := by exact_mod_cast hsup_pos
    positivity
  have hnat : K * (Finset.range x).sup (fun n => primeGap n * primeGap (n - 1)) ≤
      ((Finset.range x).sup primeGap) ^ 2 := by
    rw [hn0_eq]
    exact (hbound n0 hn0_lt).trans (Nat.pow_le_pow_left hm_le_sup 2)
  have hreal : (K : ℝ) * (((Finset.range x).sup (fun n => primeGap n * primeGap (n - 1)) : ℕ) : ℝ) ≤
      (((Finset.range x).sup primeGap : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
  have hdiv_le : (((Finset.range x).sup (fun n => primeGap n * primeGap (n - 1)) : ℕ) : ℝ) /
      (((Finset.range x).sup primeGap : ℕ) : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
    rw [div_le_div_iff₀ hsup_rpos hK_pos]
    linarith
  have hnn : (0 : ℝ) ≤ (((Finset.range x).sup (fun n => primeGap n * primeGap (n - 1)) : ℕ) : ℝ) /
      (((Finset.range x).sup primeGap : ℕ) : ℝ) ^ 2 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith
