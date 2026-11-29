import OMAReductions.R_Erdos75_erdos_75_R1

-- Credit: @Oceanswave
/-! Subgraph-to-`Finset` and `1 / k` precision bridge (`Erdos75.erdos_75.R1.H1`). -/

open Cardinal Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R1.H1 := by
  rintro ⟨V, G, hchrom, hcard, hfinset⟩
  refine ⟨V, G, hchrom, hcard, fun ε hε => ?_⟩
  let k : ℕ := ⌈1 / ε⌉₊ + 1
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1k_le : (1 : ℝ) / (k : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈1 / ε⌉₊ ≤ k by omega))
    rw [div_le_iff₀ hkpos]
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  filter_upwards [hfinset k hk1, eventually_ge_atTop 1] with n hn hn1
  intro H hHcard
  have hHfin : H.verts.Finite := Set.finite_of_ncard_pos (by omega)
  let S : Finset V := hHfin.toFinset
  have hScard : S.card = n := by
    rw [← Set.ncard_coe_finset]
    simpa [S] using hHcard
  obtain ⟨I, hIS, hIindep, hIcard⟩ := hn S hScard
  refine ⟨I, ?_, hIindep, ?_⟩
  · intro x hx
    exact hHfin.mem_toFinset.mp (hIS hx)
  · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hpow : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    exact lt_of_le_of_lt hpow hIcard
