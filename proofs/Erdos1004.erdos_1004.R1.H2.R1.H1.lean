import OMAReductions.R_Erdos1004_erdos_1004_R1_H2_R1

-- Credit: @Oceanswave
/-! Proves `Erdos1004.erdos_1004.R1.H2.R1.H1`: discharges `d = 1` via `k ^ 1 ≤ k ^ 2` for `k ≥ 1`,
unwraps `Filter.atTop`, and bridges pairwise `Nat.totient (n + i + 1) ≠ Nat.totient (n + j + 1)`
to `Erdos1004.IsDistinctTotientRun n (k ^ d)` (`Set.InjOn Nat.totient (Set.Icc (n + 1) (n + k ^ d))`). -/

open Filter

theorem OMA.solution : OMA.R_Erdos1004_erdos_1004_R1_H2_R1.H1 := by
  intro h2 d hd
  let d' : ℕ := max d 2
  have hd'2 : 2 ≤ d' := le_max_right d 2
  have hdd' : d ≤ d' := le_max_left d 2
  obtain ⟨K0, hK0⟩ := h2 d' hd'2
  rw [Filter.eventually_atTop]
  refine ⟨max K0 1, fun k hk => ?_⟩
  have hkK0 : K0 ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨n, hn, hdist⟩ := hK0 k hkK0
  have hpow : k ^ d ≤ k ^ d' := Nat.pow_le_pow_right hk1 hdd'
  refine ⟨n, hn, ?_⟩
  intro x hx y hy hxy
  rw [Set.mem_Icc] at hx hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hdist (x - (n + 1)) (y - (n + 1)) (by omega) (by omega)
    have hx_eq : n + (x - (n + 1)) + 1 = x := by omega
    have hy_eq : n + (y - (n + 1)) + 1 = y := by omega
    rw [hx_eq, hy_eq] at h1
    exact h1 hxy
  · have h1 := hdist (y - (n + 1)) (x - (n + 1)) (by omega) (by omega)
    have hx_eq : n + (x - (n + 1)) + 1 = x := by omega
    have hy_eq : n + (y - (n + 1)) + 1 = y := by omega
    rw [hx_eq, hy_eq] at h1
    exact h1 hxy.symm
