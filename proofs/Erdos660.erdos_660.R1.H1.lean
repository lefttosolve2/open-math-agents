import OMAReductions.R_Erdos660_erdos_660_R1

/-!
# Proof of Erdos660.erdos_660.R1.H1

Pick a natural `K > 1/ε`. The hypothesis for this `K` gives `(K - 1) n ≤ 2 K d` for large `n`,
and then `K ((1 - ε) n - 2 d) ≤ n (1 - ε K) ≤ 0`, so `(1 - ε) (n / 2) ≤ d`.
-/

theorem OMA.solution : OMA.R_Erdos660_erdos_660_R1.H1 := by
  intro hK ε hε
  obtain ⟨K, hK'⟩ := exists_nat_gt (1 / ε)
  have h0 : (0 : ℝ) < K := (one_div_pos.2 hε).trans hK'
  have h1 := (div_lt_iff₀ hε).1 hK'
  obtain ⟨N, hN⟩ := hK K (by exact_mod_cast h0)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn P hP hpoly
  have h := hN n hn P hP hpoly
  generalize distinctDistances P = d at h ⊢
  rw [Nat.sub_mul, one_mul] at h
  have h2 : (K : ℝ) * n ≤ 2 * K * d + n := by exact_mod_cast (by omega : K * n ≤ 2 * K * d + n)
  nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
