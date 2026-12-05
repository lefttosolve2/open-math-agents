import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1

/-!
Bridge for the integer-power form of Erdős Problem 322 (k ≥ 4): if for some `m ≥ 1`
cofinally many `n` satisfy `n < r(k,n)^m`, then with `c = 1/m` we get `n^c < r(k,n)`
for those `n` (take `m`-th roots, monotone on `[0, ∞)`), and a cofinal set of naturals
is infinite.
-/

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R1.H1 := by
  intro h k hk
  obtain ⟨m, hm, hcof⟩ := h k hk
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨(m : ℝ)⁻¹, inv_pos.mpr (by positivity), ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, hlt⟩ := hcof (a + 1)
  refine ⟨n, ?_, by omega⟩
  show (n : ℝ) ^ ((m : ℝ)⁻¹) < (Erdos322.representationCount k n : ℝ)
  have h1 : (n : ℝ) < (Erdos322.representationCount k n : ℝ) ^ m := by exact_mod_cast hlt
  have h2 := Real.rpow_lt_rpow (by positivity) h1 (inv_pos.mpr (by positivity) : (0:ℝ) < (m : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h2
