import OMAStatements.S_mo_437968

namespace OMA.X_mo_437968

open Filter Topology

/-- The nonprincipal character modulo 3. -/
noncomputable def chi (n : ℕ) : ℂ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

theorem coprime_three_of_mod {n : ℕ} (h : n % 3 = 1 ∨ n % 3 = 2) : Nat.Coprime n 3 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases h with h | h <;> rw [h] <;> decide

theorem filt_eq (n : ℕ) : (if Nat.Coprime n 3 then chi n else 0) = chi n := by
  by_cases h : n % 3 = 1 ∨ n % 3 = 2
  · rw [if_pos (coprime_three_of_mod h)]
  · have h0 : chi n = 0 := by
      unfold chi; rw [if_neg (by omega), if_neg (by omega)]
    rw [h0]; split_ifs <;> rfl

theorem sum_zero (N : ℕ) : ∑ n ∈ Finset.Icc 1 (3 * N), chi n = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Finset.Icc 1 (3 * (N + 1)) = Finset.Ioc 0 (3 * N + 2 + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [e, Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ioc_succ_top (by omega)]
    have e2 : Finset.Ioc 0 (3 * N) = Finset.Icc 1 (3 * N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [e2, ih]
    have h1 : chi (3 * N + 1) = 1 := by unfold chi; rw [if_pos (by omega)]
    have h2 : chi (3 * N + 1 + 1) = -1 := by
      unfold chi; rw [if_neg (by omega), if_pos (by omega)]
    have h3 : chi (3 * N + 2 + 1) = 0 := by
      unfold chi; rw [if_neg (by omega), if_neg (by omega)]
    rw [h1, h2, h3]; ring

theorem T_zero (N : ℕ) : OMA.S_mo_437968.T chi ((3 * N : ℕ) : ℝ) 3 = 0 := by
  unfold OMA.S_mo_437968.T
  rw [Nat.floor_natCast, Finset.sum_filter]
  simp_rw [filt_eq]
  exact sum_zero N

theorem S_ne_zero (N : ℕ) (hN : 1 ≤ N) : OMA.S_mo_437968.S chi ((3 * N : ℕ) : ℝ) 1 3 ≠ 0 := by
  unfold OMA.S_mo_437968.S
  rw [Nat.floor_natCast]
  have hc : ∀ n ∈ (Finset.Icc 1 (3 * N)).filter (fun n => n ≡ 1 [MOD 3]), chi n = 1 := by
    intro n hn
    rw [Finset.mem_filter] at hn
    unfold chi
    have : n % 3 = 1 := hn.2
    rw [if_pos this]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmem : 1 ∈ (Finset.Icc 1 (3 * N)).filter (fun n => n ≡ 1 [MOD 3]) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_refl _, by omega⟩, rfl⟩
  have hpos : 0 < ((Finset.Icc 1 (3 * N)).filter (fun n => n ≡ 1 [MOD 3])).card :=
    Finset.card_pos.2 ⟨1, hmem⟩
  exact_mod_cast hpos.ne'

end OMA.X_mo_437968

open OMA.X_mo_437968 in
theorem OMA.solution : type_of% @OMA.S_mo_437968.main := by
  refine ⟨chi, fun C hC hSW => ?_⟩
  obtain ⟨g, hg⟩ := hSW
  obtain ⟨ε, -, hev⟩ := hg 3 (by norm_num) 1 (by norm_num)
  have hlog : Filter.Tendsto (fun x : ℝ => Real.log x ^ C) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hC).comp Real.tendsto_log_atTop
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (hev.and (hlog.eventually_ge_atTop 3))
  set N : ℕ := ⌈X⌉₊ + 1 with hNdef
  have hxX : X ≤ ((3 * N : ℕ) : ℝ) := by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : ((⌈X⌉₊ : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈X⌉₊ ≤ 3 * N)
    linarith
  obtain ⟨hA, hB⟩ := hX _ hxX
  have h := hA (by exact_mod_cast hB)
  rw [T_zero, mul_zero, norm_zero, mul_zero] at h
  exact S_ne_zero N (by omega) (by simpa using norm_le_zero_iff.1 h)
