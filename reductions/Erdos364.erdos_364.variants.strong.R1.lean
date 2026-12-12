import FormalConjectures.ErdosProblems.«364»

/-!
# Reduction of `Erdos364.erdos_364.variants.strong`

Reduces the global gap conjecture `∀ k, n_{k+2} - n_k > n_k^c` to:
- `H1`: The asymptotic version (`∀ᶠ k in atTop, n_{k+2} - n_k > n_k^c`).
- `H2`: No three consecutive powerful numbers (`Erdos364.erdos_364`).

Proves here that `H1` and `H2` together imply the global bound for all `k` by shrinking `c`
for the finite prefix `k < K`.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1

open Filter Nat

private lemma infinite_powerful : Set.Infinite {n : ℕ | Powerful n} := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  refine ⟨(N + 1) ^ 2, ?_, ?_⟩
  · intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact pow_dvd_pow_of_dvd (h.1.dvd_of_dvd_pow h.2.1) 2
  · nlinarith

/-- Asymptotic gap between `n_k` and `n_{k+2}`. -/
def H1 : Prop :=
  ∃ (c : ℝ), 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    (Nat.nth Powerful (k + 2) - Nat.nth Powerful k : ℝ) > (Nat.nth Powerful k : ℝ) ^ c

/-- No three consecutive powerful numbers. -/
def H2 : Prop :=
  ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)

theorem main : H1 → H2 → type_of% @Erdos364.erdos_364.variants.strong := by
  rintro ⟨c, hc, h_asymp⟩ h_no3
  rw [Filter.eventually_atTop] at h_asymp
  obtain ⟨K₀, hK₀⟩ := h_asymp
  let K := max K₀ 1
  have hK : ∀ k ≥ K, (Nat.nth Powerful (k + 2) - Nat.nth Powerful k : ℝ) > (Nat.nth Powerful k : ℝ) ^ c :=
    fun k hk => hK₀ k (le_trans (le_max_left _ _) hk)
  have hmono : StrictMono (Nat.nth Powerful) := Nat.nth_strictMono infinite_powerful
  let M : ℕ := Nat.nth Powerful K + 3
  have hM_gt2 : (2 : ℝ) < M := by
    have : 2 < Nat.nth Powerful K + 3 := by omega
    exact_mod_cast this
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  let c' : ℝ := min c (Real.log 2 / Real.log M)
  have hc' : 0 < c' := lt_min hc (div_pos (Real.log_pos (by norm_num)) hlogM)
  refine ⟨c', hc', fun k => ?_⟩
  by_cases hk : K ≤ k
  · have h1 := hK k hk
    have h_pos : (1 : ℝ) ≤ Nat.nth Powerful k := by
      have hK1 : 1 ≤ K := le_max_right _ _
      have h0 : Nat.nth Powerful 0 < Nat.nth Powerful k := hmono (by omega)
      exact_mod_cast (by omega : 1 ≤ Nat.nth Powerful k)
    have hc'_le : c' ≤ c := min_le_left _ _
    have hpow_le : (Nat.nth Powerful k : ℝ) ^ c' ≤ (Nat.nth Powerful k : ℝ) ^ c :=
      Real.rpow_le_rpow_of_exponent_le h_pos hc'_le
    have hsub : (Nat.nth Powerful (k + 2) - Nat.nth Powerful k : ℝ) =
        ((Nat.nth Powerful (k + 2) - Nat.nth Powerful k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hmono.monotone (by omega : k ≤ k + 2))]
    linarith
  · have hk_lt : k < K := not_le.mp hk
    have hleM : (Nat.nth Powerful k : ℝ) ≤ M := by
      have hle_nat : Nat.nth Powerful k ≤ Nat.nth Powerful K := (hmono.le_iff_le).mpr hk_lt.le
      have : Nat.nth Powerful k ≤ Nat.nth Powerful K + 3 := by omega
      exact_mod_cast this
    have h_gap : 3 ≤ Nat.nth Powerful (k + 2) - Nat.nth Powerful k := by
      have h1 : Nat.nth Powerful k < Nat.nth Powerful (k + 1) := hmono (by omega)
      have h2 : Nat.nth Powerful (k + 1) < Nat.nth Powerful (k + 2) := hmono (by omega)
      by_contra! hlt
      have heq1 : Nat.nth Powerful (k + 1) = Nat.nth Powerful k + 1 := by omega
      have heq2 : Nat.nth Powerful (k + 2) = Nat.nth Powerful k + 2 := by omega
      apply h_no3
      refine ⟨Nat.nth Powerful k, Nat.nth_mem_of_infinite infinite_powerful k, ?_, ?_⟩
      · rw [← heq1]; exact Nat.nth_mem_of_infinite infinite_powerful (k + 1)
      · rw [← heq2]; exact Nat.nth_mem_of_infinite infinite_powerful (k + 2)
    have hsub : ((Nat.nth Powerful (k + 2) - Nat.nth Powerful k : ℕ) : ℝ) =
        (Nat.nth Powerful (k + 2) : ℝ) - Nat.nth Powerful k := by
      rw [Nat.cast_sub (hmono.monotone (by omega : k ≤ k + 2))]
    have hpow_le2 : (Nat.nth Powerful k : ℝ) ^ c' ≤ 2 := by
      have hc'_le : c' ≤ Real.log 2 / Real.log M := min_le_right _ _
      by_cases hk0 : (Nat.nth Powerful k : ℝ) = 0
      · rw [hk0, Real.zero_rpow hc'.ne']; norm_num
      · have hpos : (0 : ℝ) < Nat.nth Powerful k :=
          lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hk0)
        calc (Nat.nth Powerful k : ℝ) ^ c'
            ≤ (M : ℝ) ^ c' := Real.rpow_le_rpow hpos.le hleM hc'.le
          _ ≤ (M : ℝ) ^ (Real.log 2 / Real.log M) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hc'_le
          _ = 2 := by
              rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlogM.ne', Real.exp_log (by norm_num)]
    have h3 : (3 : ℝ) ≤ (Nat.nth Powerful (k + 2) : ℝ) - Nat.nth Powerful k := by
      rw [← hsub]; exact_mod_cast h_gap
    linarith

end OMA.R_Erdos364_erdos_364_variants_strong_R1
