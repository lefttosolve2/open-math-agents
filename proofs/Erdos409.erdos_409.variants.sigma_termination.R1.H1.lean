import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1

/-!
# Proof of `OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1.H1`

Proves that `m ↦ (∑ d ∈ m.divisors, d) - 1` matches `σ 1 m - 1` and strictly
increases on every composite `m > 1` (by `m + 2`), so any orbit avoiding primes
grows at least linearly and cannot be bounded by any `B : ℕ`.
-/

open scoped ArithmeticFunction.sigma

private lemma sigma_one_sub_one_eq :
    (fun m : ℕ => σ 1 m - 1) = (fun m : ℕ => (∑ d ∈ m.divisors, d) - 1) := by
  funext m
  simp [ArithmeticFunction.sigma_apply]

private lemma step_gt_of_composite {m : ℕ} (hm : 1 < m) (hnp : ¬ m.Prime) :
    m + 1 ≤ (∑ d ∈ m.divisors, d) - 1 := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ m := Nat.minFac_dvd m
  have hp_gt1 : 1 < p := hp.one_lt
  have hp_lt_m : p < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpdvd) (fun h => hnp (h ▸ hp))
  have hsub : ({1, p, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl
    · exact ⟨one_dvd m, by omega⟩
    · exact ⟨hpdvd, by omega⟩
    · exact ⟨dvd_refl _, by omega⟩
  have hsum_le : ∑ d ∈ ({1, p, m} : Finset ℕ), d ≤ ∑ d ∈ m.divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  have h1p : (1 : ℕ) ∉ ({p, m} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hpm : p ∉ ({m} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [Finset.sum_insert h1p, Finset.sum_insert hpm, Finset.sum_singleton] at hsum_le
  omega

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1.H1 := by
  intro hH2 n hn
  rw [sigma_one_sub_one_eq]
  set F : ℕ → ℕ := fun m => (∑ d ∈ m.divisors, d) - 1
  obtain ⟨B, hB⟩ := hH2 n hn
  by_contra hno
  push Not at hno
  have hgrow : ∀ i : ℕ, n + i ≤ F^[i] n := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hgt1 : 1 < F^[i] n := by omega
      have hstep : F^[i] n + 1 ≤ F (F^[i] n) := step_gt_of_composite hgt1 (hno i)
      omega
  have h1 := hgrow (B + 1)
  have h2 := hB (B + 1)
  omega
