import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1

open Filter Finset

theorem primesBelow_eq_image (x : ℕ) :
    x.primesBelow = (range (Nat.primeCounting' x)).image (Nat.nth Nat.Prime) := by
  ext p
  rw [Nat.mem_primesBelow, mem_image]
  constructor
  · rintro ⟨hpx, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    rw [mem_range]
    exact Nat.count_strict_mono hp hpx
  · rintro ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    exact ⟨Nat.nth_lt_of_lt_count hi, Nat.prime_nth_prime i⟩

theorem sum_primesBelow (g : ℕ → ℝ) (x : ℕ) :
    (∑ p ∈ x.primesBelow, g p) = ∑ i ∈ range (Nat.primeCounting' x), g (Nat.nth Nat.Prime i) := by
  rw [primesBelow_eq_image, sum_image]
  intro i _ j _ hij
  exact Nat.nth_injective Nat.infinite_setOfPred_prime hij

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1.H1 := by
  intro h ε hε
  set k : ℕ := ⌈1 / ε⌉₊ + 1 with hkdef
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkε : 1 / (k : ℝ) ≤ ε := by
    have hc : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hk' : (1 / ε) ≤ (k : ℝ) := by
      rw [hkdef]; push_cast; linarith
    rw [div_le_iff₀ hkpos]
    rw [div_le_iff₀ hε] at hk'
    linarith
  obtain ⟨M₀, hM₀⟩ := h k hk1
  rw [Filter.eventually_atTop]
  refine ⟨Nat.nth Nat.Prime M₀, fun x hx => ?_⟩
  have hM : M₀ ≤ Nat.primeCounting' x := by
    have := Nat.monotone_primeCounting' hx
    rwa [Nat.primeCounting'_nth_eq] at this
  have hb := hM₀ _ hM
  rw [sum_primesBelow]
  set S := ∑ i ∈ range (Nat.primeCounting' x), Erdos950.f (Nat.nth Nat.Prime i)
  set M : ℝ := (Nat.primeCounting' x : ℝ)
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  push_cast at hb
  have hS : S ≤ (1 + 1 / (k : ℝ)) * M := by
    have e : (1 + 1 / (k : ℝ)) * M = ((k : ℝ) * M + M) / k := by
      field_simp
    rw [e, le_div_iff₀ hkpos]
    nlinarith [hb]
  have : (1 + 1 / (k : ℝ)) * M ≤ (1 + ε) * M := by
    apply mul_le_mul_of_nonneg_right _ hM0
    linarith
  linarith
