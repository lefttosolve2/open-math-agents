import OMAStatements.S_arxiv_2606_31649

open Finset OMA.S_arxiv_2606_31649

private theorem rankin_sqrt_step {t : ℝ} (ht : 0 ≤ t) :
    1 / Real.sqrt (t + 1) ≤ 2 * Real.sqrt (t + 1) - 2 * Real.sqrt t := by
  have ht' : 0 < t + 1 := by linarith
  rw [div_le_iff₀ (Real.sqrt_pos.mpr ht')]
  nlinarith only [Real.sq_sqrt ht, Real.sq_sqrt ht'.le,
    sq_nonneg (Real.sqrt (t + 1) - Real.sqrt t)]

private theorem rankin_sum_inv_sqrt (N : ℕ) :
    ∑ p ∈ Ico 1 (N + 1), 1 / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  calc
    _ ≤ ∑ k ∈ range N, (2 * Real.sqrt (↑(k + 1) : ℝ) - 2 * Real.sqrt (k : ℝ)) := by
      apply sum_le_sum
      intro k _
      simpa only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using
        rankin_sqrt_step (Nat.cast_nonneg k)
    _ = _ := by
      rw [sum_range_sub (fun k : ℕ => 2 * Real.sqrt (k : ℝ)) N]
      simp

private theorem rankin_sum_le_product (F : ArithmeticFunction ℝ) (hF : F.IsMultiplicative)
    (h_nonneg : ∀ n, 0 ≤ F n) (s primes : Finset ℕ)
    (hs : ∀ n ∈ s, Squarefree n) (hsub : ∀ n ∈ s, n.primeFactors ⊆ primes) :
    ∑ n ∈ s, Real.sqrt (n : ℝ) * F n ≤
      ∏ p ∈ primes, (1 + Real.sqrt (p : ℝ) * F p) := by
  let weight (n : ℕ) := Real.sqrt (n : ℝ) * F n
  change ∑ n ∈ s, weight n ≤ ∏ p ∈ primes, (1 + weight p)
  have h_weight (n : ℕ) (hn : n ∈ s) : ∏ p ∈ n.primeFactors, weight p = weight n := by
    have h_cast : (∏ p ∈ n.primeFactors, (p : ℝ)) = (n : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hs n hn)]
    dsimp only [weight]
    rw [prod_mul_distrib, hF.prod_primeFactors (hs n hn),
      ← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p), h_cast]
  rw [prod_one_add]
  calc
    _ = ∑ t ∈ s.image Nat.primeFactors, ∏ p ∈ t, weight p := by
      rw [sum_image]
      · exact sum_congr rfl (fun n hn => (h_weight n hn).symm)
      · intro a ha b hb hab
        rw [← Nat.prod_primeFactors_of_squarefree (hs a ha),
          ← Nat.prod_primeFactors_of_squarefree (hs b hb), hab]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
        exact mem_powerset.mpr (hsub n hn)
      · intro t _ _
        exact prod_nonneg fun p _ => mul_nonneg (Real.sqrt_nonneg _) (h_nonneg p)

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_31649.main := by
  classical
  intro F hF h_nonneg h_support c₀ hc₀ h_prime x z hx hz
  let s := (smoothRange x z).filter Squarefree
  let N := ⌊Real.log x⌋₊
  let primes := (Ico 1 (N + 1)).filter Nat.Prime
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hs (n : ℕ) (hn : n ∈ s) : Squarefree n := (mem_filter.mp hn).2
  have hm (n : ℕ) (hn : n ∈ s) :
      z ≤ (n : ℝ) ∧ ∀ p, Nat.Prime p → p ∣ n → (p : ℝ) ≤ Real.log x := by
    have hn' := (mem_filter.mp hn).1
    simp only [smoothRange, mem_filter] at hn'
    exact ⟨hn'.2.1, hn'.2.2.2⟩
  have hsub (n : ℕ) (hn : n ∈ s) : n.primeFactors ⊆ primes := by
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpN : p ≤ N := (Nat.le_floor_iff hlog).mpr ((hm n hn).2 p hprime hdvd)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hprime.pos, Nat.lt_succ_of_le hpN⟩, hprime⟩
  have h_weight (p : ℕ) (hp : p ∈ primes) :
      Real.sqrt (p : ℝ) * F p ≤ c₀ * (1 / Real.sqrt (p : ℝ)) := by
    have hprime := (mem_filter.mp hp).2
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    calc
      _ ≤ Real.sqrt (p : ℝ) * (c₀ / p) :=
        mul_le_mul_of_nonneg_left (h_prime p hprime) (Real.sqrt_nonneg _)
      _ = c₀ * (Real.sqrt (p : ℝ) / p) := by ring
      _ = _ := by
        congr 1
        apply (div_eq_div_iff hp0.ne' (Real.sqrt_pos.mpr hp0).ne').mpr
        rw [Real.mul_self_sqrt hp0.le, one_mul]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (by linarith : 0 < z))).mpr
  calc
    (∑ n ∈ smoothRange x z, F n) * Real.sqrt z = (∑ n ∈ s, F n) * Real.sqrt z := by
      dsimp only [s]
      rw [sum_filter_of_ne (fun n _ hn => by
        by_contra hsq
        exact hn (h_support n hsq))]
    _ ≤ ∑ n ∈ s, Real.sqrt (n : ℝ) * F n := by
      rw [sum_mul]
      apply sum_le_sum
      intro n hn
      rw [mul_comm (F n)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hm n hn).1) (h_nonneg n)
    _ ≤ ∏ p ∈ primes, (1 + Real.sqrt (p : ℝ) * F p) :=
      rankin_sum_le_product F hF h_nonneg s primes hs hsub
    _ ≤ Real.exp (∑ p ∈ primes, Real.sqrt (p : ℝ) * F p) :=
      Real.prod_one_add_le_exp_sum _ fun p => mul_nonneg (Real.sqrt_nonneg _) (h_nonneg p)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ∑ p ∈ primes, c₀ * (1 / Real.sqrt (p : ℝ)) := sum_le_sum h_weight
        _ = c₀ * ∑ p ∈ primes, 1 / Real.sqrt (p : ℝ) := by rw [mul_sum]
        _ ≤ c₀ * ∑ p ∈ Ico 1 (N + 1), 1 / Real.sqrt (p : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hc₀.le
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => by positivity
        _ ≤ c₀ * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (rankin_sum_inv_sqrt N) hc₀.le
        _ ≤ c₀ * (2 * Real.sqrt (Real.log x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hlog)) (by norm_num)) hc₀.le
        _ = _ := by ring
