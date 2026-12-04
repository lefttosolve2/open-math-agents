import OMAStatements.S_mo_488750

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_488750.main := by
  classical
  intro x hx
  let N := ⌊x⌋₊ + 2
  let P := (range (⌊x⌋₊+1)).filter Nat.Prime
  let C := Real.sqrt (N:ℝ) * Real.log x
  have cpos : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))
  have τ (n : ℕ) (hn : n ≠ 0) : 2^n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn,← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => by decide)
    intro p hp
    have hh := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    omega
  have divisors (k : ℕ) (hk : k ≤ N) :
      (k.divisors.card : ℝ) = ∑ d ∈ range (N+1), if k ≠ 0 ∧ d ∣ k then (1:ℝ) else 0 := by
    rw [sum_boole]
    congr 2
    ext d
    simp only [Nat.mem_divisors,mem_filter,mem_range]
    constructor
    · rintro ⟨hd,hn⟩
      exact ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd; omega, hn,hd⟩
    · tauto
  have total : (∑ k ∈ range (N+1), (k.divisors.card:ℝ)) ≤ (N:ℝ)*(1+Real.log N) := by
    calc
      _ = ∑ k ∈ range (N+1), ∑ d ∈ range (N+1), if k ≠ 0 ∧ d ∣ k then (1:ℝ) else 0 :=
        sum_congr rfl fun k hk => divisors k (by have := mem_range.mp hk; omega)
      _ = ∑ d ∈ range (N+1), ((N / d : ℕ):ℝ) := by
        rw [sum_comm]; simp only [sum_boole,Nat.card_multiples']
      _ ≤ ∑ d ∈ range (N+1), (N:ℝ)/d := sum_le_sum fun _ _ => Nat.cast_div_le
      _ = (N:ℝ) * (harmonic N : ℝ) := by
        rw [sum_range_succ',harmonic]
        push_cast
        simp [Finset.mul_sum,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
  have hmem {p : ℕ} (hp : p ∈ P) : p ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
  have inc : P.image (fun p => p+2) ⊆ range (N+1) := by
    intro k h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have := hmem hp
    exact mem_range.mpr (by dsimp [N]; omega)
  change (∑ p ∈ P, _) ≤ C * (N:ℝ) * (1+Real.log N)
  calc
    _ ≤ ∑ p ∈ P, C * ((p+2).divisors.card:ℝ) := by
      apply sum_le_sum
      intro p hp
      have h₁ : (2:ℝ)^(p+2).primeFactors.card ≤ (↑(p+2).divisors.card:ℝ) := by exact_mod_cast τ (p+2) (by omega)
      have hn : p+2 ≤ N := Nat.add_le_add_right (hmem hp) _
      have hs := Real.sqrt_le_sqrt (show (p:ℝ)+2 ≤ N by exact_mod_cast hn)
      have hpr : Nat.Prime p := (mem_filter.mp hp).2
      have hl := Real.log_le_log (by exact_mod_cast hpr.pos : 0 < (p:ℝ))
        ((show (p:ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hmem hp).trans (Nat.floor_le (by linarith)))
      calc
        _ ≤ (↑(p+2).divisors.card:ℝ) * Real.sqrt N * Real.log x :=
          mul_le_mul (mul_le_mul h₁ hs (Real.sqrt_nonneg _) (by positivity)) hl
            (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (by positivity)
        _ = _ := by dsimp [C]; ring
    _ = C * ∑ k ∈ P.image (fun p => p+2), (k.divisors.card:ℝ) := by
      rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h),mul_sum]
    _ ≤ C * ∑ k ∈ range (N+1), (k.divisors.card:ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inc (by intros; positivity)) cpos
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left total cpos
