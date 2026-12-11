import FormalConjectures.ErdosProblems.«252»

set_option maxHeartbeats 1000000 in
open Finset Nat ArithmeticFunction in
theorem OMA.solution : type_of% @Erdos252.erdos_252.variants.k_eq_one := by
  have sle (n : ℕ) : sigma 1 n ≤ #n.divisors * n := by
    simpa [sigma_one_apply] using sum_le_card_nsmul n.divisors id n fun d hd => Nat.divisor_le hd
  have ssq (n : ℕ) : sigma 1 n ≤ n * n := (sle n).trans (Nat.mul_le_mul_right n (card_divisors_le_self n))
  unfold Erdos252.erdos_252_sum
  set f : ℕ → ℝ := fun n => (sigma 1 n : ℝ) / n ! with hf_def
  have hf0 n : 0 ≤ f n := by simp only [f]; positivity
  have hsum : Summable f := Summable.of_nonneg_of_le hf0 (fun n => by
    simp only [f]; apply div_le_div_of_nonneg_right _ (by positivity)
    have : sigma 1 n ≤ 4 ^ n := (ssq n).trans ((Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le)).trans_eq (by rw [← mul_pow]; norm_num))
    exact_mod_cast this) (Real.summable_pow_div_factorial 4)
  rintro ⟨r, hr⟩
  set q := r.den with hq_def; have hq : 0 < q := r.pos
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (q + 12)
  set N := p - 1 with hN; have hNp : N + 1 = p := by omega
  clear_value N
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  set R := ∑' i, f (i + (N + 1)) with hR_def
  have hNS : ∃ z : ℤ, (N ! : ℝ) * r = z := ⟨((N ! / q : ℕ) : ℤ) * r.num, by
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast, Nat.cast_div (Nat.dvd_factorial hq (by omega)) hq0, ← hq_def]; field_simp⟩
  have hNP : ∃ z : ℕ, (N ! : ℝ) * ∑ i ∈ range (N + 1), f i = z :=
    ⟨∑ i ∈ range (N + 1), sigma 1 i * (N ! / i !), by
      rw [mul_sum]; push_cast; refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi; rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity)]; simp only [f]
      have : (i ! : ℝ) ≠ 0 := by positivity
      field_simp⟩
  obtain ⟨z1, hz1⟩ := hNS; obtain ⟨z2, hz2⟩ := hNP
  have hR : (N ! : ℝ) * R = ((z1 - z2 : ℤ) : ℝ) := by push_cast; rw [← hz1, ← hz2, hr, ← hsplit]; ring
  have hsumR : Summable (fun i => f (i + (N + 1))) := (summable_nat_add_iff (N + 1)).2 hsum
  have hs0 : Summable (fun i => f (i + 1 + (N + 1))) := (summable_nat_add_iff 1).2 hsumR
  have hR0 : R = f (N + 1) + (f (N + 2) + ∑' i, f (i + 2 + (N + 1))) := by
    rw [hR_def, hsumR.tsum_eq_zero_add, hs0.tsum_eq_zero_add]; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hNr : (11 : ℝ) ≤ N := by exact_mod_cast (by omega : 11 ≤ N)
  have hNf : (0 : ℝ) < N ! := by positivity
  have h1 : (N ! : ℝ) * f (N + 1) = 1 + 1 / ((N : ℝ) + 1) := by
    simp only [f]; rw [hNp, sigma_one_apply, hp.sum_divisors, ← hNp, Nat.factorial_succ]; push_cast; field_simp
  have h2 : (N ! : ℝ) * f (N + 2) ≤ 1 / 2 + 3 / (2 * ((N : ℝ) + 1)) := by
    simp only [f]
    have hc : #(N + 2).divisors ≤ (N + 2) / 2 + 1 := by
      have hsub : (N + 2).divisors ⊆ insert (N + 2) (Icc 1 ((N + 2) / 2)) := fun d hd => by
        obtain ⟨⟨e, he⟩, hn⟩ := Nat.mem_divisors.1 hd; rw [mem_insert, mem_Icc]
        by_cases hdn : d = N + 2
        · exact Or.inl hdn
        · refine Or.inr ⟨Nat.pos_of_ne_zero fun h => by subst h; simp at he, (Nat.le_div_iff_mul_le (by norm_num)).2 ?_⟩
          have he2 : 2 ≤ e := by
            rcases e with _ | _ | e
            · simp at he
            · simp at he; exact absurd he.symm hdn
            · omega
          exact (Nat.mul_le_mul_left d he2).trans_eq he.symm
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans_eq (by simp))
    have hc' : (#(N + 2).divisors : ℝ) ≤ ((N : ℝ) + 2) / 2 + 1 := by
      have h' : (((N + 2) / 2 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / 2 := Nat.cast_div_le
      have : (#(N + 2).divisors : ℝ) ≤ (((N + 2) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hc
      push_cast at h'; linarith
    have hs' : (sigma 1 (N + 2) : ℝ) ≤ ((N : ℝ) + 2) * (((N : ℝ) + 2) / 2 + 1) := by
      have : (sigma 1 (N + 2) : ℝ) ≤ (#(N + 2).divisors : ℝ) * ((N + 2 : ℕ) : ℝ) := by exact_mod_cast sle (N + 2)
      push_cast at this; nlinarith
    have hfac : ((N + 2) ! : ℝ) = ((N : ℝ) + 2) * (((N : ℝ) + 1) * N !) := by
      rw [show N + 2 = (N + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    calc _ = (sigma 1 (N + 2) : ℝ) / (((N : ℝ) + 2) * ((N : ℝ) + 1)) := by rw [hfac]; field_simp
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; convert hs' using 1 <;> (try rfl) <;> (try field_simp) <;> ring
  have hb i : (N ! : ℝ) * f (i + 2 + (N + 1)) ≤ (2 / 11) * (1 / 11) ^ i := by
    simp only [f]; set m := i + 2 + (N + 1) with hm
    have hs : (sigma 1 m : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast ssq m
    have hfac : (m ! : ℝ) = (m : ℝ) * (((m : ℝ) - 1) * ((N + (i + 1)) ! : ℝ)) := by
      rw [show m = (N + (i + 1)) + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hineq : (N ! : ℝ) * ((N : ℝ) + 1) ^ (i + 1) ≤ ((N + (i + 1)) ! : ℝ) := by exact_mod_cast Nat.factorial_mul_pow_le_factorial
    have hmr : (m : ℝ) = (i : ℝ) + 2 + ((N : ℝ) + 1) := by rw [hm]; push_cast; ring
    have hm1 : (2 : ℝ) ≤ m - 1 := by rw [hmr]; linarith [show (0 : ℝ) ≤ i by positivity]
    have hF : (0 : ℝ) < (N + (i + 1)) ! := by positivity
    calc (N ! : ℝ) * ((sigma 1 m : ℝ) / m !)
        ≤ (N ! : ℝ) * ((m : ℝ) * m / m !) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by positivity)) hNf.le
      _ = ((m : ℝ) / (m - 1)) * ((N ! : ℝ) / (N + (i + 1)) !) := by
          rw [hfac]; have : (m : ℝ) - 1 ≠ 0 := by linarith
          field_simp
      _ ≤ 2 * (1 / ((N : ℝ) + 1) ^ (i + 1)) := mul_le_mul ((div_le_iff₀ (by linarith)).2 (by linarith)) ((div_le_div_iff₀ hF (by positivity)).2 (by linarith)) (by positivity) (by norm_num)
      _ ≤ 2 * (1 / 11 ^ (i + 1)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith) _)) (by norm_num)
      _ = (2 / 11) * (1 / 11) ^ i := by rw [one_div_pow, pow_succ]; field_simp
  have h3 : (N ! : ℝ) * ∑' i, f (i + 2 + (N + 1)) ≤ 1 / 5 := by
    rw [← tsum_mul_left]
    have hgeo : Summable (fun i : ℕ => (2 / 11 : ℝ) * (1 / 11) ^ i) := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs1 : Summable (fun i => (N ! : ℝ) * f (i + 2 + (N + 1))) := (((summable_nat_add_iff 1).2 hs0).congr fun i => congrArg f (by omega)).mul_left _
    calc ∑' i, (N ! : ℝ) * f (i + 2 + (N + 1)) ≤ ∑' i : ℕ, (2 / 11 : ℝ) * (1 / 11) ^ i := hs1.tsum_le_tsum hb hgeo
      _ = 1 / 5 := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hN1 : 1 / ((N : ℝ) + 1) ≤ 1 / 12 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hN2 : 3 / (2 * ((N : ℝ) + 1)) ≤ 1 / 8 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hrest0 : 0 ≤ ∑' i, f (i + 2 + (N + 1)) := tsum_nonneg fun i => hf0 _
  have hlow : 1 < (N ! : ℝ) * R := by
    rw [hR0, mul_add, mul_add, h1]
    linarith [mul_nonneg hNf.le (hf0 (N + 2)), mul_nonneg hNf.le hrest0, show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  have hupp : (N ! : ℝ) * R < 2 := by rw [hR0, mul_add, mul_add, h1]; linarith
  rw [hR] at hlow hupp
  have : (1 : ℤ) < z1 - z2 := by exact_mod_cast hlow
  have : z1 - z2 < 2 := by exact_mod_cast hupp
  omega
