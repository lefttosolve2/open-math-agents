import OMAReductions.R_oeis_a309229_R1

-- Step oeis-a309229.R1.H2: hypothesis H2 of reduction oeis-a309229.R1
-- Credit: @josephabickel
-- H2 := (∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 n.factorial, T n k : ℚ) / n.factorial = 1)

open OMA.S_oeis_a309229

private lemma card_filter_dvd_Icc {M d : ℕ} (hd : d ∣ M) (hd0 : 0 < d) :
    ((Finset.Icc 1 M).filter (fun k => d ∣ k)).card = M / d := by
  have hcard : ((Finset.Icc 1 M).filter (fun k => d ∣ k)).card = (Finset.Icc 1 (M / d)).card := by
    symm
    refine Finset.card_bij (fun q _ => d * q) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_Icc] at hq
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d q⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · calc d * q ≤ d * (M / d) := Nat.mul_le_mul_left d hq.2
          _ = M := Nat.mul_div_cancel' hd
    · intro q₁ _ q₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hd0 h
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨q, rfl⟩
      refine ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hq
        have : q = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm]; exact hk.1.2)
  rw [hcard]
  simp

private lemma sum_moebius_divisors {i : ℕ} (hi : 1 ≤ i) :
    ∑ d ∈ i.divisors, (ArithmeticFunction.moebius d : ℤ) = if i = 1 then 1 else 0 := by
  have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) i =
      if i = 1 then 1 else 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
    split_ifs with h
    · subst h; simp
    · exact ArithmeticFunction.one_apply_ne h
  rw [ArithmeticFunction.mul_apply] at h1
  have h2 : ∑ x ∈ i.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ i.divisors, ArithmeticFunction.moebius d := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e => ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [Nat.mem_divisors] at hd
    have hnd : i / d ≠ 0 := by
      have hdle : d ≤ i := Nat.le_of_dvd (by omega) hd.1
      exact Nat.ne_of_gt (Nat.div_pos hdle (Nat.pos_of_dvd_of_pos hd.1 (by omega)))
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hnd]
  exact h2.symm.trans h1

private lemma sum_A191898_mul {i M : ℕ} (hi : 1 ≤ i) (hM : 0 < M) (hiM : i ∣ M) :
    ∑ k ∈ Finset.Icc 1 M, A191898 i k = if i = 1 then (M : ℤ) else 0 := by
  unfold A191898 g
  have hinner : ∀ k ∈ Finset.Icc 1 M,
      ∑ d ∈ (Nat.gcd i k).divisors, (ArithmeticFunction.moebius d : ℤ) * d =
      ∑ d ∈ i.divisors, if d ∣ k then (ArithmeticFunction.moebius d : ℤ) * d else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    have hg0 : Nat.gcd i k ≠ 0 := by
      intro h
      have := (Nat.gcd_eq_zero_iff.mp h).1
      omega
    have hi0 : i ≠ 0 := by omega
    tauto
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hterm : ∀ d ∈ i.divisors,
      ∑ k ∈ Finset.Icc 1 M, (if d ∣ k then (ArithmeticFunction.moebius d : ℤ) * (d : ℤ) else 0) =
      (M : ℤ) * (ArithmeticFunction.moebius d : ℤ) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have hdM : d ∣ M := dvd_trans hd.1 hiM
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_dvd_Icc hdM hd0]
    have hmul : ((M / d : ℕ) : ℤ) * (d : ℤ) = (M : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hdM
    calc ((M / d : ℕ) : ℤ) * ((ArithmeticFunction.moebius d : ℤ) * (d : ℤ))
        = (((M / d : ℕ) : ℤ) * (d : ℤ)) * (ArithmeticFunction.moebius d : ℤ) := by ring
      _ = (M : ℤ) * (ArithmeticFunction.moebius d : ℤ) := by rw [hmul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_moebius_divisors hi]
  split_ifs <;> ring

theorem OMA.solution : OMA.R_oeis_a309229_R1.H2 := by
  intro n hn
  have hsum_int : ∑ k ∈ Finset.Icc 1 n.factorial, T n k = (n.factorial : ℤ) := by
    unfold T
    rw [Finset.sum_comm]
    have hMpos : 0 < n.factorial := Nat.factorial_pos n
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        ∑ k ∈ Finset.Icc 1 n.factorial, A191898 i k = if i = 1 then (n.factorial : ℤ) else 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact sum_A191898_mul hi.1 hMpos (Nat.dvd_factorial hi.1 hi.2)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hn]
  have hsum_q : (∑ k ∈ Finset.Icc 1 n.factorial, (T n k : ℚ)) = (n.factorial : ℚ) := by
    exact_mod_cast hsum_int
  have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hsum_q, div_self hne]
