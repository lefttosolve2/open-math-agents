import OMAStatements.S_mo_434018

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by ext x; simp; omega
  have hdiv : ∀ m ∈ Finset.Icc 1 N,
      ∑ d ∈ Finset.Icc 1 N with d ∣ m, (moebius d : ℤ) = if m = 1 then 1 else 0 := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    have e : (Finset.Icc 1 N).filter (· ∣ m) = m.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, hd⟩; exact ⟨hd, by omega⟩
      · rintro ⟨hd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hm'.2⟩, hd⟩
    rw [e, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  have part1 : ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
    have e1 : ∀ n, ((N / n : ℕ) : ℤ) = ∑ m ∈ Finset.Icc 1 N, if n ∣ m then 1 else 0 := by
      intro n
      rw [Finset.sum_boole, hI, Nat.Ioc_filter_dvd_card_eq_div]
    simp_rw [e1, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun m hm => (Finset.sum_filter _ _).symm.trans (hdiv m hm)),
      Finset.sum_ite_eq']
    simp only [Finset.mem_Icc, le_refl, true_and, if_pos hN]
  refine ⟨part1, ?_⟩
  set S := ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ) with hS
  set T := ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n) with hT
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have key : (N : ℝ) * S = 1 + T := by
    have hcast : ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) part1
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] using this
    rw [← hcast, hS, hT, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast this
    have hdm : (N : ℝ) = n * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N n).symm
    conv_lhs => rw [hdm]
    have hinv : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn0.ne'
    calc ((n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ)) * (((moebius n : ℤ) : ℝ) / n)
        = ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) * ((n : ℝ) * (n : ℝ)⁻¹) +
            ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n) := by ring
      _ = _ := by rw [hinv, mul_one]
  have hTb : |T| ≤ N - 1 := by
    calc |T| ≤ ∑ n ∈ Finset.Icc 1 N, |((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 - 1 / (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          have hn1 := (Finset.mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
          have hmod : ((N % n : ℕ) : ℝ) ≤ n - 1 := by
            have := Nat.mod_lt N (by omega : n > 0)
            have h' : N % n + 1 ≤ n := this
            have : ((N % n + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h'
            push_cast at this
            linarith
          have hmu : |((moebius n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N % n : ℕ) : ℝ) / n)]
          calc |((moebius n : ℤ) : ℝ)| * (((N % n : ℕ) : ℝ) / n) ≤ 1 * (((N % n : ℕ) : ℝ) / n) :=
                mul_le_mul_of_nonneg_right hmu (by positivity)
            _ ≤ 1 - 1 / (n : ℝ) := by
                rw [one_mul, div_le_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne']
                linarith
      _ = N - ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) := by
          rw [Finset.sum_sub_distrib]; simp
      _ ≤ N - 1 := by
          have := Finset.single_le_sum (f := fun n : ℕ => 1 / (n : ℝ))
            (fun i _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
          simp only [Nat.cast_one, div_one] at this
          linarith
  have h1 : |(N : ℝ) * S| ≤ N := by
    rw [key]
    calc |1 + T| ≤ |(1 : ℝ)| + |T| := abs_add_le _ _
      _ ≤ N := by rw [abs_one]; linarith
  rw [abs_mul, abs_of_pos hNpos] at h1
  exact le_of_mul_le_mul_left (by linarith) hNpos
