import OMAReductions.R_oeis_a201267_R1

/-!
The denominator of each reciprocal sum divides the least common multiple of all
allowed terms. The continued fraction gives an exponential lower bound on this
denominator in the number of steps. A Chebyshev bound compares their logarithms.

Credit: @rongou
-/

namespace OMA.EgyptCfGrowth

open OMA.S_oeis_a201267 OMA.R_oeis_a201267_R1 Finset

private theorem step_length {a b : ℕ} (hb : 0 < b) : (cf a b).length = (cf b (a%b)).length + 1 := by
  cases b with | zero => omega | succ b => rw [cf]; rfl

/-- The two coordinates in a Euclidean expansion dominate successive Fibonacci numbers. -/
theorem cf_fib_pair (a b : ℕ) (hb : 0 < b) (hlt : b < a) :
    Nat.fib ((cf a b).length+1) ≤ b ∧ Nat.fib ((cf a b).length+2) ≤ a := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    rw [step_length hb]
    by_cases hr : a%b=0
    · rw [hr]; simp [cf, Nat.fib_add_two]; omega
    · have hlt' := Nat.mod_lt a hb
      obtain ⟨h1,h2⟩ := ih (a%b) hlt' b (Nat.pos_of_ne_zero hr) hlt'
      have hq : 1 ≤ a/b := (Nat.one_le_div_iff hb).mpr hlt.le
      have hba : b + a%b ≤ a := by
        have hmul := Nat.mul_le_mul_right b hq
        have he := Nat.div_add_mod a b
        rw [Nat.mul_comm b] at he
        omega
      refine ⟨h2, ?_⟩
      rw [Nat.fib_add_two]; change Nat.fib ((cf b (a%b)).length+1) + Nat.fib ((cf b (a%b)).length+2) ≤ a; omega

private theorem fib_pow_two (k : ℕ) : 2^k ≤ Nat.fib (2*k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega, Nat.fib_add_two, pow_succ]
    have h := Nat.fib_le_fib_succ (n := 2*k+1)
    omega

theorem denom_power {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : 2^((cf a b).length/2) ≤ b := by
  rcases h.eq_or_lt with h|h
  · subst a; rw [step_length hb,Nat.mod_self]; simpa [cf] using (show 1 ≤ b by omega)
  · apply (fib_pow_two _).trans
    apply (Nat.fib_mono (show 2*((cf a b).length/2)+1 ≤ (cf a b).length+1 by omega)).trans
    exact (cf_fib_pair a b hb h).1

private theorem a_succ_eq (j : ℕ) : a (j+1) = (st j).1 := by simp [a]

private theorem den_dvd_lcm (j M : ℕ) (hm : ∀ i ≤ j, (st i).1 ≤ M) : (st j).2.den ∣ Nat.lcmUpto M := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    have hk := (state_spec (j+1)).2.1
    have hsmall := hm (j+1) le_rfl
    have hd : (st (j+1)).1 ∣ Nat.lcmUpto M :=
      Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hk,hsmall⟩)
    have d1 := ih (fun i hi => hm i (by omega))
    have d2 := Rat.add_den_dvd_lcm (st j).2 (1/((st (j+1)).1:ℚ))
    rw [one_div, Rat.inv_natCast_den_of_pos (by omega)] at d2
    change ((st j).2 + 1/((st (j+1)).1:ℚ)).den ∣ _
    simpa only [one_div] using d2.trans (Nat.lcm_dvd d1 hd)

/-- Every prefix of n reciprocal denominators contains one at least (n-1)/16. -/
theorem prefix_growth (j M : ℕ) (hm : ∀ i ≤ j, (st i).1 ≤ M) : j+1 ≤ 16*M+1 := by
  set x := (st j).2
  obtain ⟨hx,_,hlen⟩ := state_spec j
  change 1 ≤ x at hx
  change (cfQ x).length = j+1 at hlen
  have hb := x.den_pos
  have hnum : (x.num.natAbs:ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (by linarith))
  have hxq : (x.num.natAbs:ℚ)/x.den = x := by
    calc
      _ = (x.num:ℚ)/x.den := congrArg (fun t : ℚ => t / x.den) (by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) hnum)
      _ = x := x.num_div_den
  have hab : x.den ≤ x.num.natAbs := by
    rw [← hxq] at hx
    have := (le_div_iff₀ (show 0 < (x.den:ℚ) by positivity)).mp hx
    exact_mod_cast (by simpa using this : (x.den:ℚ) ≤ x.num.natAbs)
  have hf := denom_power hb hab
  change (cf x.num.natAbs x.den).length = j+1 at hlen
  rw [hlen] at hf
  have hu := Nat.le_of_dvd (Nat.lcmUpto_pos M) (den_dvd_lcm j M hm)
  have hlog := Real.log_le_log (show 0 < (2:ℝ)^((j+1)/2) by positivity)
    (show (2:ℝ)^((j+1)/2) ≤ Nat.lcmUpto M by exact_mod_cast hf.trans hu)
  rw [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at hlog
  have hpsi := Chebyshev.psi_le_const_mul_self (x := (M:ℝ)) (by positivity)
  have h4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num
  rw [h4] at hpsi
  have hh : (2*Real.log 2+4) ≤ 8*Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hfinal : (((j+1)/2:ℕ):ℝ) * Real.log 2 ≤ (8*M)*Real.log 2 := by
    calc
      _ ≤ _ := hlog.trans hpsi
      _ ≤ (8*Real.log 2)*M := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have hc : (j+1)/2 ≤ 8*M := by
    exact_mod_cast (le_of_mul_le_mul_right hfinal (Real.log_pos (by norm_num : (1:ℝ) < 2)))
  omega

/-- Arbitrarily late individual terms grow at least linearly along a subsequence. -/
theorem late_linear (N : ℕ) : ∃ i ≥ N, i ≤ 16*a i+1 ∧ 1 ≤ i := by
  let first := (range (N+1)).sup (fun i => (st i).1)
  let j := N + 16*first+2
  let s := range (j+1)
  have hne : s.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨i,hi,himax⟩ := exists_mem_eq_sup s hne (fun i => (st i).1)
  have hmax : ∀ t ≤ j, (st t).1 ≤ (st i).1 := fun t ht =>
    himax ▸ le_sup (s := s) (f := fun i => (st i).1) (mem_range.mpr (by omega))
  have hh := prefix_growth j (st i).1 hmax
  have hij := mem_range.mp hi
  have hiN : N < i := by
    by_contra! h
    have hfirst : (st i).1 ≤ first := le_sup (s := range (N+1)) (f := fun i => (st i).1) (mem_range.mpr (by omega))
    dsimp [j] at hh
    omega
  exact ⟨i+1,by omega,by rw [a_succ_eq]; omega,by omega⟩

/-- Infinitely late logarithmic growth exponents reach every value below one. -/
theorem large_log_exponents (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, 2 ≤ n ∧ 1-ε ≤ Real.log (a n : ℝ) / Real.log (n : ℝ) :=
  log_peaks late_linear ε hε N

end OMA.EgyptCfGrowth

theorem OMA.solution : OMA.R_oeis_a201267_R1.H1 := OMA.EgyptCfGrowth.late_linear
