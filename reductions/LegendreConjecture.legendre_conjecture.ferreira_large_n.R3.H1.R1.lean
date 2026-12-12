import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3

/- A periodic weight for the first-half survivor bound
Credit: @Cameron64

The weight is 1 except on multiples of 5, where it is -4. Summing it over
cofactors of all prime powers produces a difference of two log-factorial
increments with main term n log 5. The weight sums to zero in every five consecutive positions. This permits
removing primes through n^(19/20) and all proper prime powers, including
squares of large primes after switching to their complementary factors.
H2 retains only the signed contribution on the specified mixed cofactors.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H1_R1
open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction

theorem double_sum_as_divisors (n : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p)
    (v f : ℕ → ℝ) :
    (∑ p ∈ P, v p * ∑ q ∈ Ioc (n^2 / p) ((n^2 + n) / p), f q) =
      ∑ m ∈ Ioc (n^2) (n^2 + n), ∑ p ∈ P.filter (fun p => p ∣ m), v p * f (m/p) := by
  let I := Ioc (n^2) (n^2+n)
  calc
    _ = ∑ p ∈ P, ∑ m ∈ I.filter (fun m => p ∣ m), v p * f (m/p) := by
      apply sum_congr rfl
      intro p hpP
      have pos := hp p hpP
      rw [mul_sum]
      apply sum_nbij' (fun q => q*p) (fun m => m/p)
      · intro q hq
        obtain ⟨lo, hi⟩ := mem_Ioc.mp hq
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul pos).mp lo,
          (Nat.le_div_iff_mul_le pos).mp hi⟩, dvd_mul_left p q⟩
      · intro m hm
        obtain ⟨hmI, hdvd⟩ := mem_filter.mp hm
        obtain ⟨lo, hi⟩ := mem_Ioc.mp hmI
        have eq := Nat.div_mul_cancel hdvd
        exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul pos).mpr (by rwa [eq]),
          (Nat.le_div_iff_mul_le pos).mpr (by rwa [eq])⟩
      · intro q _
        exact Nat.mul_div_cancel q pos
      · intro m hm
        exact Nat.div_mul_cancel (mem_filter.mp hm).2
      · intro q _
        simp only [Nat.mul_div_cancel q pos]
    _ = _ := by
      simp_rw [sum_filter]
      exact sum_comm

theorem mixed_cofactor_mem {Y m a d : ℕ} (hm : 1 < m) (hY : m ≤ Y)
    (had : a*d = m) (hsmall : m.minFac^3 ≤ Y) (hlarge : Y < d.minFac^3) :
    a ∈ ((Icc 2 Y).filter (fun a => a ^ 3 ≤ Y ^ 2 ∧ (a ^ 3 ≤ Y ∨ ¬ a.Prime))) := by
  have hmpos : 0 < m := by omega
  have hYpos : 0 < Y := by omega
  have hdpos : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    simp_all
  have ha2 : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp_all
    omega
  have ha_le_m : a ≤ m := Nat.le_of_dvd hmpos ⟨d,had.symm⟩
  have hprime := Nat.minFac_prime (by omega : m ≠ 1)
  have hnot : ¬ m.minFac ∣ d := by
    intro hd
    have h := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hprime.two_le hd) 3
    omega
  have hpa : m.minFac ∣ a := by
    have hdiv : m.minFac ∣ a * d := by rw [had]; exact Nat.minFac_dvd m
    exact (hprime.dvd_mul.mp hdiv).resolve_right hnot
  have hd3 := Nat.pow_le_pow_left (Nat.minFac_le hdpos) 3
  have hacube : a^3 ≤ Y^2 := by
    have hmult : a^3 * Y ≤ Y^2 * Y := calc
      a^3 * Y ≤ a^3 * d^3 := Nat.mul_le_mul_left _ (by omega)
      _ = m^3 := by rw [← mul_pow, had]
      _ ≤ Y^3 := Nat.pow_le_pow_left hY _
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hmult hYpos
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨ha2,ha_le_m.trans hY⟩, hacube, ?_⟩
  by_cases ha : a.Prime
  · left
    rwa [← (Nat.prime_dvd_prime_iff_eq hprime ha).mp hpa]
  · exact Or.inr ha

private theorem log_window_upper {n : ℕ} (hn : 2 ≤ n) (hD : 2000 ≤ Nat.log 2 n) :
    Real.log ((n^2+n : ℕ) : ℝ) < (139 / 100 : ℝ) * Nat.log 2 n := by
  let D := Nat.log 2 n
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hDn : (2000:ℝ) ≤ D := by exact_mod_cast hD
  have upper : (n : ℝ) < 2 ^ (D+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlog := Real.log_lt_log hnpos upper
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hYn : ((n^2+n : ℕ) : ℝ) ≤ 2 * (n : ℝ)^2 := by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hn_one) hnpos.le]
  have hY : Real.log ((n^2+n : ℕ) : ℝ) ≤ Real.log 2 + 2 * Real.log n := by
    have h := Real.log_le_log (by positivity : 0 < ((n^2+n : ℕ) : ℝ)) hYn
    simpa only [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (n:ℝ)^2 ≠ 0),
      Real.log_pow, Nat.cast_ofNat] using h
  have htwo : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
  have hcoeff : 0 < 2 * (D:ℝ) + 3 := by positivity
  calc
    Real.log ((n^2+n : ℕ) : ℝ) < (2*(D:ℝ)+3)*Real.log 2 := by linarith
    _ < (2*(D:ℝ)+3)*(694/1000) := mul_lt_mul_of_pos_left htwo hcoeff
    _ < (139/100 : ℝ)*D := by linarith

private theorem eventually_log_ge (k : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, k ≤ Nat.log 2 n := by
  filter_upwards [Filter.eventually_ge_atTop (2^k : ℕ), Filter.eventually_ge_atTop (1 : ℕ)]
    with n hn hnpos
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.ne_of_gt hnpos)).mpr hn

theorem periodic_comparison (n : ℕ) :
    (∑ d ∈ (Icc 1 (n^2+n)).filter (fun d => d.Prime ∧ n^2+n < d^3 ∧ n^19 < d^20),
    ArithmeticFunction.vonMangoldt d *
      ∑ a ∈ Ioc (n^2/d) ((n^2+n)/d), ((1:ℝ) - if 5 ∣ a then 5 else 0)) -
    (∑ d ∈ (Icc 1 (n^2+n)).filter (fun d => d.Prime ∧ n^2+n < d^3 ∧ n^19 < d^20),
    ArithmeticFunction.vonMangoldt d *
      ∑ a ∈ Ioc (n^2/d) ((n^2+n)/d),
        if a ∈ (Icc 2 (n^2+n)).filter (fun a =>
            a^3 ≤ (n^2+n)^2 ∧ (a^3 ≤ n^2+n ∨ ¬ a.Prime))
        then ((1:ℝ) - if 5 ∣ a then 5 else 0) else 0) ≤
      (((Ioc (n^2) (n^2+n)).filter (fun m => n^2+n < m.minFac^3)).card : ℝ) *
        Real.log ((n^2+n : ℕ) : ℝ) := by
  let Y := n^2+n
  let I := Ioc (n^2) Y
  let P := (Icc 1 Y).filter (fun d => d.Prime ∧ Y < d^3 ∧ n^19 < d^20)
  let K := fun a : ℕ => (1:ℝ) - if 5 ∣ a then 5 else 0
  let g := fun a => if a ∈ ((Icc 2 Y).filter (fun a => a ^ 3 ≤ Y ^ 2 ∧ (a ^ 3 ≤ Y ∨ ¬ a.Prime))) then K a else 0
  have hpos (d : ℕ) (hd : d ∈ P) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hlocal (m : ℕ) (hm : m ∈ I) :
      (∑ d ∈ P.filter (fun d => d ∣ m), Λ d * K (m/d)) -
      (∑ d ∈ P.filter (fun d => d ∣ m), Λ d * g (m/d)) ≤
        if Y < m.minFac^3 then Real.log Y else 0 := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
    have hm2 : 1 < m := by
      by_cases hn : n = 0
      · simp [Y, hn] at hhi hlo
        omega
      · have hX : 0 < n^2 := pow_pos (Nat.pos_of_ne_zero hn) _
        omega
    rw [← sum_sub_distrib]
    by_cases h : Y < m.minFac^3
    · rw [if_pos h]
      calc
        _ ≤ ∑ d ∈ P.filter (fun d => d ∣ m), Λ d := by
          refine sum_le_sum fun d _ => ?_
          have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
          unfold g K
          split_ifs <;> linarith
        _ ≤ ∑ d ∈ m.divisors, Λ d := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
          exact fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,by omega⟩
        _ ≤ Real.log Y := by
          rw [vonMangoldt_sum]
          exact Real.log_le_log (by positivity) (by exact_mod_cast hhi)
    · rw [if_neg h]
      refine le_of_eq (sum_eq_zero ?_)
      intro d hd
      obtain ⟨hP, hdvd⟩ := mem_filter.mp hd
      have ha := mixed_cofactor_mem hm2 hhi (Nat.div_mul_cancel hdvd)
        (not_lt.mp h) (by
          obtain ⟨hdp,hdcube,_⟩ := (mem_filter.mp hP).2
          rwa [hdp.minFac_eq])
      simp only [g, if_pos ha, sub_self]
  have ht := sum_le_sum hlocal
  rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at ht
  rw [double_sum_as_divisors n P hpos, double_sum_as_divisors n P hpos]
  exact ht

/-- Total signed mass for primes above the two power cutoffs. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop,
  (159/100:ℝ) * n ≤ (∑ d ∈ (Icc 1 (n^2+n)).filter (fun d => d.Prime ∧ n^2+n < d^3 ∧ n^19 < d^20),
    ArithmeticFunction.vonMangoldt d *
      ∑ a ∈ Ioc (n^2/d) ((n^2+n)/d), ((1:ℝ) - if 5 ∣ a then 5 else 0))

/-- A signed upper estimate on the short cofactor windows for mixed products. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  (∑ d ∈ (Icc 1 (n^2+n)).filter (fun d => d.Prime ∧ n^2+n < d^3 ∧ n^19 < d^20),
    ArithmeticFunction.vonMangoldt d *
      ∑ a ∈ Ioc (n^2/d) ((n^2+n)/d),
        if a ∈ (Icc 2 (n^2+n)).filter (fun a =>
            a^3 ≤ (n^2+n)^2 ∧ (a^3 ≤ n^2+n ∨ ¬ a.Prime))
        then ((1:ℝ) - if 5 ∣ a then 5 else 0) else 0) ≤ (20/100:ℝ) * n

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3.H1 := by
  intro hb he
  unfold H1 at hb
  unfold H2 at he
  filter_upwards [hb, he, Filter.eventually_ge_atTop (2 : ℕ), eventually_log_ge 2000]
    with n hb he hn hD
  let C := ((Ioc (n^2) (n^2+n)).filter (fun m => n^2+n < m.minFac^3)).card
  let D := Nat.log 2 n
  have hupper := log_window_upper hn hD
  change Real.log ((n^2+n : ℕ) : ℝ) < (139 / 100 : ℝ) * D at hupper
  have lower : (139/100 : ℝ) * n ≤ (C:ℝ) * Real.log ((n^2+n : ℕ):ℝ) := by
    apply le_trans _ (periodic_comparison n)
    linarith
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hC : 0 < (C:ℝ) := by
    by_contra! hz
    have hz' : (C:ℝ) = 0 := le_antisymm hz (by positivity)
    rw [hz',zero_mul] at lower
    linarith
  change n/D < C
  by_contra! hle
  have hprod : (C:ℝ) * (D:ℝ) ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right D hle).trans (Nat.div_mul_le_self n D)
  have hstrict := mul_lt_mul_of_pos_left hupper hC
  linarith

end OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H1_R1
