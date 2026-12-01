import OMAStatements.S_mo_433512

namespace OMA.W433512

open Filter

lemma tend_half {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) :
    Tendsto (fun s : ℝ => c ^ (s / 2)) atTop (nhds 0) :=
  (tendsto_rpow_atTop_of_base_lt_one c (by linarith) h1).comp
    (tendsto_id.atTop_div_const two_pos)

lemma zeta_re (s : ℝ) (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' k : ℕ, (1 / ((k : ℝ) + 1)) ^ s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  have : ∀ k : ℕ, (1 / ((k : ℂ) + 1) ^ (s : ℂ)) = (((1 / ((k : ℝ) + 1)) ^ s : ℝ) : ℂ) := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have e1 : (1 / ((k : ℝ) + 1)) ^ s = 1 / ((k : ℝ) + 1) ^ s := by
      rw [one_div, Real.inv_rpow hk, ← one_div]
    rw [e1]
    push_cast
    rw [Complex.ofReal_cpow hk]
    push_cast
    rfl
  simp_rw [this]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

lemma zeta_tend : Tendsto (fun s : ℝ => (riemannZeta (s : ℂ)).re) atTop (nhds 1) := by
  have key : Tendsto (fun s : ℝ => ∑' k : ℕ, (1 / ((k : ℝ) + 1)) ^ s) atTop
      (nhds (∑' k : ℕ, if k = 0 then (1 : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ (2 : ℝ))
      ?_ ?_ ?_
    · have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow (p := 2) |>.mpr one_lt_two)
      refine h.congr ?_
      intro k
      rw [Real.rpow_two]
      push_cast
      rw [one_div_pow]
    · intro k
      by_cases hk : k = 0
      · subst hk
        simp
      · simp only [hk, if_false]
        apply tendsto_rpow_atTop_of_base_lt_one
        · have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        · rw [div_lt_one (by positivity)]
          have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
          linarith
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs k
      have h0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ k := by positivity
        linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
      exact Real.rpow_le_rpow_of_exponent_ge h0 h1 hs
  rw [tsum_ite_eq] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  exact (zeta_re s hs).symm

lemma term_tend (n i : ℕ) (hi : 2 ≤ i) :
    Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s *
        ((Nat.primeCounting (n / i) : ℝ) + OMA.S_mo_433512.e s i)) atTop
      (nhds (if i ∈ i.primeFactors then (1 : ℝ) else 0)) := by
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hb0 : (0 : ℝ) ≤ 1 / (i : ℝ) := by positivity
  have hb1 : 1 / (i : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hfun : ∀ s : ℝ, 1 / (i : ℝ) ^ s *
        ((Nat.primeCounting (n / i) : ℝ) + OMA.S_mo_433512.e s i) =
      ((1 / (i : ℝ)) ^ (s / 2)) ^ 2 * (Nat.primeCounting (n / i) : ℝ) +
        ∑ q ∈ i.primeFactors, ((1 / (i : ℝ)) ^ (s / 2) - (1 / (i : ℝ) * q) ^ (s / 2)) ^ 2 := by
    intro s
    have h1 : 1 / (i : ℝ) ^ s = ((1 / (i : ℝ)) ^ (s / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb0, one_div, one_div, ← Real.inv_rpow (by positivity)]
      congr 1
      push_cast
      ring
    rw [h1, mul_add, OMA.S_mo_433512.e, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [Real.mul_rpow hb0 (by positivity)]
    ring
  simp_rw [hfun]
  have hA : Tendsto (fun s : ℝ => ((1 / (i : ℝ)) ^ (s / 2)) ^ 2 * (Nat.primeCounting (n / i) : ℝ))
      atTop (nhds 0) := by
    have := ((tend_half hb0 hb1).pow 2).mul_const (Nat.primeCounting (n / i) : ℝ)
    simpa using this
  have hB : Tendsto (fun s : ℝ => ∑ q ∈ i.primeFactors,
        ((1 / (i : ℝ)) ^ (s / 2) - (1 / (i : ℝ) * q) ^ (s / 2)) ^ 2) atTop
      (nhds (∑ q ∈ i.primeFactors, if q = i then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ ?_
    intro q hq
    by_cases hqi : q = i
    · subst hqi
      have hone : (1 / (q : ℝ) * q) = 1 := by
        field_simp
      simp only [hone, Real.one_rpow, if_true]
      have := ((tend_half hb0 hb1).sub_const 1).pow 2
      simpa using this
    · simp only [hqi, if_false]
      have hqle : q ≤ i := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      have hqlt : (q : ℝ) < i := by exact_mod_cast lt_of_le_of_ne hqle hqi
      have hc0 : (0 : ℝ) ≤ 1 / (i : ℝ) * q := by positivity
      have hc1 : 1 / (i : ℝ) * q < 1 := by
        rw [one_div_mul_eq_div, div_lt_one (by linarith)]; exact hqlt
      have := ((tend_half hb0 hb1).sub (tend_half hc0 hc1)).pow 2
      simpa using this
  have := hA.add hB
  rw [Finset.sum_ite_eq', zero_add] at this
  exact this

end OMA.W433512

theorem OMA.solution : type_of% @OMA.S_mo_433512.main := by
  intro n _
  have hz := OMA.W433512.zeta_tend
  have hpre : Filter.Tendsto (fun s : ℝ => 1 / (2 * (riemannZeta (s : ℂ)).re - 1)) Filter.atTop
      (nhds 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).div ((hz.const_mul 2).sub_const 1) (by norm_num)
    convert this using 2 <;> norm_num
  have hsum := tendsto_finsetSum (Finset.Icc 2 n)
    (fun i hi => OMA.W433512.term_tend n i (Finset.mem_Icc.mp hi).1)
  have := hpre.mul hsum
  convert this using 2
  rw [one_mul, Finset.sum_boole, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.two_le, by omega⟩, h2, dvd_rfl, by have := h2.two_le; omega⟩
  · rintro ⟨⟨_, h1⟩, h2, _⟩
    exact ⟨by omega, h2⟩
