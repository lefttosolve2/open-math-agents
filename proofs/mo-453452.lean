import OMAStatements.S_mo_453452
import Mathlib

open Filter

/-- Frobenius on power series over `ZMod p`: the coefficients of `f ^ p` are those of `f(X^p)`. -/
theorem mo453452_coeff_pow (p : ℕ) [Fact p.Prime] (f : PowerSeries (ZMod p)) (n : ℕ) :
    PowerSeries.coeff n (f ^ p) = if p ∣ n then PowerSeries.coeff (n / p) f else 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : f ^ p = PowerSeries.map (frobenius (ZMod p) p) (PowerSeries.expand p hp f) :=
    (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod p) p hp (f := f)).symm
  rw [h, PowerSeries.coeff_map, PowerSeries.coeff_expand, frobenius_def, ZMod.pow_card]

/-- Every coefficient of `f` is repeated `p` times in `(1 + X + ... + X^(p-1)) * f^p`. -/
theorem mo453452_coeff_prod (p : ℕ) [Fact p.Prime] (f : PowerSeries (ZMod p)) (n : ℕ) :
    PowerSeries.coeff n ((∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ p)
      = PowerSeries.coeff (n / p) f := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [Finset.sum_mul, map_sum]
  simp only [PowerSeries.coeff_X_pow_mul', mo453452_coeff_pow]
  rw [Finset.sum_eq_single (n % p)]
  · have h1 : n % p ≤ n := Nat.mod_le n p
    have h2 : p ∣ n - n % p := Nat.dvd_sub_mod n
    rw [if_pos h1, if_pos h2, ← Nat.div_eq_sub_mod_div]
  · intro j hj hne
    split_ifs with h1 h2
    · exfalso
      apply hne
      have h3 : j ≡ n [MOD p] := (Nat.modEq_iff_dvd' h1).mpr h2
      have h4 : j % p = n % p := h3
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at h4
      exact h4
    · rfl
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.mod_lt n hp)) h

/-- Summing a sequence in which every term is repeated `p` times. -/
theorem mo453452_count (p : ℕ) (hp : 0 < p) (c : ℕ → ℝ) (M : ℕ) :
    ∀ r : ℕ, r ≤ p →
      ∑ i ∈ Finset.range (p * M + r), c (i / p)
        = (p : ℝ) * ∑ k ∈ Finset.range M, c k + (r : ℝ) * c M := by
  induction M with
  | zero =>
    intro r hr
    simp only [mul_zero, zero_add, Finset.range_zero, Finset.sum_empty]
    have h : ∀ i ∈ Finset.range r, c (i / p) = c 0 := by
      intro i hi
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hr)]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | succ M ih =>
    intro r hr
    have e : p * (M + 1) + r = (p * M + p) + r := by ring
    rw [e, Finset.sum_range_add, ih p le_rfl, Finset.sum_range_succ]
    have h : ∀ x ∈ Finset.range r, c ((p * M + p + x) / p) = c (M + 1) := by
      intro x hx
      have hx' : x < p := lt_of_lt_of_le (Finset.mem_range.mp hx) hr
      rw [show p * M + p + x = x + p * (M + 1) by ring, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt hx', zero_add]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

theorem mo453452_alg (P S M r c : ℝ) (hM : M ≠ 0) (hN : P * M + r ≠ 0) :
    S / M * (1 - r / (P * M + r)) + r / (P * M + r) * c = (P * S + r * c) / (P * M + r) := by
  rw [eq_div_iff hN]
  have h1 : r / (P * M + r) * (P * M + r) = r := div_mul_cancel₀ r hN
  have h2 : S / M * M = S := div_mul_cancel₀ S hM
  linear_combination (c - S / M) * h1 + P * h2

theorem OMA.solution : type_of% @OMA.S_mo_453452.main := by
  intro p hp f g hf _ hg a
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  have hfg : f * g = (∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ p := by
    rw [hg]
    have h : f ^ p = f * f ^ (p - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h]
    ring
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ i, c i = if PowerSeries.coeff i f = a then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hc0 : ∀ i, 0 ≤ c i := by
    intro i
    rw [hc]
    split_ifs <;> norm_num
  have hc1 : ∀ i, c i ≤ 1 := by
    intro i
    rw [hc]
    split_ifs <;> norm_num
  have hS : ∀ M, OMA.S_mo_453452.countValue f a M = ∑ k ∈ Finset.range M, c k := by
    intro M
    unfold OMA.S_mo_453452.countValue
    exact Finset.sum_congr rfl (fun i _ => (hc i).symm)
  have hT : ∀ N, OMA.S_mo_453452.countValue (f * g) a N
      = ∑ i ∈ Finset.range N, c (i / p) := by
    intro N
    unfold OMA.S_mo_453452.countValue
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hfg, mo453452_coeff_prod, hc]
  have hdiv : Tendsto (fun N : ℕ => N / p) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun b => ⟨b * p, fun n hn => ?_⟩)
    exact (Nat.le_div_iff_mul_le hp0).mpr hn
  have hu := (hf a).comp hdiv
  have he : Tendsto (fun N : ℕ => ((N % p : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero (fun N => by positivity) (fun N => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ))
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact_mod_cast (Nat.mod_lt N hp0).le
  have hec : Tendsto (fun N : ℕ => ((N % p : ℕ) : ℝ) / (N : ℝ) * c (N / p)) atTop (nhds 0) := by
    refine squeeze_zero (fun N => ?_) (fun N => ?_) he
    · have h0 : 0 ≤ c (N / p) := hc0 _
      positivity
    · have h0 : 0 ≤ ((N % p : ℕ) : ℝ) / (N : ℝ) := by positivity
      exact mul_le_of_le_one_right h0 (hc1 _)
  have hmain : Tendsto (fun N : ℕ =>
      OMA.S_mo_453452.countValue f a (N / p) / ((N / p : ℕ) : ℝ)
          * (1 - ((N % p : ℕ) : ℝ) / (N : ℝ))
        + ((N % p : ℕ) : ℝ) / (N : ℝ) * c (N / p)) atTop (nhds (1 / (p : ℝ))) := by
    have h := (hu.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub he)).add hec
    have e : (1 / (p : ℝ)) * (1 - 0) + 0 = 1 / (p : ℝ) := by ring
    rw [e] at h
    exact h
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop p] with N hN
  have hM : 0 < N / p := Nat.div_pos hN hp0
  have hcount := mo453452_count p hp0 c (N / p) (N % p) (Nat.mod_lt N hp0).le
  rw [Nat.div_add_mod] at hcount
  rw [hT, hS, hcount]
  have hNr : (N : ℝ) = (p : ℝ) * ((N / p : ℕ) : ℝ) + ((N % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N p).symm
  have hM' : ((N / p : ℕ) : ℝ) ≠ 0 := by positivity
  have hN0 : 0 < N := lt_of_lt_of_le hp0 hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have key := mo453452_alg (p : ℝ) (∑ k ∈ Finset.range (N / p), c k) ((N / p : ℕ) : ℝ)
    ((N % p : ℕ) : ℝ) (c (N / p)) hM' (by rw [← hNr]; exact hN')
  rw [← hNr] at key
  exact key
