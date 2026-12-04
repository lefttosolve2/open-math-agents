import OMAStatements.S_mo_453452


namespace OMA.X_mo_453452
open OMA.S_mo_453452 PowerSeries Filter Topology

theorem coeff_pow_p (p : ℕ) [hp : Fact p.Prime] (f : PowerSeries (ZMod p)) (n : ℕ) :
    coeff n (f ^ p) = if p ∣ n then coeff (n / p) f else 0 := by
  have h1 : coeff n (f ^ p) = coeff n ((trunc (n + 1) (f ^ p) : PowerSeries (ZMod p))) :=
    (coeff_coe_trunc_of_lt (Nat.lt_succ_self n)).symm
  rw [h1, ← trunc_trunc_pow, Polynomial.coeff_coe, coeff_trunc, if_pos (Nat.lt_succ_self n)]
  have h2 : ((trunc (n + 1) f : PowerSeries (ZMod p)) ^ p) =
      (((trunc (n + 1) f) ^ p : Polynomial (ZMod p)) : PowerSeries (ZMod p)) := by
    push_cast; rfl
  rw [h2, Polynomial.coeff_coe, ← Polynomial.map_frobenius_expand p, ZMod.frobenius_zmod,
    Polynomial.map_id, Polynomial.coeff_expand hp.out.pos, coeff_trunc]
  split_ifs with h3 h4
  · rfl
  · exact absurd (Nat.lt_succ_of_le (Nat.div_le_self n p)) h4
  · rfl

theorem coeff_prod (p : ℕ) [hp : Fact p.Prime] (f : PowerSeries (ZMod p)) (n : ℕ) :
    coeff n ((∑ j ∈ Finset.range p, (X : PowerSeries (ZMod p)) ^ j) * f ^ p) =
      coeff (n / p) f := by
  have pp := hp.out.pos
  rw [Finset.sum_mul, map_sum]
  simp_rw [coeff_X_pow_mul', coeff_pow_p]
  rw [Finset.sum_eq_single (n % p)]
  · have e1 := Nat.div_add_mod n p
    have e2 : n - n % p = p * (n / p) := by omega
    rw [if_pos (Nat.mod_le n p), e2, if_pos (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ pp]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    split_ifs with h1 h2
    · exfalso; apply hne
      obtain ⟨c, hc⟩ := h2
      rw [show n = j + p * c by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_range.2 (Nat.mod_lt n pp)) h

theorem asymp (u v : ℕ → ℝ) (C l : ℝ) (h : ∀ N, |u N - v N| ≤ C)
    (hv : Tendsto (fun N : ℕ => v N / N) atTop (𝓝 l)) :
    Tendsto (fun N : ℕ => u N / N) atTop (𝓝 l) := by
  have h0 : Tendsto (fun N : ℕ => (u N - v N) / N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) (tendsto_const_div_atTop_nhds_zero_nat C)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (h N) (Nat.cast_nonneg _)
  have := h0.add hv
  rw [zero_add] at this
  refine this.congr (fun N => ?_)
  rw [← add_div]; ring_nf

theorem tend_one : Tendsto (fun N : ℕ => (N : ℝ) / N) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : (N : ℝ) ≠ 0 := by positivity
  rw [div_self this]

theorem main' : ∀ (p : ℕ), p.Prime → ∀ f g : PowerSeries (ZMod p),
    Equidistributed f → Equidistributed g →
    g = (∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ (p - 1) →
    Equidistributed (f * g) := by
  intro p hp f g hf _ hg a
  have : Fact p.Prime := ⟨hp⟩
  have pp := hp.pos
  have hfg : ∀ n, coeff n (f * g) = coeff (n / p) f := by
    intro n
    have e : f * g = (∑ j ∈ Finset.range p, (X : PowerSeries (ZMod p)) ^ j) * f ^ p := by
      rw [hg, ← pow_sub_one_mul hp.ne_zero]; ring
    rw [e, coeff_prod]
  set c : ℕ → ℝ := fun M => countValue f a M with hcdef
  have hF : ∀ N, countValue (f * g) a N =
      ∑ i ∈ Finset.range N, if coeff (i / p) f = a then (1 : ℝ) else 0 := by
    intro N; unfold countValue; simp_rw [hfg]
  have hmul : ∀ M, countValue (f * g) a (p * M) = p * c M := by
    intro M
    induction M with
    | zero => simp [hcdef, countValue]
    | succ M ih =>
      rw [show p * (M + 1) = p * M + p by ring, hF, Finset.sum_range_add, ← hF, ih]
      have : ∀ i ∈ Finset.range p, (if coeff ((p * M + i) / p) f = a then (1 : ℝ) else 0) =
          if coeff M f = a then 1 else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [show (p * M + i) / p = M by
          rw [Nat.add_comm, Nat.add_mul_div_left _ _ pp, Nat.div_eq_of_lt hi, zero_add]]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [hcdef, countValue, Finset.sum_range_succ]
      ring
  have mono : ∀ N₁ N₂, N₁ ≤ N₂ → countValue (f * g) a N₁ ≤ countValue (f * g) a N₂ := by
    intro N₁ N₂ h
    unfold countValue
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h)
    intro i _ _; split_ifs <;> norm_num
  have csucc : ∀ M, c (M + 1) ≤ c M + 1 := by
    intro M; simp only [hcdef, countValue, Finset.sum_range_succ]
    split_ifs <;> norm_num
  have c0 : ∀ M, 0 ≤ c M := by
    intro M; simp only [hcdef, countValue]
    apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num
  have bound : ∀ N, |countValue (f * g) a N - p * c (N / p)| ≤ p := by
    intro N
    have e1 := Nat.div_add_mod N p
    have l1 : p * (N / p) ≤ N := Nat.mul_div_le N p
    have l2 : N ≤ p * (N / p + 1) := by have := Nat.mod_lt N pp; rw [mul_add]; omega
    have a1 := mono _ _ l1
    have a2 := mono _ _ l2
    rw [hmul] at a1 a2
    have a3 := csucc (N / p)
    have pR : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> nlinarith
  apply asymp _ (fun N => p * c (N / p)) p _ bound
  -- p * c (N/p) / N → 1/p
  have hdiv : Tendsto (fun N : ℕ => N / p) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * p, fun N hN => (Nat.le_div_iff_mul_le pp).2 hN⟩
  have hc : Tendsto (fun N : ℕ => c (N / p) / ((N / p : ℕ) : ℝ)) atTop (𝓝 (1 / (p : ℝ))) :=
    (hf a).comp hdiv
  have hr : Tendsto (fun N : ℕ => (p * (N / p : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    apply asymp _ (fun N => (N : ℝ)) p 1 _ tend_one
    intro N
    have e1 := Nat.div_add_mod N p
    have := Nat.mod_lt N pp
    have e2 : (p : ℝ) * ((N / p : ℕ) : ℝ) + ((N % p : ℕ) : ℝ) = N := by exact_mod_cast e1
    have e3 : ((N % p : ℕ) : ℝ) < p := by exact_mod_cast this
    have e4 : (0 : ℝ) ≤ ((N % p : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have := hc.mul hr
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop p] with N hN
  have h1 : 1 ≤ N / p := (Nat.le_div_iff_mul_le pp).2 (by omega)
  have h2 : ((N / p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N / p ≠ 0 by omega)
  have h3 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  show c (N / p) / ((N / p : ℕ) : ℝ) * ((p : ℝ) * ((N / p : ℕ) : ℝ) / N) = p * c (N / p) / N
  field_simp

end OMA.X_mo_453452

theorem OMA.solution : type_of% @OMA.S_mo_453452.main := by
  exact OMA.X_mo_453452.main'
