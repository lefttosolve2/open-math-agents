import OMAStatements.S_mo_453452

open Filter PowerSeries

namespace OMA_mo_453452

/-- In characteristic `p`, `(f ^ p).coeff m` equals `f.coeff (m / p)` if `p ∣ m`, else `0`. -/
private lemma coeff_pow_prime {p : ℕ} [Fact p.Prime] (f : PowerSeries (ZMod p)) (m : ℕ) :
    (f ^ p).coeff m = if p ∣ m then f.coeff (m / p) else 0 := by
  have hp : p.Prime := Fact.out
  -- Truncate f to degree m, since higher terms don't affect coeff m of f ^ p
  let P : Polynomial (ZMod p) := f.trunc (m + 1)
  have htrunc : ∀ k ≤ m, f.coeff k = P.coeff k := by
    intro k hk
    rw [PowerSeries.coeff_trunc, if_pos (by omega)]
  have hpow_eq : (f ^ p).coeff m = ((P : PowerSeries (ZMod p)) ^ p).coeff m := by
    have hmod : ∀ (n : ℕ) (a b : PowerSeries (ZMod p)),
        (∀ k ≤ m, a.coeff k = b.coeff k) →
        ∀ k ≤ m, (a ^ n).coeff k = (b ^ n).coeff k := by
      intro n a b hab
      induction n with
      | zero => intro k _; rfl
      | succ n ih =>
        intro k hk
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun xy hxy => ?_
        have hsum : xy.1 + xy.2 = k := by simpa using hxy
        rw [ih xy.1 (by omega), hab xy.2 (by omega)]
    exact hmod p f (P : PowerSeries (ZMod p))
      (fun k hk => by rw [htrunc k hk, Polynomial.coeff_coe]) m le_rfl
  rw [hpow_eq, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  -- Compute (P ^ p).coeff m using Frobenius on Polynomial (ZMod p)
  have hPpow : P ^ p = ∑ i ∈ P.support, Polynomial.C (P.coeff i) * Polynomial.X ^ (p * i) := by
    have hPsum : P = ∑ i ∈ P.support, Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
      P.as_sum_support_C_mul_X_pow
    conv_lhs => rw [hPsum]
    rw [← frobenius_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobenius_def, mul_pow, ← Polynomial.C_pow, ZMod.pow_card, ← pow_mul, mul_comm i p]
  rw [hPpow, Polynomial.finset_sum_coeff]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left k hp.pos]
    rw [htrunc k (by nlinarith [hp.two_le])]
    by_cases hk : k ∈ P.support
    · rw [Finset.sum_eq_single k]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro b _ hbk
        have hne : p * b ≠ p * k := fun h => hbk (Nat.eq_of_mul_eq_mul_left hp.pos h)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro h; exact absurd hk h
    · rw [Polynomial.notMem_support_iff.mp hk]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbk : b ≠ k := fun h => hk (h ▸ hb)
      have hne : p * b ≠ p * k := fun h => hbk (Nat.eq_of_mul_eq_mul_left hp.pos h)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne : p * b ≠ m := fun h => hdvd ⟨b, h.symm⟩
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]

private lemma coeff_fg {p : ℕ} [Fact p.Prime] (f : PowerSeries (ZMod p)) (m : ℕ) :
    ((∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ p).coeff m = f.coeff (m / p) := by
  have hp : p.Prime := Fact.out
  rw [Finset.sum_mul, map_sum]
  have hterm : ∀ j ∈ Finset.range p,
      ((PowerSeries.X ^ j : PowerSeries (ZMod p)) * f ^ p).coeff m =
        if j = m % p then f.coeff (m / p) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjm : j ≤ m
    · rw [PowerSeries.coeff_X_pow_mul']
      rw [if_pos hjm, coeff_pow_prime]
      by_cases heq : j = m % p
      · have hdvd : p ∣ m - j := by
          have : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
          exact ⟨m / p, by omega⟩
        rw [if_pos hdvd, if_pos heq]
        congr 1
        have : m - j = p * (m / p) := by
          have := Nat.div_add_mod m p
          omega
        rw [this, Nat.mul_div_cancel_left _ hp.pos]
      · have hndvd : ¬ p ∣ m - j := by
          rintro ⟨q, hq⟩
          have : m % p = j := by
            have h1 : m = p * q + j := by omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
          exact heq this.symm
        rw [if_neg hndvd, if_neg heq]
    · rw [PowerSeries.coeff_X_pow_mul', if_neg hjm]
      have hne : j ≠ m % p := by
        have := Nat.mod_le m p
        omega
      rw [if_neg hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.mpr (Nat.mod_lt m hp.pos))]

end OMA_mo_453452

theorem OMA.solution : type_of% @OMA.S_mo_453452.main := by
  intro p hp f g hf _ hg
  haveI : Fact p.Prime := ⟨hp⟩
  have hfg : f * g = (∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ p := by
    rw [hg]
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    calc f * ((∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ (p - 1))
        = (∑ j ∈ Finset.range p, PowerSeries.X ^ j) * (f ^ (p - 1) * f) := by ring
      _ = (∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ ((p - 1) + 1) := by rw [pow_succ]
      _ = (∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ p := by rw [← hp1]
  intro a
  -- Compare countValue (f * g) a N with p * countValue f a (N / p)
  have hcount_mul : ∀ q : ℕ,
      OMA.S_mo_453452.countValue (f * g) a (p * q) =
        (p : ℝ) * OMA.S_mo_453452.countValue f a q := by
    intro q
    unfold OMA.S_mo_453452.countValue
    rw [Finset.mul_sum]
    -- Partition range (p * q) into blocks [p*k, p*k + p)
    have hsum : (∑ i ∈ Finset.range (p * q), if (f * g).coeff i = a then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range p,
          if (f * g).coeff (p * k + j) = a then (1 : ℝ) else 0 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun i _ => ⟨i / p, i % p⟩) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨Nat.div_lt_of_lt_mul hi, Nat.mod_lt i hp.pos⟩
      · intro i₁ _ i₂ _ heq
        have h1 : i₁ / p = i₂ / p := by simpa using congrArg Sigma.fst heq
        have h2 : i₁ % p = i₂ % p := by simpa using congrArg Sigma.snd heq
        have hm1 := Nat.div_add_mod i₁ p
        have hm2 := Nat.div_add_mod i₂ p
        rw [← hm1, ← hm2, h1, h2]
      · rintro ⟨k, j⟩ hkj
        simp only [Finset.mem_sigma, Finset.mem_range] at hkj
        refine ⟨p * k + j, Finset.mem_range.mpr (by nlinarith), ?_⟩
        ext
        · dsimp only
          rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hkj.2, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hkj.2]
      · intro i _
        rw [Nat.div_add_mod]
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner : ∀ j ∈ Finset.range p,
        (if (f * g).coeff (p * k + j) = a then (1 : ℝ) else 0) =
          if f.coeff k = a then (1 : ℝ) else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hfg, OMA_mo_453452.coeff_fg, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hj, add_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbound : ∀ N : ℕ,
      (p : ℝ) * OMA.S_mo_453452.countValue f a (N / p) ≤
        OMA.S_mo_453452.countValue (f * g) a N ∧
      OMA.S_mo_453452.countValue (f * g) a N ≤
        (p : ℝ) * OMA.S_mo_453452.countValue f a (N / p) + (p : ℝ) := by
    intro N
    rw [← hcount_mul (N / p)]
    have hle1 : p * (N / p) ≤ N := Nat.mul_div_le N p
    have hle2 : N ≤ p * (N / p) + p := by
      have := Nat.div_add_mod N p
      have := Nat.mod_lt N hp.pos
      omega
    unfold OMA.S_mo_453452.countValue
    have hsplit : Finset.range N = Finset.range (p * (N / p)) ∪ Finset.Ico (p * (N / p)) N := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (p * (N / p))) (Finset.Ico (p * (N / p)) N) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hrem_nonneg : 0 ≤ ∑ i ∈ Finset.Ico (p * (N / p)) N,
        if (f * g).coeff i = a then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hrem_le : (∑ i ∈ Finset.Ico (p * (N / p)) N,
        if (f * g).coeff i = a then (1 : ℝ) else 0) ≤ (p : ℝ) := by
      calc (∑ i ∈ Finset.Ico (p * (N / p)) N, if (f * g).coeff i = a then (1 : ℝ) else 0)
          ≤ ∑ _i ∈ Finset.Ico (p * (N / p)) N, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = ((N - p * (N / p) : ℕ) : ℝ) := by simp
        _ ≤ (p : ℝ) := by exact_mod_cast (show N - p * (N / p) ≤ p by omega)
    constructor <;> linarith
  -- Squeeze theorem!
  have hdiv_tend : Tendsto (fun N : ℕ => N / p) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨p * b, fun n hn => (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)⟩
  have hf_comp : Tendsto (fun N : ℕ => OMA.S_mo_453452.countValue f a (N / p) / ((N / p : ℕ) : ℝ))
      atTop (nhds (1 / (p : ℝ))) := (hf a).comp hdiv_tend
  have hratio_tend : Tendsto (fun N : ℕ => ((p : ℝ) * ((N / p : ℕ) : ℝ)) / (N : ℝ))
      atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 - (p : ℝ) / (N : ℝ)) (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun N : ℕ => (p : ℝ) / (N : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have h1 : (N : ℝ) - (p : ℝ) ≤ (p : ℝ) * ((N / p : ℕ) : ℝ) := by
        have := Nat.div_add_mod N p
        have := Nat.mod_lt N hp.pos
        have hnat : N ≤ p * (N / p) + p := by omega
        have hreal : (N : ℝ) ≤ (p : ℝ) * ((N / p : ℕ) : ℝ) + (p : ℝ) := by exact_mod_cast hnat
        linarith
      rw [le_div_iff₀ hNpos, sub_mul, one_mul, div_mul_cancel₀ _ hNpos.ne']
      exact h1
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [div_le_one hNpos]
      exact_mod_cast Nat.mul_div_le N p
  have hmain_tend : Tendsto
      (fun N : ℕ => ((p : ℝ) * OMA.S_mo_453452.countValue f a (N / p)) / (N : ℝ))
      atTop (nhds (1 / (p : ℝ))) := by
    have hprod : Tendsto
        (fun N : ℕ => (OMA.S_mo_453452.countValue f a (N / p) / ((N / p : ℕ) : ℝ)) *
          (((p : ℝ) * ((N / p : ℕ) : ℝ)) / (N : ℝ)))
        atTop (nhds ((1 / (p : ℝ)) * 1)) := hf_comp.mul hratio_tend
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop p] with N hN
    have hq_pos : (0 : ℝ) < ((N / p : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos hN hp.pos
    field_simp [hq_pos.ne']
  have hupper_tend : Tendsto
      (fun N : ℕ => ((p : ℝ) * OMA.S_mo_453452.countValue f a (N / p) + (p : ℝ)) / (N : ℝ))
      atTop (nhds (1 / (p : ℝ))) := by
    have h0 : Tendsto (fun N : ℕ => (p : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd := hmain_tend.add h0
    rw [add_zero] at hadd
    refine hadd.congr fun N => by rw [add_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain_tend hupper_tend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact div_le_div_of_nonneg_right (hbound N).1 hNpos.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact div_le_div_of_nonneg_right (hbound N).2 hNpos.le
