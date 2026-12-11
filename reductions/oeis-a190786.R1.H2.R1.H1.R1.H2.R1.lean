import OMAReductions.R_oeis_a190786_R1_H2_R1_H1_R1

/-!
For a solution with a factor 3, write K = 3^(v₃(n)+1). The reciprocal sum
of the other prime factors exceeds 1/K. In particular, some such prime is
below rK, where r is the number of primes other than 3. The two hypotheses
retain this constraint for four and for at least five distinct prime factors.
-/

namespace OMA.R_oeis_a190786_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

private def localDensity (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

private def correction (p e : ℕ) : ℚ := 1 - 1 / (p : ℚ) ^ (e + 1)

private theorem localDensity_pos {p : ℕ} (hp : p.Prime) : 0 < localDensity p := by
  have h : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  unfold localDensity
  rw [← one_div, sub_pos]
  exact (div_lt_iff₀ (by linarith)).2 (by simpa using h)

private theorem geom_density (p e : ℕ) (hp : p.Prime) :
    (∑ i ∈ range (e + 1), (p : ℚ) ^ i) * localDensity p =
      (p : ℚ) ^ e * correction p e := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hg := geom_sum_mul_add ((p : ℚ) - 1) (e + 1)
  rw [sub_add_cancel] at hg
  have hsub : (∑ i ∈ range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) =
      (p : ℚ) ^ (e + 1) - 1 := by linarith only [hg]
  calc
    _ = ((∑ i ∈ range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1)) / p := by
      unfold localDensity
      field_simp
    _ = _ := by
      rw [hsub]
      unfold correction
      rw [pow_succ]
      field_simp

private theorem sigma_density {n : ℕ} (hn : n ≠ 0) :
    (sigma 1 n : ℚ) * (∏ p ∈ n.primeFactors, localDensity p) =
      (n : ℚ) * ∏ p ∈ n.primeFactors, correction p (n.factorization p) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, Nat.cast_prod]
  simp only [Nat.mul_one, Nat.cast_sum, Nat.cast_pow, ← prod_mul_distrib]
  calc
    _ = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p * correction p (n.factorization p) :=
      prod_congr rfl fun p hp => geom_density p _ (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by
      rw [prod_mul_distrib]
      congr 1
      simpa only [Nat.cast_prod, Nat.cast_pow] using
        congrArg (fun j : ℕ => (j : ℚ)) (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem correction_bounds {p e : ℕ} (hp : p.Prime) :
    0 ≤ correction p e ∧ correction p e ≤ 1 := by
  have h : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ (e + 1) := one_le_pow₀ h
  have hpos : (0 : ℚ) < (p : ℚ) ^ (e + 1) := by linarith
  unfold correction
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hpos).2 (by simpa using hpow)),
    sub_le_self _ (div_nonneg (by norm_num) hpos.le)⟩

private theorem density_lower (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    1 - ∑ p ∈ s, (p : ℚ)⁻¹ ≤ ∏ p ∈ s, localDensity p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hprime := hp p (mem_insert_self p s)
    have hih := ih (fun q hq => hp q (mem_insert_of_mem hq))
    have ha : 0 ≤ (p : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    have hb : 0 ≤ ∑ q ∈ s, (q : ℚ)⁻¹ := sum_nonneg fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q)
    rw [sum_insert hps, prod_insert hps]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hih (localDensity_pos hprime).le)
    unfold localDensity
    nlinarith only [mul_nonneg ha hb]

private def scale (n : ℕ) : ℕ := 3 ^ (n.factorization 3 + 1)

private theorem reciprocal_condition {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n)
    (heq : 2 * sigma 1 n = 3 * (n + 1)) :
    ((scale n : ℕ) : ℚ)⁻¹ < ∑ p ∈ n.primeFactors.erase 3, (p : ℚ)⁻¹ := by
  let s := n.primeFactors.erase 3
  let D := ∏ p ∈ s, localDensity p
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have hD : 0 < D := prod_pos fun p hp => localDensity_pos (hs p hp)
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn.ne'⟩
  have hprod := sigma_density hn.ne'
  rw [← mul_prod_erase n.primeFactors localDensity hm,
    ← mul_prod_erase n.primeFactors (fun p => correction p (n.factorization p)) hm] at hprod
  change (sigma 1 n : ℚ) * (localDensity 3 * D) =
    (n : ℚ) * (correction 3 (n.factorization 3) * ∏ p ∈ s, correction p (n.factorization p)) at hprod
  have h3D : localDensity 3 = (2 : ℚ) / 3 := by norm_num [localDensity]
  rw [h3D] at hprod
  have hP : ∏ p ∈ s, correction p (n.factorization p) ≤ 1 := by
    exact prod_le_one (fun p hp => (correction_bounds (hs p hp)).1)
      (fun p hp => (correction_bounds (hs p hp)).2)
  have hnat : (0 : ℚ) < n := by exact_mod_cast hn
  have heq' : 2 * (sigma 1 n : ℚ) = 3 * ((n : ℚ) + 1) := by exact_mod_cast heq
  have hgt : (n : ℚ) < (sigma 1 n : ℚ) * (2 / 3) := by linarith
  have hlt : (n : ℚ) * D < (n : ℚ) * correction 3 (n.factorization 3) := by
    calc
      _ < ((sigma 1 n : ℚ) * (2 / 3)) * D := mul_lt_mul_of_pos_right hgt hD
      _ = (n : ℚ) * (correction 3 (n.factorization 3) * ∏ p ∈ s, correction p (n.factorization p)) := by
        rw [mul_assoc, hprod]
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_left hP
          (correction_bounds (e := n.factorization 3) Nat.prime_three).1
        rw [mul_one] at hp
        exact mul_le_mul_of_nonneg_left hp hnat.le
  have hDupper := lt_of_mul_lt_mul_left hlt hnat.le
  have hlower := density_lower s hs
  change 1 - ∑ p ∈ s, (p : ℚ)⁻¹ ≤ D at hlower
  change ((scale n : ℕ) : ℚ)⁻¹ < ∑ p ∈ s, (p : ℚ)⁻¹
  unfold correction at hDupper
  simp only [scale, Nat.cast_pow, Nat.cast_ofNat]
  rw [← one_div]
  linarith

private theorem small_factor {n : ℕ} (hc : 0 < (n.primeFactors.erase 3).card)
    (hh : ((scale n : ℕ) : ℚ)⁻¹ < ∑ p ∈ n.primeFactors.erase 3, (p : ℚ)⁻¹) :
    ∃ q ∈ n.primeFactors.erase 3, q < (n.primeFactors.erase 3).card * scale n := by
  let s := n.primeFactors.erase 3
  let k := scale n
  change (k : ℚ)⁻¹ < ∑ p ∈ s, (p : ℚ)⁻¹ at hh
  change ∃ q ∈ s, q < s.card * k
  by_contra! h
  have hk : 0 < k := by unfold k scale; positivity
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hc' : (0 : ℚ) < s.card := by exact_mod_cast hc
  have hu : ∑ p ∈ s, (p : ℚ)⁻¹ ≤ (k : ℚ)⁻¹ := by
    calc
      _ ≤ ∑ _ ∈ s, ((s.card : ℚ) * (k : ℚ))⁻¹ := by
        apply sum_le_sum
        intro p hp
        have hb : (s.card : ℚ) * (k : ℚ) ≤ p := by exact_mod_cast h p hp
        simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hc' hk') hb
      _ = _ := by rw [sum_const, nsmul_eq_mul]; field_simp
  exact (not_lt_of_ge hu) hh

/-- The four-prime branch, with the reciprocal sum and a prime below `3K`. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Odd m →
  let n := 2 * m - 1
  (∀ p, Even (n.factorization p)) → n.primeFactors.card = 4 → 3 ∣ n →
  (∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ n → scale n ≤ q) →
  ((scale n : ℕ) : ℚ)⁻¹ < ∑ p ∈ n.primeFactors.erase 3, (p : ℚ)⁻¹ →
  (∃ q ∈ n.primeFactors.erase 3, q < 3 * scale n) → sigma 1 n ≠ 3 * m

/-- Higher ranks, with a prime below `rK` for `r` primes other than 3. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → Odd m →
  let n := 2 * m - 1
  (∀ p, Even (n.factorization p)) → 5 ≤ n.primeFactors.card → 3 ∣ n →
  (∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ n → scale n ≤ q) →
  ((scale n : ℕ) : ℚ)⁻¹ < ∑ p ∈ n.primeFactors.erase 3, (p : ℚ)⁻¹ →
  (∃ q ∈ n.primeFactors.erase 3, q < (n.primeFactors.erase 3).card * scale n) →
  sigma 1 n ≠ 3 * m

theorem main : H1 → H2 → OMA.R_oeis_a190786_R1_H2_R1_H1_R1.H2 := by
  intro hfour hhigher m hm hmo
  dsimp only
  intro he hcard h3 hbound hs
  let n := 2 * m - 1
  have hn : 0 < n := by dsimp [n]; omega
  have heq : 2 * sigma 1 n = 3 * (n + 1) := by dsimp [n] at *; omega
  have hrec := reciprocal_condition hn h3 heq
  have hmem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn.ne'⟩
  have hc := card_erase_of_mem hmem
  have hpos : 0 < (n.primeFactors.erase 3).card := by change 4 ≤ n.primeFactors.card at hcard; omega
  obtain ⟨q, hq, hqbound⟩ := small_factor hpos hrec
  by_cases hf : n.primeFactors.card = 4
  · have hc' : (n.primeFactors.erase 3).card = 3 := by omega
    rw [hc'] at hqbound
    exact hfour m hm hmo he hf h3 hbound hrec ⟨q, hq, hqbound⟩ hs
  · have hcard' : 5 ≤ n.primeFactors.card := by change 4 ≤ n.primeFactors.card at hcard; omega
    exact hhigher m hm hmo he hcard' h3 hbound hrec ⟨q, hq, hqbound⟩ hs

end OMA.R_oeis_a190786_R1_H2_R1_H1_R1_H2_R1
