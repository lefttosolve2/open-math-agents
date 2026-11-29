import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R6.H3.R1

Step `H3` of `Erdos1052.erdos_1052.R1.H2.R6` asks for a uniform bound on `a = padicValNat 2 n`
over unitary perfect numbers `n` possessing an odd prime `q` with `q ∣ a` and `q ^ 2 ∣ 2 ^ a + 1`.

We establish four unconditional structural constraints before splitting into the `q = 3` (`H1`)
and `5 ≤ q` (`H2`) regimes:
1. **Repeated odd prime localization (`3 ≤ a`, `2 ^ a + 1 ∣ n`, `2 ≤ n.factorization q`)**:
   `9 ≤ q ^ 2 ≤ 2 ^ a + 1` forces `3 ≤ a`, whence `1 + 2 ^ a` is an odd unitary-divisor factor of
   `2 * n`, giving `2 ^ a + 1 ∣ n`, `q ∈ n.primeFactors`, and `2 ≤ n.factorization q`.
2. **Fermat descent (`q ∣ 2 ^ (a / q) + 1` and `2 * q ≤ a` for `5 ≤ q`)**:
   by Fermat's little theorem `(2 : ZMod q) ^ q = 2`, `(2 ^ q) ^ (a / q) + 1 ≡ 2 ^ (a / q) + 1`
   modulo `q`, forcing `q ∣ 2 ^ (a / q) + 1` and `2 ≤ a / q` whenever `5 ≤ q`.
3. **Infinite quadratic-reciprocity exclusion `q % 8 ≠ 7` plus `1 (mod 8)` odd-order exclusions**:
   for every prime `q ≡ 7 (mod 8)`, `2` is a square in `ZMod q` (`ZMod.exists_sq_eq_two_iff`)
   while `(q - 1) / 2` is odd, forcing `(2 : ZMod q) ^ ((q - 1) / 2) = 1` against
   `((2 : ZMod q) ^ a) ^ ((q - 1) / 2) = -1`. In addition, `q ∉ {73, 89, 233, 337}` via odd
   multiplicative orders `{9, 11, 29, 21}` modulo `q`.
4. **Exact-square cascade at `q = 3`**:
   `9 ∣ 2 ^ a + 1` forces `Odd a` and `a % 6 = 3`. Moreover, whenever `n.factorization 3 = 2`,
   `27 ∤ n` forces `¬ 9 ∣ a` (since `2 ^ 9 + 1 = 513 = 27 * 19`), exhausts the `3`-adic budget
   so `¬ 3 ∣ 1 + r ^ n.factorization r` for every odd prime `r ∈ n.primeFactors`, and via
   `1 + 3 ^ 2 = 10` forces `5 ∈ n.primeFactors` with `2 ≤ n.factorization 5` and
   `Even (n.factorization 5)`.

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon). Builds on @Hankyone and
@adammcarter's reductions `Erdos1052.erdos_1052.R1` and `Erdos1052.erdos_1052.R1.H2.R6`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1

open scoped BigOperators

private theorem three_le_exp {a q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq2a : q ^ 2 ∣ 2 ^ a + 1) :
    3 ≤ a := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have h9 : 9 ≤ q ^ 2 := by nlinarith
  have hle : q ^ 2 ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hq2a
  by_contra! hlt
  interval_cases a <;> omega

private theorem seed_dvd_n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
    omega
  have hdvd_lhs : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← hprod, ← hfac2]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hodd : Odd (2 ^ padicValNat 2 n + 1) := by
    refine ⟨2 ^ (padicValNat 2 n - 1), ?_⟩
    have hexp : padicValNat 2 n = (padicValNat 2 n - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ, mul_comm]
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 := hodd.coprime_two_right
  exact hcop.dvd_of_dvd_mul_left (by simpa [add_comm] using hdvd_lhs)

private theorem q_sq_in_n {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq2a : q ^ 2 ∣ 2 ^ padicValNat 2 n + 1) :
    q ∈ n.primeFactors ∧ 2 ≤ n.factorization q := by
  have ha3 : 3 ≤ padicValNat 2 n := three_le_exp hq hq2 hq2a
  have hqn : q ^ 2 ∣ n := hq2a.trans (seed_dvd_n hn (by omega))
  have hn0 : n ≠ 0 := hn.2.ne'
  have hq1 : q ∣ n := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hqn
  refine ⟨Nat.mem_primeFactors.mpr ⟨hq, hq1, hn0⟩, ?_⟩
  exact (hq.pow_dvd_iff_le_factorization hn0).mp hqn

private theorem fermat_descent {a q : ℕ} (hq : q.Prime) (hqa : q ∣ a) (hq2a : q ^ 2 ∣ 2 ^ a + 1) :
    q ∣ 2 ^ (a / q) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h1 : q ∣ 2 ^ a + 1 := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2a
  have hz0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr h1
  have ha_eq : a = q * (a / q) := (Nat.mul_div_cancel' hqa).symm
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast at hz0 ⊢
  rw [ha_eq, pow_mul, ZMod.pow_card] at hz0
  exact hz0

private theorem two_mul_q_le_of_ge_five {a q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqa : q ∣ a) (hq2a : q ^ 2 ∣ 2 ^ a + 1) : 2 * q ≤ a := by
  have hd : q ∣ 2 ^ (a / q) + 1 := fermat_descent hq hqa hq2a
  have hle : q ≤ 2 ^ (a / q) + 1 := Nat.le_of_dvd (by positivity) hd
  have hge2 : 2 ≤ a / q := by
    by_contra! hlt
    interval_cases (a / q) <;> omega
  have ha_eq : a = q * (a / q) := (Nat.mul_div_cancel' hqa).symm
  nlinarith

private theorem no_odd_period {a q d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd_odd : Odd d) (hper : (2 : ZMod q) ^ d = 1) (hdvd : q ∣ 2 ^ a + 1) : False := by
  have hneg : (2 : ZMod q) ^ a = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have heq : (1 : ZMod q) = -1 := calc
    (1 : ZMod q) = ((2 : ZMod q) ^ d) ^ a := by rw [hper, one_pow]
    _ = ((2 : ZMod q) ^ a) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ = (-1 : ZMod q) ^ d := by rw [hneg]
    _ = -1 := hd_odd.neg_one_pow
  have hz2 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination heq
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz2))

private theorem mod_eight_ne_seven {a q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq2a : q ^ 2 ∣ 2 ^ a + 1) : q % 8 ≠ 7 := by
  intro h7
  have : Fact q.Prime := ⟨hq⟩
  have hd1 : q ∣ 2 ^ a + 1 := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2a
  have hsq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h7)
  obtain ⟨x, hx⟩ := hsq
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hx
    have hz2 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hx
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz2))
  have hpow : (2 : ZMod q) ^ ((q - 1) / 2) = 1 := by
    rw [hx, ← sq, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hd_odd : Odd ((q - 1) / 2) := Nat.odd_iff.mpr (by omega)
  exact no_odd_period hq hq2 hd_odd hpow hd1

private theorem not_in_odd_order_1mod8 {a q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq2a : q ^ 2 ∣ 2 ^ a + 1) : q ∉ ({73, 89, 233, 337} : Finset ℕ) := by
  have hd1 : q ∣ 2 ^ a + 1 := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2a
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact no_odd_period (d := 9) hq hq2 (by decide) (by decide) hd1
  · exact no_odd_period (d := 11) hq hq2 (by decide) (by decide) hd1
  · exact no_odd_period (d := 29) hq hq2 (by decide) (by decide) hd1
  · exact no_odd_period (d := 21) hq hq2 (by decide) (by decide) hd1

-- Exact-square cascade when q = 3.

private theorem odd_and_mod6_of_three {a : ℕ} (h3a : 3 ∣ a) (h9 : 3 ^ 2 ∣ 2 ^ a + 1) :
    Odd a ∧ a % 6 = 3 := by
  have hodd : Odd a := by
    rcases Nat.even_or_odd a with hev | hod
    · exfalso
      obtain ⟨k, rfl⟩ := hev
      have hm : (2 ^ (k + k) + 1) % 3 = 2 := by
        rw [ ← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
        norm_num
      have hd3 : 3 ∣ 2 ^ (k + k) + 1 := (by decide : 3 ∣ 3 ^ 2).trans h9
      omega
    · exact hod
  refine ⟨hodd, ?_⟩
  have hodd2 : a % 2 = 1 := Nat.odd_iff.mp hodd
  omega

private theorem three_sq_cascade {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3a : 3 ∣ padicValNat 2 n) (h9 : 3 ^ 2 ∣ 2 ^ padicValNat 2 n + 1)
    (hv3_eq2 : n.factorization 3 = 2) :
    ¬ 9 ∣ padicValNat 2 n ∧
    (∀ r ∈ n.primeFactors, r ≠ 2 → ¬ 3 ∣ 1 + r ^ n.factorization r) ∧
    5 ∈ n.primeFactors ∧ 2 ≤ n.factorization 5 ∧ Even (n.factorization 5) := by
  set a := padicValNat 2 n
  obtain ⟨ha_odd, _⟩ := odd_and_mod6_of_three h3a h9
  have ha3 : 3 ≤ a := three_le_exp Nat.prime_three (by decide) h9
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
    omega
  have h3mem : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hv3_eq2]
    decide
  have hnot27 : ¬ 27 ∣ n := by
    intro h27
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp (show 3 ^ 3 ∣ n from h27)
    omega
  have hno9a : ¬ 9 ∣ a := by
    intro h9a
    obtain ⟨k, hk⟩ := h9a
    have hk_odd : Odd k := by
      have ha_odd' : Odd (9 * k) := hk ▸ ha_odd
      exact Odd.of_dvd_nat ha_odd' ⟨9, mul_comm 9 k⟩
    have hd513 : 2 ^ 9 + 1 ∣ 2 ^ a + 1 := by
      rw [hk, pow_mul 2 9 k]
      have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ 9) 1 (n := k) hk_odd
      rwa [one_pow] at hd
    have h27a : 27 ∣ 2 ^ a + 1 := (by decide : 27 ∣ 2 ^ 9 + 1).trans hd513
    exact hnot27 (h27a.trans (seed_dvd_n hn (by omega)))
  have hno3_other : ∀ r ∈ n.primeFactors, r ≠ 2 → ¬ 3 ∣ 1 + r ^ n.factorization r := by
    intro r hr hr2 hd3
    have hsub : ({2, r} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h2mem
      · rwa [Finset.mem_singleton.mp hx]
    have hfp :
        ∏ p ∈ ({2, r} : Finset ℕ), (1 + p ^ n.factorization p) =
          (1 + 2 ^ n.factorization 2) * (1 + r ^ n.factorization r) :=
      Finset.prod_pair hr2.symm
    have hpair : (1 + 2 ^ n.factorization 2) * (1 + r ^ n.factorization r) ∣ 2 * n := by
      rw [← hprod, ← hfp]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [hfac2, add_comm 1 (2 ^ a)] at hpair
    have h27_2n : 27 ∣ 2 * n :=
      (show 27 = 3 ^ 2 * 3 by decide) ▸ (mul_dvd_mul h9 hd3).trans hpair
    exact hnot27 ((by decide : Nat.Coprime 27 2).dvd_of_dvd_mul_left h27_2n)
  have h10_2n : 10 ∣ 2 * n := by
    have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h3mem
    rw [hprod, hv3_eq2] at hd
    simpa using hd
  have h5n : 5 ∣ n := by
    have h25 : 2 * 5 ∣ 2 * n := by simpa using h10_2n
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h25
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn0⟩
  have h5pos : 1 ≤ n.factorization 5 :=
    (by norm_num : Nat.Prime 5).factorization_pos_of_dvd hn0 h5n
  have h5ev : Even (n.factorization 5) := by
    rcases Nat.even_or_odd (n.factorization 5) with hev | hodd5
    · exact hev
    · exfalso
      have hd6 : 5 + 1 ∣ 5 ^ n.factorization 5 + 1 := by
        have hd := Odd.nat_add_dvd_pow_add_pow 5 1 (n := n.factorization 5) hodd5
        rwa [one_pow] at hd
      have hd3 : 3 ∣ 1 + 5 ^ n.factorization 5 :=
        (by decide : 3 ∣ 5 + 1).trans (by simpa [add_comm] using hd6)
      exact hno3_other 5 h5mem (by decide) hd3
  have h5ge2 : 2 ≤ n.factorization 5 := by
    obtain ⟨m, hm⟩ := h5ev
    omega
  exact ⟨hno9a, hno3_other, h5mem, h5ge2, h5ev⟩

/-- Forced `q = 3` branch (`Odd a`, `a % 6 = 3`, with exact-square `3^2 ∥ n` forcing `9 ∤ a`, `5^2 ∣ n` with even exponent, and `3`-free odd unitary factors). -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    Odd a → a % 6 = 3 → 9 ∣ 2 ^ a + 1 → 3 ∈ n.primeFactors →
    (3 ≤ n.factorization 3 ∨
      (n.factorization 3 = 2 ∧ ¬ 9 ∣ a ∧
       (∀ r ∈ n.primeFactors, r ≠ 2 → ¬ 3 ∣ 1 + r ^ n.factorization r) ∧
       5 ∈ n.primeFactors ∧ 2 ≤ n.factorization 5 ∧ Even (n.factorization 5))) →
    a ≤ A₁

/-- Forced `5 ≤ q` branch (`q % 8 ≠ 7`, `q ∉ {73, 89, 233, 337}`, `2 ≤ v_q(n)`, `q ∣ 2 ^ (a / q) + 1`, `2 * q ≤ a`). -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    q.Prime → 5 ≤ q → q % 8 ≠ 7 → q ∉ ({73, 89, 233, 337} : Finset ℕ) →
    q ∣ a → q ^ 2 ∣ 2 ^ a + 1 → q ∣ 2 ^ (a / q) + 1 → 2 * q ≤ a →
    q ∈ n.primeFactors → 2 ≤ n.factorization q →
    a ≤ A₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6.H3 := by
  intro h1 h2
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  refine ⟨max A₁ A₂, fun n q hn hq hq2 hqa hq2a => ?_⟩
  obtain ⟨hqmem, hvq2⟩ := q_sq_in_n hn hq hq2 hq2a
  by_cases hq3 : q = 3
  · subst q
    obtain ⟨ha_odd, ha_mod6⟩ := odd_and_mod6_of_three hqa hq2a
    have h9 : 9 ∣ 2 ^ padicValNat 2 n + 1 := by simpa using hq2a
    by_cases hv3_ge3 : 3 ≤ n.factorization 3
    · exact (hA₁ n hn ha_odd ha_mod6 h9 hqmem (Or.inl hv3_ge3)).trans (le_max_left _ _)
    · have hv3_eq2 : n.factorization 3 = 2 := by omega
      obtain ⟨hno9a, hno3_other, h5mem, h5ge2, h5ev⟩ := three_sq_cascade hn hqa hq2a hv3_eq2
      exact (hA₁ n hn ha_odd ha_mod6 h9 hqmem
        (Or.inr ⟨hv3_eq2, hno9a, hno3_other, h5mem, h5ge2, h5ev⟩)).trans (le_max_left _ _)
  · have hq5 : 5 ≤ q := by
      by_contra! hlt
      interval_cases q <;> first | contradiction | exact absurd hq (by decide)
    exact (hA₂ n q hn hq hq5 (mod_eight_ne_seven hq hq2 hq2a)
      (not_in_odd_order_1mod8 hq hq2 hq2a) hqa hq2a (fermat_descent hq hqa hq2a)
      (two_mul_q_le_of_ge_five hq hq5 hqa hq2a) hqmem hvq2).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1
