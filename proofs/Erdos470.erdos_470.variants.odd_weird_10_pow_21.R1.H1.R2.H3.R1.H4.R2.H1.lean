import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H1`

No odd number `n < 10 ^ 21` with `ω(n) = 9`, `v_3(n) ≥ 22`, and all proper divisors deficient
exists. Writing `n = 3 ^ a * r` with `a = v_3(n) ≥ 22` and `3 ∤ r`:
1. `r < 10 ^ 21 / 3 ^ 22 < 31866355454` and `ω(r) = 8`.
2. Since `n / 3 = 3 ^ (a - 1) * r` is deficient, `σ(r) / r < 2 / (σ(3 ^ (a - 1)) / 3 ^ (a - 1)) < 27 / 20`.
3. Since `σ(r) / r ≥ ∏_{p ∣ r} (1 + 1 / p) ≥ 1 + ∑_{p ∣ r} 1 / p`, we get `∑_{p ∣ r} 1 / p < 7 / 20`.
4. By 8-variable AM-GM over `ℚ`, `1 / r ≤ ∏_{p ∣ r} (1 / p) ≤ ((∑ 1 / p) / 8) ^ 8 < (7 / 160) ^ 8`,
   yielding `r > (160 / 7) ^ 8 > 7.4 × 10 ^ 10`, contradicting `r < 3.19 × 10 ^ 10`.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H1
-- Credit: @josephabickel

namespace Erdos470H4R2H1Proof

open ArithmeticFunction

private lemma sigma_div_eq_prod (n : ℕ) (hn : n ≠ 0) :
    ((sigma 1 n : ℕ) : ℚ) / (n : ℚ) =
      ∏ p ∈ n.primeFactors,
        ((sigma 1 (p ^ n.factorization p) : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (Nat.prod_factorization_pow_eq_self hn).symm
  have hcop : Set.Pairwise (n.primeFactors : Set ℕ)
      (fun p q => Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hsig : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
    conv_lhs => rw [hfac]
    exact isMultiplicative_sigma.map_prod (fun p => p ^ n.factorization p) n.primeFactors hcop
  rw [hsig]
  conv_lhs => arg 2; rw [hfac]
  push_cast
  rw [Finset.prod_div_distrib]

private lemma one_add_inv_le_sigma_prime_pow (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    1 + 1 / (p : ℚ) ≤ ((sigma 1 (p ^ e) : ℕ) : ℚ) / ((p ^ e : ℕ) : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hpe_pos : (0 : ℚ) < ((p ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hp.pos e
  have hsum_ge : p ^ (e - 1) + p ^ e ≤ sigma 1 (p ^ e) := by
    rw [sigma_one_apply_prime_pow hp]
    have hsub : ({e - 1, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      rcases hx with rfl | rfl <;> omega
    have hle : ∑ i ∈ ({e - 1, e} : Finset ℕ), p ^ i ≤ ∑ i ∈ Finset.range (e + 1), p ^ i :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (by omega : e - 1 ≠ e)] at hle
    exact hle
  have hsum_q : ((p ^ (e - 1) : ℕ) : ℚ) + ((p ^ e : ℕ) : ℚ) ≤ ((sigma 1 (p ^ e) : ℕ) : ℚ) := by
    exact_mod_cast hsum_ge
  have hpow : ((p ^ e : ℕ) : ℚ) = (p : ℚ) * ((p ^ (e - 1) : ℕ) : ℚ) := by
    push_cast
    rw [← pow_succ', show e - 1 + 1 = e by omega]
  rw [le_div_iff₀ hpe_pos]
  have hlhs : (1 + 1 / (p : ℚ)) * ((p ^ e : ℕ) : ℚ) = ((p ^ e : ℕ) : ℚ) + ((p ^ (e - 1) : ℕ) : ℚ) := by
    rw [add_mul, one_mul, hpow]
    field_simp
  linarith

private lemma one_add_sum_le_prod_one_add {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℚ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    1 + ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 + f x) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hsum_nn : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hfs
    have hih := ih hfs
    nlinarith

private lemma amgm2 {a b : ℚ} : a * b ≤ ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma amgm4 {a b c d : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b * c * d ≤ ((a + b + c + d) / 4) ^ 4 := by
  have h1 : a * b ≤ ((a + b) / 2) ^ 2 := amgm2
  have h2 : c * d ≤ ((c + d) / 2) ^ 2 := amgm2
  have h3 : ((a + b) / 2) * ((c + d) / 2) ≤ ((a + b + c + d) / 4) ^ 2 := by
    nlinarith [sq_nonneg ((a + b) / 2 - (c + d) / 2)]
  have h12 : (a * b) * (c * d) ≤ (((a + b) / 2) * ((c + d) / 2)) ^ 2 := by
    have hnn1 : 0 ≤ a * b := mul_nonneg ha hb
    have hnn2 : 0 ≤ ((c + d) / 2) ^ 2 := sq_nonneg _
    have := mul_le_mul h1 h2 (mul_nonneg hc hd) (sq_nonneg _)
    linarith
  have hsq : (((a + b) / 2) * ((c + d) / 2)) ^ 2 ≤ (((a + b + c + d) / 4) ^ 2) ^ 2 := by
    have hnn : 0 ≤ ((a + b) / 2) * ((c + d) / 2) := by positivity
    nlinarith
  calc
    a * b * c * d = (a * b) * (c * d) := by ring
    _ ≤ (((a + b) / 2) * ((c + d) / 2)) ^ 2 := h12
    _ ≤ (((a + b + c + d) / 4) ^ 2) ^ 2 := hsq
    _ = ((a + b + c + d) / 4) ^ 4 := by ring

private lemma amgm8 {a1 a2 a3 a4 a5 a6 a7 a8 : ℚ}
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) (h7 : 0 ≤ a7) (h8 : 0 ≤ a8) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 ≤
      ((a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) / 8) ^ 8 := by
  set u := (a1 + a2 + a3 + a4) / 4
  set v := (a5 + a6 + a7 + a8) / 4
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have hp1 : a1 * a2 * a3 * a4 ≤ u ^ 4 := amgm4 h1 h2 h3 h4
  have hp2 : a5 * a6 * a7 * a8 ≤ v ^ 4 := amgm4 h5 h6 h7 h8
  have hmul : (a1 * a2 * a3 * a4) * (a5 * a6 * a7 * a8) ≤ (u * v) ^ 4 := by
    have hnn2 : 0 ≤ a5 * a6 * a7 * a8 := by positivity
    have := mul_le_mul hp1 hp2 hnn2 (by positivity)
    linarith [show u ^ 4 * v ^ 4 = (u * v) ^ 4 by ring]
  have huv : u * v ≤ ((u + v) / 2) ^ 2 := amgm2
  have huv4 : (u * v) ^ 4 ≤ (((u + v) / 2) ^ 2) ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg hu hv) huv 4
  have hsum_eq : (u + v) / 2 = (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) / 8 := by
    simp only [u, v]; ring
  calc
    a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8
        = (a1 * a2 * a3 * a4) * (a5 * a6 * a7 * a8) := by ring
    _ ≤ (u * v) ^ 4 := hmul
    _ ≤ (((u + v) / 2) ^ 2) ^ 4 := huv4
    _ = ((a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) / 8) ^ 8 := by rw [← pow_mul, hsum_eq]

private lemma prod_le_avg_pow_eight_list (l : List ℕ) (hl : l.length = 8)
    (f : ℕ → ℚ) (hf : ∀ x ∈ l, 0 ≤ f x) :
    (l.map f).prod ≤ ((l.map f).sum / 8) ^ 8 := by
  match l, hl with
  | [x1, x2, x3, x4, x5, x6, x7, x8], _ =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero]
    have h := amgm8
      (hf x1 (by simp)) (hf x2 (by simp)) (hf x3 (by simp)) (hf x4 (by simp))
      (hf x5 (by simp)) (hf x6 (by simp)) (hf x7 (by simp)) (hf x8 (by simp))
    have heq1 : f x1 * (f x2 * (f x3 * (f x4 * (f x5 * (f x6 * (f x7 * f x8)))))) =
        f x1 * f x2 * f x3 * f x4 * f x5 * f x6 * f x7 * f x8 := by ring
    have heq2 : f x1 + (f x2 + (f x3 + (f x4 + (f x5 + (f x6 + (f x7 + f x8)))))) =
        f x1 + f x2 + f x3 + f x4 + f x5 + f x6 + f x7 + f x8 := by ring
    rw [heq1, heq2]
    exact h

private lemma prod_le_avg_pow_eight (s : Finset ℕ) (hs : s.card = 8)
    (f : ℕ → ℚ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∏ x ∈ s, f x ≤ ((∑ x ∈ s, f x) / 8) ^ 8 := by
  have hlen : s.toList.length = 8 := by rw [Finset.length_toList, hs]
  have hprod : ∏ x ∈ s, f x = (s.toList.map f).prod := by
    change (s.val.map f).prod = _
    rw [← Finset.coe_toList s]
    rfl
  have hsum : ∑ x ∈ s, f x = (s.toList.map f).sum := by
    change (s.val.map f).sum = _
    rw [← Finset.coe_toList s]
    rfl
  rw [hprod, hsum]
  exact prod_le_avg_pow_eight_list s.toList hlen f (fun x hx => hf x (Finset.mem_toList.mp hx))

theorem h1_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2.H1 := by
  intro n hn hodd _ hdef h3 hcard hv3
  exfalso
  have hn0 : n ≠ 0 := hodd.pos.ne'
  set a := n.factorization 3 with ha_def
  have hdvd3a : 3 ^ a ∣ n := Nat.ordProj_dvd n 3
  set r := n / 3 ^ a with hr_def
  have hfac3 : 3 ^ a * r = n := Nat.mul_div_cancel' hdvd3a
  have hr0 : r ≠ 0 := by
    intro hr; rw [hr, mul_zero] at hfac3; exact hn0 hfac3.symm
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  have h3ndvd : ¬ 3 ∣ r := by
    intro h3r
    obtain ⟨t, ht⟩ := h3r
    have hdvd_succ : 3 ^ (a + 1) ∣ n := ⟨t, by rw [← hfac3, ht, pow_succ]; ring⟩
    have hle := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hn0).mp hdvd_succ
    omega
  have hcop : Nat.Coprime (3 ^ (a - 1)) r :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3ndvd).pow_left (a - 1)
  set m := 3 ^ (a - 1) * r with hm_def
  have hm_mul : 3 * m = n := by
    rw [hm_def, ← hfac3, ← mul_assoc, ← pow_succ', show a - 1 + 1 = a by omega]
  have hm_pos : 0 < m := mul_pos (pow_pos (by decide) _) hr_pos
  have hm_mem : m ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨3, by linarith⟩, by omega⟩
  have hm_defic : m.Deficient := hdef m hm_mem
  have hsig_m_lt : sigma 1 m < 2 * m := by
    rw [Nat.Deficient] at hm_defic
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig_m_eq : sigma 1 m = sigma 1 (3 ^ (a - 1)) * sigma 1 r :=
    isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsig_3_q : ((sigma 1 (3 ^ (a - 1)) : ℕ) : ℚ) * 2 = (3 : ℚ) ^ a - 1 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    have ha1 : a - 1 + 1 = a := by omega
    rw [ha1]
    push_cast
    have hgeom := mul_geom_sum (3 : ℚ) a
    linarith
  have hsig_r_lt : ((sigma 1 r : ℕ) : ℚ) / (r : ℚ) < 27 / 20 := by
    have hlt_q : ((sigma 1 (3 ^ (a - 1)) : ℕ) : ℚ) * ((sigma 1 r : ℕ) : ℚ) <
        2 * (3 : ℚ) ^ (a - 1) * (r : ℚ) := by
      have : sigma 1 (3 ^ (a - 1)) * sigma 1 r < 2 * (3 ^ (a - 1) * r) := by
        rw [← hsig_m_eq, ← hm_def]; exact hsig_m_lt
      have hcast : ((sigma 1 (3 ^ (a - 1)) * sigma 1 r : ℕ) : ℚ) <
          ((2 * (3 ^ (a - 1) * r) : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have hmul2 : ((3 : ℚ) ^ a - 1) * ((sigma 1 r : ℕ) : ℚ) <
        4 * (3 : ℚ) ^ (a - 1) * (r : ℚ) := by
      nlinarith [hsig_3_q]
    have h3a_eq : (3 : ℚ) ^ a = 3 * (3 : ℚ) ^ (a - 1) := by
      rw [← pow_succ', show a - 1 + 1 = a by omega]
    have h3a_ge : (27 : ℚ) ≤ (3 : ℚ) ^ (a - 1) := by
      have hpow_nat : 3 ^ 3 ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_q : ((3 ^ 3 : ℕ) : ℚ) ≤ ((3 ^ (a - 1) : ℕ) : ℚ) := by exact_mod_cast hpow_nat
      push_cast at hpow_q
      linarith
    have hcoef : 80 * (3 : ℚ) ^ (a - 1) ≤ 27 * ((3 : ℚ) ^ a - 1) := by linarith
    have hsr_nn : (0 : ℚ) ≤ ((sigma 1 r : ℕ) : ℚ) := by positivity
    have h3_pos : (0 : ℚ) < (3 : ℚ) ^ (a - 1) := by positivity
    have hr_q_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr_pos
    rw [div_lt_iff₀ hr_q_pos]
    have h80 : 80 * (3 : ℚ) ^ (a - 1) * ((sigma 1 r : ℕ) : ℚ) ≤
        27 * ((3 : ℚ) ^ a - 1) * ((sigma 1 r : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_right hcoef hsr_nn
    have h108 : 27 * ((3 : ℚ) ^ a - 1) * ((sigma 1 r : ℕ) : ℚ) <
        108 * (3 : ℚ) ^ (a - 1) * (r : ℚ) := by linarith
    nlinarith
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩
  have hr_pf : r.primeFactors = n.primeFactors.erase 3 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpr, _⟩
      refine ⟨?_, hp, dvd_trans hpr ⟨3 ^ a, by linarith⟩, hn0⟩
      intro hp3; subst hp3; exact h3ndvd hpr
    · rintro ⟨hp3, hp, hpn, _⟩
      refine ⟨hp, ?_, hr0⟩
      rw [← hfac3] at hpn
      have hcop_p : Nat.Coprime p (3 ^ a) :=
        ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr hp3).pow_right a
      exact hcop_p.dvd_of_dvd_mul_left hpn
  have hr_card : r.primeFactors.card = 8 := by
    rw [hr_pf, Finset.card_erase_of_mem h3mem, hcard]
  have hsum_lt : ∑ p ∈ r.primeFactors, (1 / (p : ℚ)) < 7 / 20 := by
    have hprod_ge : ∏ p ∈ r.primeFactors, (1 + 1 / (p : ℚ)) ≤
        ((sigma 1 r : ℕ) : ℚ) / (r : ℚ) := by
      rw [sigma_div_eq_prod r hr0]
      apply Finset.prod_le_prod
      · intro p _; positivity
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have he1 : 1 ≤ r.factorization p :=
          hpp.factorization_pos_of_dvd hr0 (Nat.dvd_of_mem_primeFactors hp)
        exact one_add_inv_le_sigma_prime_pow p (r.factorization p) hpp he1
    have hlin := one_add_sum_le_prod_one_add r.primeFactors (fun p => 1 / (p : ℚ))
      (fun p _ => by positivity)
    linarith
  have hprod_inv_lt : ∏ p ∈ r.primeFactors, (1 / (p : ℚ)) < (7 / 160 : ℚ) ^ 8 := by
    have ham := prod_le_avg_pow_eight r.primeFactors hr_card (fun p => 1 / (p : ℚ))
      (fun p _ => by positivity)
    have hsum_nn : (0 : ℚ) ≤ ∑ p ∈ r.primeFactors, (1 / (p : ℚ)) :=
      Finset.sum_nonneg (fun p _ => by positivity)
    have havg_lt : (∑ p ∈ r.primeFactors, (1 / (p : ℚ))) / 8 < 7 / 160 := by linarith
    have hpow_lt : ((∑ p ∈ r.primeFactors, (1 / (p : ℚ))) / 8) ^ 8 < (7 / 160 : ℚ) ^ 8 :=
      pow_lt_pow_left₀ havg_lt (by positivity) (by decide)
    linarith
  have hprod_dvd : ∏ p ∈ r.primeFactors, p ∣ r := Nat.prod_primeFactors_dvd r
  have hprod_le_r : ∏ p ∈ r.primeFactors, p ≤ r := Nat.le_of_dvd hr_pos hprod_dvd
  have hr_lt : r < 31866355454 := by
    have h3_22 : 3 ^ 22 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) hv3
    have hmul_le : 3 ^ 22 * r ≤ n := by
      calc 3 ^ 22 * r ≤ 3 ^ a * r := Nat.mul_le_mul_right r h3_22
        _ = n := hfac3
    have hlt_n : 3 ^ 22 * r < 10 ^ 21 := lt_of_le_of_lt hmul_le hn
    omega
  have hprod_pos : (0 : ℚ) < ((∏ p ∈ r.primeFactors, p : ℕ) : ℚ) := by
    have : 0 < ∏ p ∈ r.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast this
  have hprod_lt_q : ((∏ p ∈ r.primeFactors, p : ℕ) : ℚ) < 31866355454 := by
    have : ∏ p ∈ r.primeFactors, p < 31866355454 := lt_of_le_of_lt hprod_le_r hr_lt
    exact_mod_cast this
  have hprod_inv_eq : ∏ p ∈ r.primeFactors, (1 / (p : ℚ)) =
      1 / ((∏ p ∈ r.primeFactors, p : ℕ) : ℚ) := by
    simp only [one_div, Finset.prod_inv_distrib, Nat.cast_prod]
  rw [hprod_inv_eq] at hprod_inv_lt
  have hinv_gt : (1 : ℚ) / 31866355454 < 1 / ((∏ p ∈ r.primeFactors, p : ℕ) : ℚ) := by
    rw [one_div_lt_one_div (by positivity) hprod_pos]
    exact hprod_lt_q
  have hnum : (7 / 160 : ℚ) ^ 8 < (1 : ℚ) / 31866355454 := by norm_num
  linarith

end Erdos470H4R2H1Proof

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2.H1 :=
  Erdos470H4R2H1Proof.h1_proof
