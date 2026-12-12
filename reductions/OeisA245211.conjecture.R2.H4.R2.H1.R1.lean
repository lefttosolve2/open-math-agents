import OMAReductions.R_OeisA245211_conjecture_R2_H4_R2

/-!
# Reduction of `OeisA245211.conjecture.R2.H4.R2.H1` (`ω n = 2`)

Eliminates `a = 1` and `b = 1` completely from `n = p^a * q^b` (`p < q` odd primes,
`¬ Squarefree n`, `OeisA245211.a n = n`), proves the coprimality/divisibility constraints
`p^a ∣ S_b(q)` and `q^b ∣ S_a(p)` and the sharp lower bounds `a * (b + 1) < p` and
`b * (a + 1) < q`, and splits the remaining `2 ≤ a, 2 ≤ b` case into:
- `H1`: `a = 2` and `2 ≤ b`,
- `H2`: `3 ≤ a` and `2 ≤ b`.
-/

open Finset OeisA245211 OMA.R_OeisA245211_conjecture_R2_H4_R2

namespace OMA.R_OeisA245211_conjecture_R2_H4_R2_H1_R1

/-- Local factor `S_e(p) = ∑_{j=0}^e (j + 1) p^j`. -/
private def localSum (p e : ℕ) : ℕ := ∑ j ∈ Finset.range (e + 1), p ^ j * (j + 1)

private lemma localSum_one (p : ℕ) : localSum p 1 = 2 * p + 1 := by
  simp [localSum, Finset.sum_range_succ]
  ring

private lemma localSum_two (p : ℕ) : localSum p 2 = 3 * p ^ 2 + 2 * p + 1 := by
  simp [localSum, Finset.sum_range_succ]
  ring

private lemma localSum_mod_prime {p e : ℕ} (hp : p.Prime) : localSum p e % p = 1 := by
  rw [localSum, Finset.sum_range_succ']
  simp only [pow_zero, zero_add, mul_one]
  rw [Nat.add_mod, Finset.sum_nat_mod]
  have hzero : ∀ i ∈ Finset.range e, (p ^ (i + 1) * (i + 1 + 1)) % p = 0 := by
    intro i _
    rw [pow_succ', mul_assoc, Nat.mul_mod_right]
  rw [Finset.sum_eq_zero hzero]
  simp [Nat.mod_eq_of_lt hp.one_lt]

private lemma localSum_coprime {p e : ℕ} (hp : p.Prime) : (localSum p e).Coprime (p ^ e) := by
  refine Nat.Coprime.pow_right e ?_
  refine Nat.Coprime.symm ((hp.coprime_iff_not_dvd).mpr ?_)
  intro hd
  have hmod := Nat.mod_eq_zero_of_dvd hd
  rw [localSum_mod_prime hp] at hmod
  omega

private lemma localSum_strict_two_terms {p e : ℕ} (he : 2 ≤ e) :
    p ^ e * (e + 1) + p ^ (e - 1) * e < localSum p e := by
  have hsub : ({e, e - 1, 0} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hne1 : e ∉ ({e - 1, 0} : Finset ℕ) := by simp; omega
  have hne2 : e - 1 ∉ ({0} : Finset ℕ) := by simp; omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Nat.zero_le _) (f := fun j => p ^ j * (j + 1))
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton] at hsum
  simp only [pow_zero, one_mul, zero_add] at hsum
  change p ^ e * (e + 1) + (p ^ (e - 1) * (e - 1 + 1) + 1) ≤ localSum p e at hsum
  rw [Nat.sub_add_cancel (by omega : 1 ≤ e)] at hsum
  omega

private lemma localSum_strict_top {p e : ℕ} (he : 1 ≤ e) :
    p ^ e * (e + 1) < localSum p e := by
  have hsub : ({e, 0} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hne : e ∉ ({0} : Finset ℕ) := by simp; omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Nat.zero_le _) (f := fun j => p ^ j * (j + 1))
  rw [Finset.sum_insert hne, Finset.sum_singleton] at hsum
  simp only [pow_zero, one_mul, zero_add] at hsum
  change p ^ e * (e + 1) + 1 ≤ localSum p e at hsum
  omega

private lemma exponent_lt_prime {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (heq : localSum p a * localSum q b = p ^ a * q ^ b * ((a + 1) * (b + 1) + 1)) :
    a * (b + 1) < p := by
  have h1 := localSum_strict_two_terms (p := p) ha
  have h2 := localSum_strict_top (p := q) hb
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have hpa_pos : 0 < p ^ a := pow_pos hp_pos a
  have hqb_pos : 0 < q ^ b := pow_pos hq_pos b
  have hmul : (p ^ a * (a + 1) + p ^ (a - 1) * a) * (q ^ b * (b + 1)) <
      localSum p a * localSum q b := by
    have hA : p ^ a * (a + 1) + p ^ (a - 1) * a < localSum p a := h1
    have hB : 0 < q ^ b * (b + 1) := Nat.mul_pos hqb_pos (by omega)
    have hC : q ^ b * (b + 1) < localSum q b := h2
    nlinarith
  rw [heq] at hmul
  have hmul_p := Nat.mul_lt_mul_of_pos_left hmul hp_pos
  have hpe : p * p ^ (a - 1) = p ^ a := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hL : p * ((p ^ a * (a + 1) + p ^ (a - 1) * a) * (q ^ b * (b + 1))) =
      p ^ a * q ^ b * ((p * (a + 1) + a) * (b + 1)) := by
    calc p * ((p ^ a * (a + 1) + p ^ (a - 1) * a) * (q ^ b * (b + 1)))
        = (p * p ^ a * (a + 1) + (p * p ^ (a - 1)) * a) * (q ^ b * (b + 1)) := by ring
      _ = (p * p ^ a * (a + 1) + p ^ a * a) * (q ^ b * (b + 1)) := by rw [hpe]
      _ = p ^ a * q ^ b * ((p * (a + 1) + a) * (b + 1)) := by ring
  have hR : p * (p ^ a * q ^ b * ((a + 1) * (b + 1) + 1)) =
      p ^ a * q ^ b * (p * ((a + 1) * (b + 1) + 1)) := by ring
  rw [hL, hR] at hmul_p
  have hlt := Nat.lt_of_mul_lt_mul_left hmul_p
  nlinarith

private lemma geom_sum_tail_id (p a : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ j ∈ Finset.range a, p ^ j * (j + 1)) + ∑ j ∈ Finset.range a, p ^ j =
      a * p ^ a := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_add]
    zify [hp] at ih ⊢
    nlinarith [pow_succ p k]

private lemma elim_a_one {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hb : 2 ≤ b)
    (hdvd : q ^ b ∣ localSum p 1) : False := by
  rw [localSum_one] at hdvd
  have hle : q ^ b ≤ 2 * p + 1 := Nat.le_of_dvd (by omega) hdvd
  have hq2 : q ^ 2 ≤ q ^ b := Nat.pow_le_pow_right hq.pos hb
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

private lemma elim_b_one {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hodd_p : Odd p)
    (hpq : p < q) (ha : 2 ≤ a)
    (heq : localSum p a * localSum q 1 = p ^ a * q * ((a + 1) * 2 + 1)) : False := by
  have hcop_p : (localSum p a).Coprime (p ^ a) := localSum_coprime hp
  have hcop_q : (localSum q 1).Coprime q := by
    simpa using localSum_coprime (p := q) (e := 1) hq
  have hpa_dvd : p ^ a ∣ localSum q 1 := by
    have : p ^ a ∣ localSum p a * localSum q 1 := by rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (hcop_p.symm).dvd_of_dvd_mul_left this
  have hq_dvd : q ∣ localSum p a := by
    have : q ∣ localSum p a * localSum q 1 := by rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact (hcop_q.symm).dvd_of_dvd_mul_right this
  obtain ⟨u, hu⟩ := hq_dvd
  obtain ⟨v, hv⟩ := hpa_dvd
  have huv : u * v = 2 * a + 3 := by
    have h0 : p ^ a * q * (u * v) = p ^ a * q * ((a + 1) * 2 + 1) := by
      calc p ^ a * q * (u * v) = (q * u) * (p ^ a * v) := by ring
        _ = localSum p a * localSum q 1 := by rw [← hu, ← hv]
        _ = p ^ a * q * ((a + 1) * 2 + 1) := heq
    have hpq0 : 0 < p ^ a * q := Nat.mul_pos (pow_pos hp.pos a) hq.pos
    exact (Nat.mul_left_cancel hpq0 h0).trans (by ring)
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun h => by simp [h] at huv)
  have hu_le : u ≤ 2 * a + 3 := by
    rw [← huv]
    exact Nat.le_mul_of_pos_right u (Nat.pos_of_ne_zero (fun h => by simp [h] at huv))
  have hp_gt : 2 * a < p := by
    have := exponent_lt_prime hp hq ha (le_refl 1) (by simpa using heq)
    omega
  have hp_ge : 2 * a + 1 ≤ p := hp_gt
  rw [localSum_one] at hv
  -- 2 * localSum p a = (2*a + 3) * p^a - u
  have h2S : 2 * localSum p a + u = (2 * a + 3) * p ^ a := by
    calc 2 * localSum p a + u = 2 * (q * u) + u := by rw [hu]
      _ = (2 * q + 1) * u := by ring
      _ = (p ^ a * v) * u := by rw [hv]
      _ = (u * v) * p ^ a := by ring
      _ = (2 * a + 3) * p ^ a := by rw [huv]
  let R := ∑ j ∈ Finset.range a, p ^ j * (j + 1)
  have hSR : localSum p a = (a + 1) * p ^ a + R := by
    rw [localSum, Finset.sum_range_succ, add_comm]
    congr 1; ring
  have hRu : p ^ a = 2 * R + u := by
    rw [hSR] at h2S
    nlinarith
  have hgeom := geom_sum_tail_id p a hp.one_lt.le
  change (p - 1) * R + ∑ j ∈ Finset.range a, p ^ j = a * p ^ a at hgeom
  have hpow_ge : p ^ (a - 1) ≤ ∑ j ∈ Finset.range a, p ^ j :=
    Finset.single_le_sum (f := fun j => p ^ j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hkey : (p - 1) * u = (p - 1 - 2 * a) * p ^ a + 2 * ∑ j ∈ Finset.range a, p ^ j := by
    zify [hp.one_lt.le, show 2 * a ≤ p - 1 by omega] at hRu hgeom ⊢
    nlinarith
  by_cases ha2 : a = 2
  · subst a
    by_cases hp5 : p = 5
    · subst p
      have hR : R = 11 := by decide
      have : u = 3 := by omega
      rw [this] at huv
      omega
    · have hp7 : 7 ≤ p := by
        obtain ⟨k, rfl⟩ := hodd_p
        omega
      have hR : R = 2 * p + 1 := by
        simp [R, Finset.sum_range_succ]; ring
      have : u ≤ 7 := by omega
      nlinarith
  · have ha3 : 3 ≤ a := by omega
    have hp7 : 7 ≤ p := by omega
    have h2p : 2 * p ^ (a - 1) ≤ (p - 1) * u := by
      have : 2 * ∑ j ∈ Finset.range a, p ^ j ≤ (p - 1) * u := by omega
      omega
    have hpu : (p - 1) * u ≤ (p - 1) * (2 * a + 3) := Nat.mul_le_mul_left _ hu_le
    have hpa2 : p ^ 2 ≤ p ^ (a - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hle : 2 * p ^ 2 ≤ (p - 1) * (p + 2) := by nlinarith
    zify [show 1 ≤ p by omega] at hle
    nlinarith

/-- Remaining `a = 2, 2 ≤ b` case with sharp prime-factor and coprimality bounds. -/
def H1 : Prop :=
  ∀ p q b : ℕ, p.Prime → q.Prime → Odd p → p < q → 2 ≤ b →
    2 * (b + 1) < p → b * 3 < q →
    p ^ 2 ∣ (∑ j ∈ Finset.range (b + 1), q ^ j * (j + 1)) →
    q ^ b ∣ (3 * p ^ 2 + 2 * p + 1) →
    (3 * p ^ 2 + 2 * p + 1) * (∑ j ∈ Finset.range (b + 1), q ^ j * (j + 1)) ≠
      p ^ 2 * q ^ b * (3 * (b + 1) + 1)

/-- Remaining `3 ≤ a, 2 ≤ b` case with sharp prime-factor and coprimality bounds. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → Odd p → p < q → 3 ≤ a → 2 ≤ b →
    a * (b + 1) < p → b * (a + 1) < q →
    p ^ a ∣ (∑ j ∈ Finset.range (b + 1), q ^ j * (j + 1)) →
    q ^ b ∣ (∑ j ∈ Finset.range (a + 1), p ^ j * (j + 1)) →
    (∑ j ∈ Finset.range (a + 1), p ^ j * (j + 1)) *
      (∑ j ∈ Finset.range (b + 1), q ^ j * (j + 1)) ≠
      p ^ a * q ^ b * ((a + 1) * (b + 1) + 1)

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R2.H1 := by
  classical
  intro h1 h2 n hn hcard hns hfix
  have hodd : Odd n := by
    rcases a_odd_of_fixed n hn hfix with rfl | h
    · exact absurd (by decide +kernel : Squarefree 21) hns
    · exact h
  obtain ⟨p₁, p₂, hne, hpf⟩ := Finset.card_eq_two.mp hcard
  have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  wlog hpq : p₁ < p₂ generalizing p₁ p₂
  · exact this p₂ p₁ hne.symm (by rw [hpf, Finset.pair_comm]) hp₂ hp₁ (by omega)
  let a := n.factorization p₁
  let b := n.factorization p₂
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
    (by rw [Nat.support_factorization, hpf]; simp))
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
    (by rw [Nat.support_factorization, hpf]; simp))
  have hn_eq : n = p₁ ^ a * p₂ ^ b := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    rw [hpf, Finset.prod_pair hne]
  have hab_ns : 2 ≤ a ∨ 2 ≤ b := by
    by_contra! h
    have ha' : a = 1 := by omega
    have hb' : b = 1 := by omega
    rw [ha', hb', pow_one, pow_one] at hn_eq
    have hsq : Squarefree (p₁ * p₂) := by
      rw [Nat.squarefree_mul (Nat.coprime_primes hp₁ hp₂ |>.mpr hne)]
      exact ⟨hp₁.squarefree, hp₂.squarefree⟩
    exact hns (hn_eq ▸ hsq)
  have hodd_p₁ : Odd p₁ := by
    have : p₁ ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) _
    exact hodd.of_dvd_nat this
  have hsum := sum_all_eq n hn
  rw [hfix, prod_formula hn.ne', card_divisors_prod hn.ne'] at hsum
  rw [hpf, Finset.prod_pair hne, Finset.prod_pair hne] at hsum
  change localSum p₁ a * localSum p₂ b = n + n * ((a + 1) * (b + 1)) at hsum
  have heq : localSum p₁ a * localSum p₂ b = p₁ ^ a * p₂ ^ b * ((a + 1) * (b + 1) + 1) := by
    rw [← hn_eq]; linarith
  have hpa_dvd : p₁ ^ a ∣ localSum p₂ b := by
    have : p₁ ^ a ∣ localSum p₁ a * localSum p₂ b := by rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (localSum_coprime hp₁).symm.dvd_of_dvd_mul_left this
  have hqb_dvd : p₂ ^ b ∣ localSum p₁ a := by
    have : p₂ ^ b ∣ localSum p₁ a * localSum p₂ b := by rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact (localSum_coprime hp₂).symm.dvd_of_dvd_mul_right this
  by_cases ha_one : a = 1
  · rw [ha_one] at hqb_dvd
    have hb2 : 2 ≤ b := by omega
    exact elim_a_one hp₁ hp₂ hpq hb2 hqb_dvd
  have ha2 : 2 ≤ a := by omega
  by_cases hb_one : b = 1
  · rw [hb_one, pow_one] at heq
    exact elim_b_one hp₁ hp₂ hodd_p₁ hpq ha2 heq
  have hb2 : 2 ≤ b := by omega
  have hp_lt := exponent_lt_prime hp₁ hp₂ ha2 hb1 heq
  have hq_lt := exponent_lt_prime hp₂ hp₁ hb2 ha1 (by
    rw [mul_comm (localSum p₂ b), mul_comm (p₂ ^ b), mul_comm (b + 1)]; exact heq)
  by_cases ha_two : a = 2
  · rw [ha_two] at hpa_dvd hqb_dvd heq hp_lt hq_lt
    rw [localSum_two] at hqb_dvd heq
    dsimp [localSum] at hpa_dvd heq
    exact h1 p₁ p₂ b hp₁ hp₂ hodd_p₁ hpq hb2 hp_lt hq_lt hpa_dvd hqb_dvd heq
  · have ha3 : 3 ≤ a := by omega
    dsimp [localSum] at hpa_dvd hqb_dvd heq
    exact h2 p₁ p₂ a b hp₁ hp₂ hodd_p₁ hpq ha3 hb2 hp_lt hq_lt hpa_dvd hqb_dvd heq

end OMA.R_OeisA245211_conjecture_R2_H4_R2_H1_R1
