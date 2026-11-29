import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1
import Mathlib

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

/-! `Σ_{d ∣ n} d τ(d)` is multiplicative; evaluate it and `σ`, `τ` at `2^k` and at `p`. -/

lemma OMA.A245212.a_eq (n : ℕ) : OeisA245212.a n =
    2 * (n : ℤ) * (n.divisors.card : ℤ) - ((∑ d ∈ n.divisors, d * d.divisors.card : ℕ) : ℤ) := by
  unfold OeisA245212.a
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
    Nat.insert_self_properDivisors hn.ne']
  ring

noncomputable def OMA.A245212.G : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ζ

lemma OMA.A245212.G_apply (n : ℕ) : OMA.A245212.G n = ∑ d ∈ n.divisors, d * d.divisors.card := by
  unfold OMA.A245212.G
  rw [← natCoe_nat ζ, coe_mul_zeta_apply]
  simp [pmul_apply, id_apply, sigma_zero_apply]

lemma OMA.A245212.G_mult : OMA.A245212.G.IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta

lemma OMA.A245212.sum_two (k : ℕ) : ∑ i ∈ range (k + 1), 2 ^ i * (i + 1) = k * 2 ^ (k + 1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ, pow_succ]; ring

lemma OMA.A245212.geom_two (k : ℕ) : ∑ i ∈ range (k + 1), 2 ^ i + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ, pow_succ]; ring

lemma OMA.A245212.le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

lemma OMA.A245212.G_two_pow (k : ℕ) : OMA.A245212.G (2 ^ k) = k * 2 ^ (k + 1) + 1 := by
  rw [OMA.A245212.G_apply, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map,
    ← OMA.A245212.sum_two]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Function.Embedding.coeFn_mk]
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow Nat.prime_two]

lemma OMA.A245212.G_prime {p : ℕ} (hp : p.Prime) : OMA.A245212.G p = 1 + 2 * p := by
  rw [OMA.A245212.G_apply, hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.divisors_one,
    hp.divisors, Finset.card_pair hp.one_lt.ne]
  simp; ring

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H2_R1.H1 := by
  intro k p hk hodd hp
  have hcop : Nat.Coprime (2 ^ k) p := (Nat.coprime_two_left.mpr hodd).pow_left k
  have hG : OMA.A245212.G (2 ^ k * p) = (k * 2 ^ (k + 1) + 1) * (1 + 2 * p) := by
    rw [OMA.A245212.G_mult.map_mul_of_coprime hcop, OMA.A245212.G_two_pow, OMA.A245212.G_prime hp]
  have hτ : (2 ^ k * p).divisors.card = (k + 1) * 2 := by
    rw [← sigma_zero_apply, isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_zero_apply_prime_pow Nat.prime_two]
    have := sigma_zero_apply_prime_pow (i := 1) hp
    rw [pow_one] at this
    rw [this]
  have hσ : σ 1 (2 ^ k * p) + (p + 1) = 2 ^ (k + 1) * (p + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow Nat.prime_two]
    have := sigma_one_apply_prime_pow (i := 1) hp
    rw [pow_one] at this
    rw [this, ← OMA.A245212.geom_two k]
    simp [Finset.sum_range_succ]
    ring
  rw [OMA.A245212.a_eq, ← OMA.A245212.G_apply, hG, hτ]
  intro h
  have h2A : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  rw [h2A] at h hσ
  set A := 2 ^ k with hA
  obtain ⟨s, hs⟩ : ∃ s, 2 * A = s + 1 := ⟨2 * A - 1, by have := Nat.one_le_two_pow (n := k); omega⟩
  have hσ' : (σ 1 (A * p) : ℤ) = (s : ℤ) * (p + 1) := by
    have : (σ 1 (A * p) : ℤ) + (p + 1) = (2 * A : ℕ) * (p + 1) := by exact_mod_cast hσ
    rw [hs] at this; push_cast at this; linarith
  rw [hσ'] at h
  push_cast at h
  have hkey : ((p * s : ℕ) : ℤ) = (((k + 1) * (2 * A) : ℕ) : ℤ) := by
    push_cast
    have hs' : (2 * (A : ℤ)) = s + 1 := by exact_mod_cast hs
    linear_combination h + (-2 * (p : ℤ) - 1) * hs'
  have hkey' : p * s = (k + 1) * (2 * A) := by exact_mod_cast hkey
  have hdvd : s ∣ (k + 1) * (2 * A) := ⟨p, by rw [← hkey', mul_comm]⟩
  have hc : Nat.Coprime s (2 * A) := by
    rw [hs, add_comm, Nat.coprime_add_self_right]; exact Nat.coprime_one_right s
  have h3 : s ∣ k + 1 := hc.dvd_of_dvd_mul_right hdvd
  have h4 : s ≤ k + 1 := Nat.le_of_dvd (by omega) h3
  have h5 : k + 1 ≤ A := hA ▸ OMA.A245212.le_two_pow k
  omega
