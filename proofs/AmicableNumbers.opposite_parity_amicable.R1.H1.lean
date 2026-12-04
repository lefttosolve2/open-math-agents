import OMAReductions.R_AmicableNumbers_opposite_parity_amicable_R1

-- Proof of AmicableNumbers.opposite_parity_amicable.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `AmicableNumbers.opposite_parity_amicable.R1.H1`

Proves the classic parity characterization of `σ 1 n`:
1. Write `n = 2 ^ e * m` with `Odd m` (`e = n.factorization 2`). Multiplicativity of `σ 1` yields
   `Odd (σ 1 m)`.
2. Every divisor `d ∣ m` of an odd `m` is odd, so `σ 1 m ≡ m.divisors.card (mod 2)`.
3. Pairing `d ↔ m / d` on `m.divisors` shows `Odd m.divisors.card` forces a fixed point `d = m / d`,
   so `m = d ^ 2`.
4. Splitting `e = 2 * q` or `e = 2 * q + 1` gives `n = (2^q * d)^2` or `n = 2 * (2^q * d)^2`;
   if `Odd n`, then `e = 0` and `n = d^2` with `Odd d`.
-/

namespace OMA.P_AmicableNumbers_opposite_parity_amicable_R1_H1

open scoped ArithmeticFunction.sigma

def oddPart (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then oddPart (n / 2)
  else n
termination_by n
decreasing_by omega

lemma oddPart_spec (n : ℕ) (hn : 1 ≤ n) :
    Odd (oddPart n) ∧ ∃ e : ℕ, n = 2 ^ e * oddPart n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [oddPart]
    rw [dif_neg (by omega)]
    by_cases hev : n % 2 = 0
    · rw [if_pos hev]
      obtain ⟨hodd, e, he⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨hodd, e + 1, ?_⟩
      have h2 : n = 2 * (n / 2) := by omega
      calc n = 2 * (n / 2) := h2
        _ = 2 * (2 ^ e * oddPart (n / 2)) := congrArg (2 * ·) he
        _ = 2 ^ (e + 1) * oddPart (n / 2) := by ring
    · rw [if_neg hev]
      exact ⟨Nat.odd_iff.mpr (by omega), 0, by simp⟩

lemma isSquare_of_odd_card_divisors {m : ℕ} (hm : 0 < m) (hodd : Odd m.divisors.card) :
    ∃ d : ℕ, m = d ^ 2 := by
  by_contra hnosq
  push Not at hnosq
  have hdisj : Disjoint
      (m.divisors.filter fun d => d < m / d)
      (m.divisors.filter fun d => m / d < d) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion :
      (m.divisors.filter fun d => d < m / d) ∪ (m.divisors.filter fun d => m / d < d) =
        m.divisors := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    · intro hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      rcases lt_trichotomy d (m / d) with hlt | heq | hgt
      · exact Or.inl ⟨hd, hlt⟩
      · exfalso
        apply hnosq d
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
        rw [← heq] at hmul
        rw [sq, hmul]
      · exact Or.inr ⟨hd, hgt⟩
  have hbij : (m.divisors.filter fun d => d < m / d).card =
      (m.divisors.filter fun d => m / d < d).card := by
    refine Finset.card_bij (fun d _ => m / d) ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdiv, hlt⟩ := Finset.mem_filter.mp hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hdiv
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, by omega⟩, ?_⟩
      rw [Nat.div_div_self hd_dvd (by omega)]
      exact hlt
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 : d₁ ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
      have h2 : d₂ ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
      have := congrArg (m / ·) heq
      rwa [Nat.div_div_self h1 (by omega), Nat.div_div_self h2 (by omega)] at this
    · intro d hd
      obtain ⟨hdiv, hgt⟩ := Finset.mem_filter.mp hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hdiv
      refine ⟨m / d, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, Nat.ne_of_gt hm⟩, ?_⟩,
        Nat.div_div_self hd_dvd (Nat.ne_of_gt hm)⟩
      rw [Nat.div_div_self hd_dvd (Nat.ne_of_gt hm)]
      exact hgt
  have hcard : m.divisors.card = 2 * (m.divisors.filter fun d => d < m / d).card := by
    calc m.divisors.card
        = ((m.divisors.filter fun d => d < m / d) ∪
            (m.divisors.filter fun d => m / d < d)).card := congrArg Finset.card hunion.symm
      _ = (m.divisors.filter fun d => d < m / d).card +
            (m.divisors.filter fun d => m / d < d).card := Finset.card_union_of_disjoint hdisj
      _ = 2 * (m.divisors.filter fun d => d < m / d).card := by rw [← hbij]; omega
  obtain ⟨k, hk⟩ := hodd
  omega

lemma odd_card_divisors_of_odd_sigma {m : ℕ} (hm_odd : Odd m) (hsig : Odd (σ 1 m)) :
    Odd m.divisors.card := by
  have hsig_eq : σ 1 m = ∑ d ∈ m.divisors, d := by
    simp [ArithmeticFunction.sigma_apply]
  rw [hsig_eq] at hsig
  have hmod : (∑ d ∈ m.divisors, d) % 2 = m.divisors.card % 2 := by
    have h1 : (∑ d ∈ m.divisors, d) % 2 = (∑ d ∈ m.divisors, (d % 2)) % 2 := by
      rw [Finset.sum_nat_mod]
    have h2 : ∀ d ∈ m.divisors, d % 2 = 1 := by
      intro d hd
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hodd_d : Odd d := hm_odd.of_dvd_nat hdvd
      exact Nat.odd_iff.mp hodd_d
    rw [h1, Finset.sum_congr rfl h2]
    simp
  rw [Nat.odd_iff] at hsig ⊢
  omega

lemma square_or_twice_square_of_odd_sigma (n : ℕ) (h : Odd (σ 1 n)) :
    ∃ k : ℕ, n = k ^ 2 ∨ n = 2 * k ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0; simp at h
  obtain ⟨hodd_m, e, he⟩ := oddPart_spec n (by omega)
  set m := oddPart n
  have hcop : Nat.Coprime (2 ^ e) m := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h2 => by obtain ⟨k, hk⟩ := hodd_m; omega)).pow_left e
  have hmul : σ 1 n = σ 1 (2 ^ e) * σ 1 m := by
    rw [he]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [hmul] at h
  have hodd_sig_m : Odd (σ 1 m) := (Nat.odd_mul.mp h).2
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this] at hodd_m
    simp at hodd_m
  have hodd_card : Odd m.divisors.card := odd_card_divisors_of_odd_sigma hodd_m hodd_sig_m
  obtain ⟨d, hd⟩ := isSquare_of_odd_card_divisors hm_pos hodd_card
  rcases Nat.even_or_odd e with ⟨q, hq⟩ | ⟨q, hq⟩
  · refine ⟨2 ^ q * d, Or.inl ?_⟩
    rw [he, hq, hd]
    have : 2 ^ (q + q) = (2 ^ q) ^ 2 := by rw [pow_add, sq]
    rw [this]
    ring
  · refine ⟨2 ^ q * d, Or.inr ?_⟩
    rw [he, hq, hd]
    have hpow : 2 ^ (2 * q + 1) = 2 * (2 ^ q) ^ 2 := by
      rw [pow_succ, mul_comm 2 q, pow_mul]; ring
    rw [hpow]
    ring

lemma odd_square_of_odd_and_odd_sigma (n : ℕ) (hn : Odd n) (hsig : Odd (σ 1 n)) :
    ∃ k : ℕ, Odd k ∧ n = k ^ 2 := by
  obtain ⟨k, hsq | h2sq⟩ := square_or_twice_square_of_odd_sigma n hsig
  · refine ⟨k, ?_, hsq⟩
    rw [hsq, sq] at hn
    exact (Nat.odd_mul.mp hn).1
  · exfalso
    obtain ⟨t, ht⟩ := hn
    omega

end OMA.P_AmicableNumbers_opposite_parity_amicable_R1_H1

theorem OMA.solution : OMA.R_AmicableNumbers_opposite_parity_amicable_R1.H1 :=
  ⟨OMA.P_AmicableNumbers_opposite_parity_amicable_R1_H1.square_or_twice_square_of_odd_sigma,
   OMA.P_AmicableNumbers_opposite_parity_amicable_R1_H1.odd_square_of_odd_and_odd_sigma⟩
