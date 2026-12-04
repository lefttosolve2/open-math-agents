import OMAReductions.R_BetrothedNumbers_same_parity_betrothed_R1

-- Proof of BetrothedNumbers.same_parity_betrothed.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `BetrothedNumbers.same_parity_betrothed.R1.H1`

Proves for any same-parity betrothed pair `(m, n)` (`m ≠ n`):
1. Neither entry is `< 4` or prime (`σ 1 0 = 0`, `σ 1 1 = 1`, `p.Prime → σ 1 p = p + 1 = p + n + 1 → n = 0`).
2. Same parity implies `m + n + 1` is odd, so both `σ 1 m` and `σ 1 n` are odd.
3. By the parity-of-`σ₁` theorem (`Odd (σ 1 k) → ∃ u, k = u² ∨ k = 2 u²`), both `m` and `n` lie
   in `{u², 2 u²}`.
-/

namespace OMA.P_BetrothedNumbers_same_parity_betrothed_R1_H1

open BetrothedNumbers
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
    rw [oddPart, dif_neg (by omega)]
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

lemma square_or_twice_square_of_odd_sigma (n : ℕ) (h : Odd (σ 1 n)) :
    ∃ k : ℕ, n = k ^ 2 ∨ n = 2 * k ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0; simp at h
  obtain ⟨hodd_m, e, he⟩ := oddPart_spec n (by omega)
  set m := oddPart n
  have hcop : Nat.Coprime (2 ^ e) m := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h2 => by obtain ⟨k, hk⟩ := hodd_m; omega)).pow_left e
  have hmul : σ 1 n = σ 1 (2 ^ e) * σ 1 m := by
    rw [he]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [hmul] at h
  have hodd_sig_m : Odd (σ 1 m) := (Nat.odd_mul.mp h).2
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this] at hodd_m; simp at hodd_m
  have hsig_eq : σ 1 m = ∑ d ∈ m.divisors, d := by simp [ArithmeticFunction.sigma_apply]
  rw [hsig_eq] at hodd_sig_m
  have hodd_card : Odd m.divisors.card := by
    have hmod : (∑ d ∈ m.divisors, d) % 2 = m.divisors.card % 2 := by
      have h1 : (∑ d ∈ m.divisors, d) % 2 = (∑ d ∈ m.divisors, (d % 2)) % 2 := by
        rw [Finset.sum_nat_mod]
      have h2 : ∀ d ∈ m.divisors, d % 2 = 1 := fun d hd =>
        Nat.odd_iff.mp (hodd_m.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
      rw [h1, Finset.sum_congr rfl h2]; simp
    rw [Nat.odd_iff] at hodd_sig_m ⊢; omega
  obtain ⟨d, hd⟩ := isSquare_of_odd_card_divisors hm_pos hodd_card
  rcases Nat.even_or_odd e with ⟨q, hq⟩ | ⟨q, hq⟩
  · refine ⟨2 ^ q * d, Or.inl ?_⟩
    rw [he, hq, hd]
    have : 2 ^ (q + q) = (2 ^ q) ^ 2 := by rw [pow_add, sq]
    rw [this]; ring
  · refine ⟨2 ^ q * d, Or.inr ?_⟩
    rw [he, hq, hd]
    have hpow : 2 ^ (2 * q + 1) = 2 * (2 ^ q) ^ 2 := by
      rw [pow_succ, mul_comm 2 q, pow_mul]; ring
    rw [hpow]; ring

lemma betrothed_ge_four_and_not_prime {m n : ℕ} (h : IsBetrothed m n) :
    4 ≤ m ∧ ¬ m.Prime := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h1 := h.left
    simp at h1
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h2 := h.right
    simp at h2
  have hm1 : m ≠ 1 := by
    rintro rfl
    have h1 := h.left
    simp at h1
  have hnotp : ¬ m.Prime := by
    intro hp
    have h1 := h.left
    rw [ArithmeticFunction.sigma_apply, hp.divisors] at h1
    simp only [Finset.sum_pair hp.ne_one.symm, pow_one] at h1
    omega
  refine ⟨?_, hnotp⟩
  by_contra hlt
  have hle : m ≤ 3 := by omega
  interval_cases m
  · exact hm0 rfl
  · exact hm1 rfl
  · exact hnotp Nat.prime_two
  · exact hnotp Nat.prime_three

end OMA.P_BetrothedNumbers_same_parity_betrothed_R1_H1

open BetrothedNumbers in
open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_BetrothedNumbers_same_parity_betrothed_R1.H1 := by
  intro m n _ hbet hpar
  have hm := OMA.P_BetrothedNumbers_same_parity_betrothed_R1_H1.betrothed_ge_four_and_not_prime hbet
  have hsym : IsBetrothed n m := ⟨by rw [add_comm n m]; exact hbet.right, by rw [add_comm n m]; exact hbet.left⟩
  have hn := OMA.P_BetrothedNumbers_same_parity_betrothed_R1_H1.betrothed_ge_four_and_not_prime hsym
  have hodd_sum : Odd (m + n + 1) := by
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · have hn_ev := hpar.mp hm_ev
      obtain ⟨a, ha⟩ := hm_ev
      obtain ⟨b, hb⟩ := hn_ev
      exact ⟨a + b, by omega⟩
    · have hn_odd : Odd n := by
        rcases Nat.even_or_odd n with hn_ev | hn_odd
        · exact absurd (hpar.mpr hn_ev) (Nat.not_even_iff_odd.mpr hm_odd)
        · exact hn_odd
      obtain ⟨a, ha⟩ := hm_odd
      obtain ⟨b, hb⟩ := hn_odd
      exact ⟨a + b + 1, by omega⟩
  have hodd_sm : Odd (σ 1 m) := hbet.left ▸ hodd_sum
  have hodd_sn : Odd (σ 1 n) := hbet.right ▸ hodd_sum
  exact ⟨hm.1, hn.1, hm.2, hn.2,
    OMA.P_BetrothedNumbers_same_parity_betrothed_R1_H1.square_or_twice_square_of_odd_sigma m hodd_sm,
    OMA.P_BetrothedNumbers_same_parity_betrothed_R1_H1.square_or_twice_square_of_odd_sigma n hodd_sn⟩
