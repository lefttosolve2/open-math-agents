import OMAStatements.S_oeis_a361461

-- Reduction of A361461, the prime-or-one property of the lcm recurrence.
-- Credit: @para1lel (formal statement), @perturbedmuffin (quotient
-- reformulation and the obstruction at prime-square indices).
-- Divisibility persists along x, so a missing prime power can be tested
-- at the first index where that power, or a pair of powers, can matter.

namespace OMA.R_oeis_a361461_R1

open OMA.S_oeis_a361461

private theorem x_step {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) = x k + (x k).lcm (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

private theorem x_pos (k : ℕ) : 0 < x k := by
  induction k with
  | zero => decide
  | succ k ih =>
      by_cases hk : k = 0
      · subst k
        decide
      rw [x_step (by omega)]
      omega

private theorem x_dvd {j k : ℕ} (h : j ≤ k) : x j ∣ x k := by
  induction k, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih =>
      apply ih.trans
      by_cases hk : k = 0
      · subst k
        decide
      rw [x_step (by omega)]
      exact Nat.dvd_add dvd_rfl (Nat.dvd_lcm_left _ _)

private theorem x_multiplier {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) = x k * (1 + (k + 1) / (x k).gcd (k + 1)) := by
  rw [x_step hk, Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _),
    Nat.mul_add, Nat.mul_one]

private theorem b_quotient {k : ℕ} (hk : 1 ≤ k) :
    b k = (k + 1) / (x k).gcd (k + 1) := by
  rw [b, x_multiplier hk, Nat.mul_div_right _ (x_pos k)]
  exact Nat.add_sub_cancel_left 1 _

private theorem b_pos {k : ℕ} (hk : 1 ≤ k) : 0 < b k := by
  rw [b_quotient hk]
  exact Nat.div_pos (Nat.gcd_le_right _ (by omega)) (Nat.gcd_pos_of_pos_right _ (by omega))

private theorem b_factorization {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    (b k).factorization p = (k + 1).factorization p - (x k).factorization p := by
  rw [b_quotient hk, Nat.factorization_div (Nat.gcd_dvd_right _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (x_pos k).ne' (by omega)]
  rw [Finsupp.inf_apply]
  change (k + 1).factorization p - min ((x k).factorization p) ((k + 1).factorization p) = _
  omega

private theorem reaches_power {k d : ℕ} (hd : d ∣ k + 1) : x (d - 1) ∣ x k := by
  have hle := Nat.le_of_dvd (show 0 < k + 1 by omega) hd
  exact x_dvd (by omega)

private theorem prime_of_sparse_factors {n : ℕ} (hn : 0 < n) (hne : n ≠ 1)
    (hexp : ∀ p : ℕ, p.Prime → n.factorization p ≤ 1)
    (hpair : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      n.factorization p = 0 ∨ n.factorization q = 0) : n.Prime := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpos := hp.factorization_pos_of_dvd hn.ne' (Nat.minFac_dvd n)
  have hone : n.factorization p = 1 := by have := hexp p hp; omega
  have heq : n = p := by
    apply Nat.eq_of_factorization_eq hn.ne' hp.ne_zero
    intro q
    by_cases hqp : q = p
    · subst q
      rw [hone, hp.factorization_self]
    rw [hp.factorization, Finsupp.single_eq_of_ne hqp]
    by_cases hq : q.Prime
    · rcases hpair q p hq hp hqp with h | h
      · exact h
      · omega
    exact Nat.factorization_eq_zero_of_not_prime n hq
  exact heq.symm ▸ hp

/-- At a prime-power index, all but at most one copy of its prime are
already present in the previous term. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → 2 ≤ e → p ^ (e - 1) ∣ x (p ^ e - 1)

/-- At an index that is a product of two distinct prime powers, at least
one of those powers already divides the previous term. -/
def H2 : Prop :=
  ∀ p q e f : ℕ, p.Prime → q.Prime → p ≠ q → 0 < e → 0 < f →
    p ^ e ∣ x (p ^ e * q ^ f - 1) ∨ q ^ f ∣ x (p ^ e * q ^ f - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361461.main := by
  intro hpower hproduct
  ext k
  change (1 ≤ k ∧ x (k + 1) = 2 * x k) ↔ (1 ≤ k ∧ ¬ (b k).Prime)
  refine and_congr_right fun hk => ?_
  have hx : x (k + 1) = x k * (1 + b k) := by rw [b_quotient hk, x_multiplier hk]
  have hdbl : x (k + 1) = 2 * x k ↔ b k = 1 := by
    rw [hx, Nat.mul_comm 2 (x k)]
    constructor
    · intro h
      have := Nat.eq_of_mul_eq_mul_left (x_pos k) h
      omega
    · rintro h
      rw [h]
  rw [hdbl]
  refine ⟨fun h => h ▸ Nat.not_prime_one, fun hnp => ?_⟩
  by_contra hne
  apply hnp
  apply prime_of_sparse_factors (b_pos hk) hne
  · intro p hp
    rw [b_factorization hk]
    let e := (k + 1).factorization p
    change e - (x k).factorization p ≤ 1
    by_cases he : 2 ≤ e
    · have h := (hpower p e hp he).trans (reaches_power (Nat.ordProj_dvd (k + 1) p))
      have hle := (hp.pow_dvd_iff_le_factorization (x_pos k).ne').mp h
      omega
    · omega
  · intro p q hp hq hpq
    rw [b_factorization hk, b_factorization hk]
    let e := (k + 1).factorization p
    let f := (k + 1).factorization q
    change e - (x k).factorization p = 0 ∨ f - (x k).factorization q = 0
    by_cases he : 0 < e
    · by_cases hf : 0 < f
      · have hd : p ^ e * q ^ f ∣ k + 1 :=
          (Nat.coprime_pow_primes e f hp hq hpq).mul_dvd_of_dvd_of_dvd
            (Nat.ordProj_dvd (k + 1) p) (Nat.ordProj_dvd (k + 1) q)
        rcases hproduct p q e f hp hq hpq he hf with h | h
        · exact Or.inl (Nat.sub_eq_zero_of_le ((hp.pow_dvd_iff_le_factorization
            (x_pos k).ne').mp (h.trans (reaches_power hd))))
        · exact Or.inr (Nat.sub_eq_zero_of_le ((hq.pow_dvd_iff_le_factorization
            (x_pos k).ne').mp (h.trans (reaches_power hd))))
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)

end OMA.R_oeis_a361461_R1
