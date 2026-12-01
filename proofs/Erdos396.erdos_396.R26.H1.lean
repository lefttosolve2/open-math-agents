import OMAReductions.R_Erdos396_erdos_396_R26
import Mathlib

/-!
Proof of step `Erdos396.erdos_396.R26.H1`:
Kummer half-interval carry count, Legendre quotient-jump sum,
`(p - 1)` base-`p` digit-sum identities, and base-`p` digit-sum divisibility equivalence.
-/

namespace OMA.R_Erdos396_erdos_396_R26_H1

open Finset

lemma factorial_factorization_eq_sum_Ico {p x b : ℕ} (hp : p.Prime) (hb : Nat.log p x < b) :
    x.factorial.factorization p = ∑ i ∈ Finset.Ico 1 b, x / p ^ i := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, padicValNat_factorial hb]

lemma digits_sum_eq_sum_range {p : ℕ} (hp : 1 < p) :
    ∀ (b x : ℕ), x < p ^ b → (p.digits x).sum = ∑ i ∈ Finset.range b, (x / p ^ i) % p
  | 0, x, hx => by
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp
  | b + 1, x, hx => by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hx0), List.sum_cons, Finset.sum_range_succ']
      have hdiv : x / p < p ^ b := by
        apply Nat.div_lt_of_lt_mul
        simpa [pow_succ'] using hx
      rw [digits_sum_eq_sum_range hp b (x / p) hdiv]
      have hcongr : ∑ i ∈ Finset.range b, ((x / p) / p ^ i) % p =
          ∑ i ∈ Finset.range b, (x / p ^ (i + 1)) % p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      rw [hcongr]
      simp [Nat.add_comm]

lemma legendre_telescope {p : ℕ} (hp : 1 ≤ p) (x : ℕ) :
    ∀ m : ℕ,
      (p - 1) * (∑ i ∈ Finset.Ico 1 (m + 1), x / p ^ i) +
        (∑ i ∈ Finset.range (m + 1), (x / p ^ i) % p) +
        p * (x / p ^ (m + 1)) = x
  | 0 => by
    simp [Nat.mod_add_div]
  | m + 1 => by
    rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 m), Finset.sum_range_succ, Nat.mul_add]
    have hstep : (x / p ^ (m + 1)) % p + p * (x / p ^ (m + 1 + 1)) = x / p ^ (m + 1) := by
      have hd : x / p ^ (m + 1 + 1) = (x / p ^ (m + 1)) / p := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hd, Nat.mod_add_div]
    have hmul : (p - 1) * (x / p ^ (m + 1)) + x / p ^ (m + 1) = p * (x / p ^ (m + 1)) := by
      calc (p - 1) * (x / p ^ (m + 1)) + x / p ^ (m + 1)
          = ((p - 1) + 1) * (x / p ^ (m + 1)) := by ring
        _ = p * (x / p ^ (m + 1)) := by rw [Nat.sub_add_cancel hp]
    have ih := legendre_telescope hp x m
    omega

lemma sub_one_mul_factorial_factorization_add_digits_sum {p : ℕ} (hp : p.Prime) (x : ℕ) :
    (p - 1) * x.factorial.factorization p + (p.digits x).sum = x := by
  let m := Nat.log p x
  have hx : x < p ^ (m + 1) := Nat.lt_pow_succ_log_self hp.one_lt x
  rw [factorial_factorization_eq_sum_Ico hp (Nat.lt_succ_self m),
    digits_sum_eq_sum_range hp.one_lt (m + 1) x hx]
  have hzero : x / p ^ (m + 1) = 0 := Nat.div_eq_of_lt hx
  have htel := legendre_telescope hp.one_lt.le x m
  rw [hzero, mul_zero, add_zero] at htel
  exact htel

lemma two_mul_div_eq {n q : ℕ} (hq : 0 < q) :
    (2 * n) / q = 2 * (n / q) + (if q ≤ 2 * (n % q) then 1 else 0) := by
  have hmod : n % q < q := Nat.mod_lt n hq
  have hdecomp : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by
    have := Nat.div_add_mod n q
    linarith
  split_ifs with hle
  · have hrem : 2 * (n % q) - q < q := by omega
    have h2 : 2 * n = (2 * (n % q) - q) + q * (2 * (n / q) + 1) := by
      have : q * (2 * (n / q) + 1) = q * (2 * (n / q)) + q := by ring
      omega
    rw [h2, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hrem, zero_add]
  · have hrem : 2 * (n % q) < q := by omega
    have h2 : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by linarith
    rw [h2, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hrem, zero_add, add_zero]

lemma descFactorial_mul_sub_factorial {n m : ℕ} (hmn : m ≤ n) :
    n.descFactorial m * (n - m).factorial = n.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  calc m.factorial * n.choose m * (n - m).factorial
      = n.choose m * m.factorial * (n - m).factorial := by ring
    _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hmn

lemma centralBinom_mul_factorial_sq (n : ℕ) :
    n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
  unfold Nat.centralBinom
  have h2n : 2 * n = n + n := by omega
  rw [h2n]
  exact Nat.add_choose_mul_factorial_mul_factorial n n

end OMA.R_Erdos396_erdos_396_R26_H1

open OMA.R_Erdos396_erdos_396_R26_H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R26.H1 := by
  intro k n hkn
  have hkn1 : k + 1 ≤ n := by omega
  have hd_prod := descFactorial_mul_sub_factorial hkn1
  have hc_prod := centralBinom_mul_factorial_sq n
  have hd_ne : n.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.mpr hkn1).ne'
  have hc_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hn_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hsub_ne : (n - (k + 1)).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hd_val : ∀ p : ℕ,
      (n.descFactorial (k + 1)).factorization p + (n - (k + 1)).factorial.factorization p =
        n.factorial.factorization p := by
    intro p
    have := congrArg (fun x => x.factorization p) hd_prod
    rwa [Nat.factorization_mul hd_ne hsub_ne, Finsupp.add_apply] at this
  have hc_val : ∀ p : ℕ,
      (n.centralBinom).factorization p + 2 * n.factorial.factorization p =
        (2 * n).factorial.factorization p := by
    intro p
    have := congrArg (fun x => x.factorization p) hc_prod
    rw [Nat.factorization_mul (mul_ne_zero hc_ne hn_ne) hn_ne,
      Nat.factorization_mul hc_ne hn_ne, Finsupp.add_apply, Finsupp.add_apply] at this
    omega
  have hprime_all : ∀ p : ℕ, p.Prime →
      (n.centralBinom).factorization p =
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
          (fun i => p ^ i ≤ 2 * (n % p ^ i))).card ∧
      (n.descFactorial (k + 1)).factorization p =
        ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ i - (n - (k + 1)) / p ^ i) ∧
      (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
        2 * (p.digits n).sum ∧
      (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
        (k + 1) + (p.digits (n - (k + 1))).sum := by
    intro p hp
    set B := Nat.log p (2 * n) + 1
    have h2n_lt : Nat.log p (2 * n) < B := Nat.lt_succ_self _
    have hn_lt : Nat.log p n < B :=
      lt_of_le_of_lt (Nat.log_mono_right (by omega : n ≤ 2 * n)) h2n_lt
    have hsub_lt : Nat.log p (n - (k + 1)) < B :=
      lt_of_le_of_lt (Nat.log_mono_right (by omega : n - (k + 1) ≤ 2 * n)) h2n_lt
    have hf2n := factorial_factorization_eq_sum_Ico hp h2n_lt
    have hfn := factorial_factorization_eq_sum_Ico hp hn_lt
    have hfsub := factorial_factorization_eq_sum_Ico hp hsub_lt
    have h1 : (n.centralBinom).factorization p =
        ((Finset.Ico 1 B).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card := by
      have hsum2n : ∑ i ∈ Finset.Ico 1 B, (2 * n) / p ^ i =
          2 * (∑ i ∈ Finset.Ico 1 B, n / p ^ i) +
            ((Finset.Ico 1 B).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card := by
        have hcongr : ∑ i ∈ Finset.Ico 1 B, (2 * n) / p ^ i =
            ∑ i ∈ Finset.Ico 1 B, (2 * (n / p ^ i) + (if p ^ i ≤ 2 * (n % p ^ i) then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ => two_mul_div_eq (pow_pos hp.pos i)
        rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
      have hcv := hc_val p
      omega
    have h2 : (n.descFactorial (k + 1)).factorization p =
        ∑ i ∈ Finset.Ico 1 B, (n / p ^ i - (n - (k + 1)) / p ^ i) := by
      have hsum_add : (∑ i ∈ Finset.Ico 1 B, (n / p ^ i - (n - (k + 1)) / p ^ i)) +
          (∑ i ∈ Finset.Ico 1 B, (n - (k + 1)) / p ^ i) =
            ∑ i ∈ Finset.Ico 1 B, n / p ^ i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (Nat.div_le_div_right (Nat.sub_le _ _))
      have hdv := hd_val p
      omega
    have hleg2n := sub_one_mul_factorial_factorization_add_digits_sum hp (2 * n)
    have hlegn := sub_one_mul_factorial_factorization_add_digits_sum hp n
    have hlegsub := sub_one_mul_factorial_factorization_add_digits_sum hp (n - (k + 1))
    have h3 : (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
        2 * (p.digits n).sum := by
      have hcv := hc_val p
      have hmul : (p - 1) * (2 * n).factorial.factorization p =
          (p - 1) * (n.centralBinom).factorization p + 2 * ((p - 1) * n.factorial.factorization p) := by
        rw [← hcv]
        ring
      omega
    have h4 : (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
        (k + 1) + (p.digits (n - (k + 1))).sum := by
      have hdv := hd_val p
      have hmul : (p - 1) * n.factorial.factorization p =
          (p - 1) * (n.descFactorial (k + 1)).factorization p +
            (p - 1) * (n - (k + 1)).factorial.factorization p := by
        rw [← hdv]
        ring
      omega
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨hprime_all, ?_⟩
  rw [← Nat.factorization_le_iff_dvd hd_ne hc_ne, Finsupp.le_def]
  constructor
  · intro hle p hp
    rcases hprime_all p hp with ⟨_, _, h3, h4⟩
    have hv : (p - 1) * (n.descFactorial (k + 1)).factorization p ≤
        (p - 1) * (n.centralBinom).factorization p :=
      Nat.mul_le_mul_left (p - 1) (hle p)
    omega
  · intro hdig p
    by_cases hp : p.Prime
    · rcases hprime_all p hp with ⟨_, _, h3, h4⟩
      have hdp := hdig p hp
      have hp1 : 0 < p - 1 := by
        have := hp.two_le
        omega
      have hmul_le : (p - 1) * (n.descFactorial (k + 1)).factorization p ≤
          (p - 1) * (n.centralBinom).factorization p := by
        omega
      exact Nat.le_of_mul_le_mul_left hmul_le hp1
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
