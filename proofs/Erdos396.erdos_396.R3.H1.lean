import OMAReductions.R_Erdos396_erdos_396_R3
import Mathlib

/-!
Step Erdos396.erdos_396.R3.H1: Kummer carry criterion for divisibility of the central binomial coefficient.
Credit: @SlipstreamAI
-/

namespace OMA.P_Erdos396_R3_H1

lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

lemma factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

lemma factorization_factorial_eq_sum {p m b : ℕ} (hp : p.Prime) (hb : Nat.log p m < b) :
    (Nat.factorial m).factorization p = ∑ j ∈ Finset.Ico 1 b, m / p ^ j := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, padicValNat_factorial hb]

lemma div_two_mul_sub {n q : ℕ} (hq : 0 < q) :
    2 * (n / q) + (if q ≤ 2 * (n % q) then 1 else 0) ≤ (2 * n) / q := by
  have hdiv : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have h2n : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by
    calc
      2 * n = 2 * (q * (n / q) + n % q) := by rw [← hdiv]
      _ = q * (2 * (n / q)) + 2 * (n % q) := by ring
  rw [h2n, Nat.mul_add_div hq]
  apply Nat.add_le_add_left
  split_ifs with h
  · exact (Nat.le_div_iff_mul_le hq).mpr (by simpa using h)
  · exact Nat.zero_le _

lemma kummer_carry_le (p n : ℕ) (hp : p.Prime) :
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      (Nat.centralBinom n).factorization p := by
  let b := Nat.log p (2 * n) + 1
  have hb2 : Nat.log p (2 * n) < b := Nat.lt_succ_self _
  have hbn : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb2
  have hcb : (Nat.centralBinom n).factorization p + 2 * (Nat.factorial n).factorization p =
      (Nat.factorial (2 * n)).factorization p := by
    have hmul : Nat.centralBinom n * (Nat.factorial n * Nat.factorial n) = Nat.factorial (2 * n) := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hsub : 2 * n - n = n := by omega
      rw [hsub] at h
      simpa [mul_assoc] using h
    have hpos1 : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
    have hpos2 : Nat.factorial n ≠ 0 := Nat.factorial_ne_zero n
    have hfac := congrArg (fun x => x.factorization p) hmul
    rw [Nat.factorization_mul hpos1 (mul_ne_zero hpos2 hpos2),
      Nat.factorization_mul hpos2 hpos2] at hfac
    simp only [Finsupp.coe_add, Pi.add_apply] at hfac
    omega
  rw [factorization_factorial_eq_sum hp hb2, factorization_factorial_eq_sum hp hbn] at hcb
  have hIcc : Finset.Icc 1 (Nat.log p (2 * n)) = Finset.Ico 1 b := rfl
  rw [hIcc]
  have hcard :
      ((Finset.Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
        ∑ j ∈ Finset.Ico 1 b, if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
    rw [Finset.sum_boole]
    simp
  rw [hcard]
  have hsum :
      2 * (∑ j ∈ Finset.Ico 1 b, n / p ^ j) +
        (∑ j ∈ Finset.Ico 1 b, if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) ≤
        ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => div_two_mul_sub (pow_pos hp.pos j)
  omega

lemma solve_H1 : OMA.R_Erdos396_erdos_396_R3.H1 := by
  intro k n hkn hcarry
  rw [← Nat.factorization_le_iff_dvd (descFactorial_ne_zero_of_le (by omega))
    (Nat.centralBinom_pos n).ne']
  intro p
  by_cases hp : p.Prime
  · rw [factorization_descFactorial_eq_sum (by omega) p]
    have hsum_eq :
        ∑ i ∈ Finset.range (k + 1), (n - i).factorization p =
          ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) :=
      Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) hp
    rw [hsum_eq]
    have hsub :
        (Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) ⊆
          (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hj.1.1, ?_⟩, hj.2⟩
      have hmod : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
      have hpj : p ^ j ≤ 2 * n := by omega
      exact (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hpj
    exact ((hcarry p hp).trans (Finset.card_le_card hsub)).trans (kummer_carry_le p n hp)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.P_Erdos396_R3_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3.H1 :=
  OMA.P_Erdos396_R3_H1.solve_H1
