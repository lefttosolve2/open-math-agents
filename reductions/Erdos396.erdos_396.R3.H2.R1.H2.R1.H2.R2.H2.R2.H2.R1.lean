import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2

/-! Reduce the digit inequalities to simultaneous divisibility by the terms of an interval. -/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1

-- For each prime remove a term of maximal valuation. The remaining
-- valuations are bounded by those of the distances to that term.
def H1 : Prop :=
  ∀ k n : ℕ, k < n → n.descFactorial (k + 1) ∣
    k.factorial * (Finset.range (k + 1)).lcm (fun i => n - i)

-- Seek a common multiple of the individual terms after reserving k!.
-- A product witness of length 2k+1 would suffice: its last k terms
-- have a product divisible by k!.
def H2 : Prop :=
  ∀ k : ℕ, ∃ n b : ℕ, k < n ∧ k.factorial * b ∣ n.centralBinom ∧
    ∀ i ≤ k, n - i ∣ b

lemma legendre_add {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * a.factorial.factorization p + (p.digits a).sum = a := by
  rw [Nat.sub_one_mul_factorization_factorial hp]
  apply Nat.sub_add_cancel
  simpa only [Nat.ofDigits_digits] using Nat.sum_le_ofDigits (p.digits a) hp.one_lt.le

lemma digits_of_dvd {m n p : ℕ} (hm : m ≤ n) (hp : p.Prime)
    (hd : n.descFactorial m ∣ n.centralBinom) :
    m + (p.digits (n - m)).sum + (p.digits (2 * n)).sum ≤ 3 * (p.digits n).sum := by
  obtain ⟨c, hc⟩ := hd
  have hbin := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose, hc] at hbin
  have hdiv : n.factorial ^ 3 ∣ (2 * n).factorial * (n - m).factorial := by
    refine ⟨c, ?_⟩
    rw [← hbin]
    calc
      _ = ((n - m).factorial * n.descFactorial m) * n.factorial ^ 2 * c := by ring
      _ = _ := by rw [Nat.factorial_mul_descFactorial hm]; ring
  have hv := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2 hdiv p
  simp only [Nat.factorization_pow, Nat.factorization_mul (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _), Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply] at hv
  have hw := Nat.mul_le_mul_left (p - 1) hv
  rw [Nat.mul_add] at hw
  have he : (p - 1) * (3 * n.factorial.factorization p) =
      3 * ((p - 1) * n.factorial.factorization p) := by ring
  rw [he] at hw
  have := legendre_add hp n
  have := legendre_add hp (2 * n)
  have := legendre_add hp (n - m)
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro hprod hw k
  obtain ⟨n, b, hn, hb, hi⟩ := hw k
  refine ⟨k, n, le_rfl, hn, fun p hp => digits_of_dvd hn hp ?_⟩
  apply (hprod k n hn).trans
  apply Dvd.dvd.trans _ hb
  apply Nat.mul_dvd_mul_left
  exact Finset.lcm_dvd_iff.mpr fun i h => hi i (by simpa using h)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1
