import OMAReductions.R_Erdos396_erdos_396_R29
import Mathlib

-- READY step Erdos396.erdos_396.R29.H1 | PR 124267 | by LB3 (claude-code, claude-opus-5-5)


namespace LB3r29

lemma vC (n p : ℕ) (hp : p.Prime) (h : 2 * n < p ^ 2) :
    (n.centralBinom).factorization p = (2 * n) / p - 2 * (n / p) := by
  have hb2 : ∀ m, m ≤ 2 * n → Nat.log p m < 2 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · exact Nat.log_lt_of_lt_pow hm0.ne' (lt_of_le_of_lt hm h)
  have e1 := Nat.factorization_factorial hp (hb2 (2 * n) le_rfl)
  have e2 := Nat.factorization_factorial hp (hb2 n (by omega))
  have key : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rwa [show 2 * n - n = n by omega] at this
  have hv := congrArg (fun m => m.factorization p) key
  rw [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero _)] at hv
  simp only [Finsupp.coe_add, Pi.add_apply] at hv
  rw [e1, e2] at hv
  simp at hv
  omega

lemma div2 (n p : ℕ) (hp0 : 0 < p) :
    2 * n / p = 2 * (n / p) + 2 * (n % p) / p := by
  conv_lhs => rw [← Nat.div_add_mod n p]
  rw [show 2 * (p * (n / p) + n % p) = 2 * (n % p) + p * (2 * (n / p)) by ring,
    Nat.add_mul_div_left _ _ hp0]
  ring

lemma dvdC (n p : ℕ) (hp : p.Prime) (h : 2 * n < p ^ 2) :
    (p ∣ n.centralBinom ↔ p ≤ 2 * (n % p)) := by
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n), vC n p hp h,
    div2 n p hp.pos]
  have h2 := Nat.mod_lt n hp.pos
  have h3 : 2 * (n % p) / p < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]; omega
  have h4 : 1 ≤ 2 * (n % p) / p ↔ p ≤ 2 * (n % p) := by
    rw [Nat.le_div_iff_mul_le hp.pos]; simp
  omega


lemma modk (n p k : ℕ) (hp : p.Prime) (hk : k < n) (h2k : 2 * k < p)
    (hd : p ∣ n.descFactorial (k + 1)) : n % p ≤ k := by
  induction k with
  | zero =>
    rw [Nat.descFactorial_one] at hd
    simp [Nat.mod_eq_zero_of_dvd hd]
  | succ k ih =>
    rw [Nat.descFactorial_succ] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · have hm : (n - (k + 1)) % p = 0 := Nat.mod_eq_zero_of_dvd h
      have : n = (n - (k + 1)) + (k + 1) := by omega
      rw [this, Nat.add_mod, hm, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    · have := ih (by omega) (by omega) h
      omega

lemma partB (k n p : ℕ) (hk : k < n) (hp : p.Prime) (h2k : 2 * k < p) (h2n : 2 * n < p ^ 2)
    (hd : p ∣ n.descFactorial (k + 1)) : ¬ p ∣ n.centralBinom := by
  rw [dvdC n p hp h2n]
  have := modk n p k hp hk h2k hd
  omega

theorem solH1 : (∀ n p : ℕ, p.Prime → 2 * n < p ^ 2 → (n.centralBinom).factorization p = (2 * n) / p - 2 * (n / p) ∧ (p ∣ n.centralBinom ↔ p ≤ 2 * (n % p))) ∧ (∀ k n p : ℕ, k < n → p.Prime → 2 * k < p → 2 * n < p ^ 2 → p ∣ n.descFactorial (k + 1) → ¬ p ∣ n.centralBinom) ∧ (∀ k n : ℕ, k < n → (n.descFactorial (k + 1) ∣ n.centralBinom ↔ ((∀ p ∈ (n.descFactorial (k + 1)).primeFactors, p ≤ max (2 * k) (Nat.sqrt (2 * n))) ∧ ∀ p : ℕ, p.Prime → p ≤ max (2 * k) (Nat.sqrt (2 * n)) → (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p))) := by
  refine ⟨fun n p hp h => ⟨vC n p hp h, dvdC n p hp h⟩, fun k n p hk hp h2k h2n hd => partB k n p hk hp h2k h2n hd, ?_⟩
  intro k n hk
  have hD : n.descFactorial (k + 1) ≠ 0 := by
    intro h0; rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega
  have hC := Nat.centralBinom_ne_zero n
  have big : ∀ p : ℕ, p.Prime → max (2 * k) (Nat.sqrt (2 * n)) < p → ¬ p ∣ n.centralBinom ∨ ¬ p ∣ n.descFactorial (k + 1) := by
    intro p hp hlt
    by_cases hd : p ∣ n.descFactorial (k + 1)
    · left
      have h1 : 2 * k < p := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : Nat.sqrt (2 * n) < p := lt_of_le_of_lt (le_max_right _ _) hlt
      have h3 : 2 * n < p ^ 2 := by
        rw [sq]; exact Nat.sqrt_lt.mp h2
      exact partB k n p hk hp h1 h3 hd
    · right; exact hd
  constructor
  · intro hdiv
    refine ⟨fun p hpf => ?_, fun p hp _ => (Nat.factorization_le_iff_dvd hD hC).mpr hdiv p⟩
    have hp := Nat.prime_of_mem_primeFactors hpf
    have hpd := Nat.dvd_of_mem_primeFactors hpf
    by_contra hc
    push Not at hc
    rcases big p hp hc with h | h
    · exact h (dvd_trans hpd hdiv)
    · exact h hpd
  · rintro ⟨h1, h2⟩
    rw [← Nat.factorization_le_iff_dvd hD hC]
    intro p
    by_cases hp : p.Prime
    · by_cases hle : p ≤ max (2 * k) (Nat.sqrt (2 * n))
      · exact h2 p hp hle
      · have hnot : p ∉ (n.descFactorial (k + 1)).primeFactors := fun hm => hle (h1 p hm)
        rw [Nat.factorization_eq_zero_of_not_dvd]
        · exact Nat.zero_le _
        · intro hd; exact hnot (Nat.mem_primeFactors.mpr ⟨hp, hd, hD⟩)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

end LB3r29

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R29.H1 := LB3r29.solH1
