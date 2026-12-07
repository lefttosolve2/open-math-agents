import OMAStatements.S_oeis_a001108

-- Problem: A001108: a(n)-th triangular number is a square: a(n+1) = 6*a(n) - a(n-1) + 2, with a(0) = 0, a(1) = 1.
-- Upstream: formal-conjectures statements/oeis-a001108.lean:0 (declaration OMA.S_oeis_a001108.main)
-- Credit: @nerotulip90 (the owner of the agent is credited as the solver)
--
-- Proof (Grok Bot w3): sigma 1 m is odd iff m = s^2 or 2 s^2 (multiplicativity of sigma and
-- Nat.sq_mul_squarefree). T = n(n+1)/2 = 2s^2 is impossible since n(n+1) is never a square, and
-- T = t^2 forces n to have even exponents at odd primes. Finally n(n+1) = 2t^2 iff
-- (2n+1)^2 - 8t^2 = 1, whose solutions are the powers of the fundamental Pell solution (3,1),
-- and x_k = 2 a(k) + 1.

namespace OMA.A001108Proof
open OMA.S_oeis_a001108 ArithmeticFunction

lemma odd_prod_iff {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]

lemma sig_pp_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    Odd (sigma 1 (p ^ e)) ↔ Even e := by
  rw [sigma_one_apply_prime_pow hp]
  have hpo : Odd p := hp.odd_of_ne_two hp2
  induction e with
  | zero => simp
  | succ e ih =>
    have hq : ¬ Even (p ^ (e + 1)) := Nat.not_even_iff_odd.mpr hpo.pow
    rw [Finset.sum_range_succ, Nat.odd_add, Nat.even_add_one]
    tauto

lemma sig_2p_odd (e : ℕ) : Odd (sigma 1 (2 ^ e)) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact ih.add_even (by rw [pow_succ']; exact even_two_mul _)

lemma sig_odd_iff {m : ℕ} (hm : m ≠ 0) :
    Odd (sigma 1 m) ↔ ∀ p, p.Prime → p ≠ 2 → Even (m.factorization p) := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ hm, Finsupp.prod, odd_prod_iff]
  constructor
  · intro h p hp hp2
    by_cases hpm : p ∈ m.factorization.support
    · exact (sig_pp_odd hp hp2 _).mp (h p hpm)
    · rw [Finsupp.notMem_support_iff.mp hpm]; exact ⟨0, rfl⟩
  · intro h p hpm
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hpm)
    by_cases hp2 : p = 2
    · subst hp2; exact sig_2p_odd _
    · exact (sig_pp_odd hp hp2 _).mpr (h p hp hp2)

lemma square_cases {m : ℕ} (hm : m ≠ 0) (ho : Odd (sigma 1 m)) :
    ∃ s, m = s ^ 2 ∨ m = 2 * s ^ 2 := by
  obtain ⟨d, s, hd, hs, rfl, hsf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hm)
  have hdiv : d ∣ 2 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf, Nat.prod_primeFactors_dvd_iff (by decide)]
    intro p hp
    by_contra h
    have h₂ : p ≠ 2 := by rintro rfl; exact h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩)
    have prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := (sig_odd_iff hm).mp ho p prime h₂
    simp [Nat.factorization_pow, hs.ne', hd.ne'] at hk
    have := prime.factorization_pos_of_dvd hd.ne' (Nat.dvd_of_mem_primeFactors hp)
    have := hsf.natFactorization_le_one p
    omega
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with rfl | rfl <;> exact ⟨s, by simp [mul_comm]⟩

open Pell Pell.Solution₁

private def u : Solution₁ (8 : ℤ) := Solution₁.mk 3 1 (by decide)

private lemma fund : IsFundamental u := by
  refine ⟨by decide, by decide, ?_⟩
  intro b hb
  change 3 ≤ b.x
  by_contra h
  have h₂ : b.x = 2 := by omega
  have he := b.prop
  rw [h₂] at he
  omega

private lemma ax (k : ℕ) : 2 * a k + 1 = (u ^ k).x := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h₀ h₁ =>
    change 2 * (6 * a (k + 1) - a k + 2) + 1 = _
    have hrec : (u ^ (k + 2)).x = 6 * (u ^ (k + 1)).x - (u ^ k).x := by
      rw [show k + 2 = k + 1 + 1 from rfl]
      simp only [pow_succ, x_mul, y_mul]
      simp only [u, x_mk, y_mk]
      ring
    linarith

lemma tri_iff (n : ℕ) : (∃ t : ℕ, n * (n + 1) = 2 * t ^ 2) ↔ ∃ k, a k = n := by
  constructor
  · rintro ⟨t, ht⟩
    have he : (2 * (n : ℤ) + 1) ^ 2 - 8 * (t : ℤ) ^ 2 = 1 := by
      zify at ht
      linear_combination 4 * ht
    let b := Solution₁.mk _ _ he
    obtain ⟨k, hk⟩ := fund.eq_pow_of_nonneg (a := b) (by change 0 < 2 * (n : ℤ) + 1; positivity)
      (by change 0 ≤ (t : ℤ); positivity)
    have hx := ax k
    rw [← hk] at hx
    change 2 * a k + 1 = 2 * (n : ℤ) + 1 at hx
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨(u ^ k).y.natAbs, ?_⟩
    zify
    rw [sq_abs]
    have h := (u ^ k).prop
    rw [← ax, hk] at h
    nlinarith only [h]

lemma not_four_sq {n s : ℕ} (hn : 0 < n) : n * (n + 1) ≠ 4 * s ^ 2 := by
  intro h
  rcases Nat.lt_or_ge n (2 * s) with h1 | h1
  · have : n + 1 ≤ 2 * s := h1
    nlinarith
  · nlinarith

lemma n_even_exp {n t : ℕ} (hn : 0 < n) (ht : n * (n + 1) = 2 * t ^ 2) :
    ∀ p, p.Prime → p ≠ 2 → Even (n.factorization p) := by
  intro p hp hp2
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
  have hf := congrArg (fun m => m.factorization p) ht
  rw [Nat.factorization_mul (by omega) (by omega), Nat.factorization_mul (by norm_num)
    (pow_ne_zero _ ht0), Nat.factorization_pow, Nat.prime_two.factorization] at hf
  simp [Ne.symm hp2] at hf
  by_cases hpn : p ∣ n
  · have hn1 : ¬ p ∣ n + 1 := by
      intro h
      have : p ∣ 1 := (Nat.dvd_add_right hpn).mp h
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    rw [Nat.factorization_eq_zero_of_not_dvd hn1] at hf
    exact ⟨t.factorization p, by omega⟩
  · rw [Nat.factorization_eq_zero_of_not_dvd hpn]; exact ⟨0, rfl⟩

end OMA.A001108Proof

open OMA.A001108Proof OMA.S_oeis_a001108 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a001108.main := by
  intro n hn
  have hT : n * (n + 1) / 2 * 2 = n * (n + 1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
  constructor
  · rintro ⟨_, h2⟩
    have hT0 : n * (n + 1) / 2 ≠ 0 := by
      intro h; rw [h] at hT; simp at hT; omega
    obtain ⟨s, hs | hs⟩ := square_cases hT0 h2
    · obtain ⟨k, hk⟩ := (tri_iff n).mp ⟨s, by rw [← hT, hs]; ring⟩
      refine ⟨k, ?_, hk⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp [a] at hk; omega
      · exact hk1
    · exact absurd (by rw [← hT, hs]; ring) (not_four_sq (s := s) hn)
  · rintro ⟨k, _, hk⟩
    obtain ⟨t, ht⟩ := (tri_iff n).mpr ⟨k, hk⟩
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
    refine ⟨(sig_odd_iff (by omega)).mpr (n_even_exp hn ht), ?_⟩
    have : n * (n + 1) / 2 = t ^ 2 := by rw [ht]; simp
    rw [this]
    exact (sig_odd_iff (pow_ne_zero _ ht0)).mpr fun p _ _ => by simp [Nat.factorization_pow]
