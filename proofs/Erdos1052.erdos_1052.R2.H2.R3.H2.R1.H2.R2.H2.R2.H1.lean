import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R2.H2.R2.H1

Compare the 2-adic valuation of both sides of `u * ∏ p ∈ S, (1 + p) = (2 * b) * ∏ p ∈ S, p`
where `b = 2 ^ a * c` with `c` odd, `5 ≤ a`, and every `p ∈ S` a prime not dividing `b`.
-/

lemma factorization_prod_apply {s : Finset ℕ} {g : ℕ → ℕ}
    (hg : ∀ x ∈ s, g x ≠ 0) (q : ℕ) :
    (∏ x ∈ s, g x).factorization q = ∑ x ∈ s, (g x).factorization q := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    have ha0 : g a ≠ 0 := hg a (Finset.mem_cons_self a s)
    have hs0 : (∏ x ∈ s, g x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun x hx => hg x (Finset.mem_cons_of_mem hx))
    rw [Nat.factorization_mul ha0 hs0, Finsupp.add_apply,
      ih (fun x hx => hg x (Finset.mem_cons_of_mem hx))]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2.H1 := by
  intro c hc _hc2 a S
  intro b u ha hSp heq
  have hc0 : c ≠ 0 := by
    rcases hc with ⟨k, hk⟩
    omega
  have hc2 : ¬ 2 ∣ c := by
    rcases hc with ⟨k, hk⟩
    omega
  have hu0 : u ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have hprod1_0 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hprod_p_0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hSp p hp).1.ne_zero)
  have h2b_dvd : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hp_not_dvd : ∀ p ∈ S, ¬ 2 ∣ p := by
    intro p hp h2p
    rcases (hSp p hp).1.eq_one_or_self_of_dvd 2 h2p with h | h
    · omega
    · exact (hSp p hp).2 (by rw [← h]; exact h2b_dvd)
  have h1le : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    have hnd := hp_not_dvd p hp
    have h2_dvd : 2 ∣ 1 + p := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h2_dvd)
  have hveq : (u * ∏ p ∈ S, (1 + p)).factorization 2 =
      ((2 * b) * ∏ p ∈ S, p).factorization 2 :=
    congrArg (fun x => x.factorization 2) heq
  have hlhs : (u * ∏ p ∈ S, (1 + p)).factorization 2 =
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_mul hu0 hprod1_0, Finsupp.add_apply]
    congr 1
    exact factorization_prod_apply (fun p _ => by omega) 2
  have h2b : (2 * b) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    dsimp only [b]
    ring
  have hrhs : ((2 * b) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    rw [h2b, Nat.factorization_mul (pow_ne_zero _ (by omega)) (mul_ne_zero hc0 hprod_p_0),
      Finsupp.add_apply, Nat.factorization_mul hc0 hprod_p_0, Finsupp.add_apply]
    have hpow : (2 ^ (a + 1)).factorization 2 = a + 1 := by
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    have hcfac : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hc2
    have hpfac : (∏ p ∈ S, p).factorization 2 = 0 := by
      rw [factorization_prod_apply (fun p hp => (hSp p hp).1.ne_zero)]
      exact Finset.sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd (hp_not_dvd p hp))
    omega
  have hsum : (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 := by
    omega
  have hcard : S.card ≤ ∑ t ∈ S, (1 + t).factorization 2 := by
    calc S.card = ∑ _t ∈ S, 1 := by simp
      _ ≤ ∑ t ∈ S, (1 + t).factorization 2 := Finset.sum_le_sum (fun t ht => h1le t ht)
  exact hcard.trans hsum
