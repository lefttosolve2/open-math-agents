import OMAReductions.R_Erdos376_erdos_376_R1
import Mathlib

-- Step Erdos376.erdos_376.R1.H1: hypothesis H1 of reduction Erdos376.erdos_376.R1
-- Credit: @shenxicao
-- If every base-p digit of n is at most c with 2 c < p, then p does not divide C(2n, n): by Lucas,
-- C(2n, n) = C(2d, d) * C(2m, m) mod p with d = n mod p, m = n / p (no carry since 2 d < p);
-- p does not divide C(2d, d) because 2 d < p, and strong induction handles m. Apply with
-- (p, c) = (3, 1), (5, 2), (7, 3): such n are coprime to 105, and the hypothesis gives arbitrarily large ones.

lemma OMA.key376 (p c : ℕ) [hp : Fact p.Prime] (hc : 2 * c < p) :
    ∀ n, (∀ k, (n / p ^ k) % p ≤ c) → ¬ p ∣ n.centralBinom := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hd hdiv
  have hp1 : 1 < p := hp.out.one_lt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hdiv
    exact hp.out.ne_one hdiv
  have hd0 : n % p ≤ c := by simpa using hd 0
  have hsplit : 2 * n = 2 * (n % p) + p * (2 * (n / p)) := by
    have := Nat.div_add_mod n p
    nlinarith
  have hmod : 2 * n % p = 2 * (n % p) := by
    rw [hsplit, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hdiv2 : 2 * n / p = 2 * (n / p) := by
    rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * n) (k := n)
  rw [hmod, hdiv2, ← Nat.centralBinom_eq_two_mul_choose] at hL
  have h0 : n.centralBinom ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr hdiv
  have hprod : p ∣ (2 * (n % p)).choose (n % p) * (n / p).centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact (Nat.modEq_zero_iff_dvd).mp (hL.symm.trans h0)
  rcases (Nat.Prime.dvd_mul hp.out).mp hprod with h1 | h2
  · have hf : (2 * (n % p)).choose (n % p) ∣ (2 * (n % p)).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show n % p ≤ 2 * (n % p) by omega)
      exact ⟨_, by rw [← this, Nat.mul_assoc]⟩
    have := (Nat.Prime.dvd_factorial hp.out).mp (h1.trans hf)
    omega
  · apply ih (n / p) (Nat.div_lt_self hn hp1) _ h2
    intro k
    have := hd (k + 1)
    rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, h3, h5, h7⟩ := h (a + 1)
  refine ⟨n, ?_, by omega⟩
  have c3 : Nat.Coprime n.centralBinom 3 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (OMA.key376 3 1 (by norm_num) n h3))
  have c5 : Nat.Coprime n.centralBinom 5 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (OMA.key376 5 2 (by norm_num) n h5))
  have c7 : Nat.Coprime n.centralBinom 7 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (OMA.key376 7 3 (by norm_num) n h7))
  show Nat.Coprime n.centralBinom (3 * 5 * 7)
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right c3 c5) c7
