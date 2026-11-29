import OMAReductions.R_Erdos396_erdos_396_R15
import Mathlib

open Finset

namespace OMAR15H1Aux

theorem pred_mod (q x : ℕ) (hq : 0 < q) (hx : 1 ≤ x) :
    (x - 1) % q = if x % q = 0 then q - 1 else x % q - 1 := by
  have h := Nat.div_add_mod x q
  have hr := Nat.mod_lt x hq
  generalize x / q = t at h
  generalize x % q = r at h hr
  split_ifs with h0
  · subst h0
    have ht : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h1 | h1
      · rw [h1] at h; omega
      · exact h1
    have e : x - 1 = q * (t - 1) + (q - 1) := by
      have : q * t = q * (t - 1) + q := by rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · have e : x - 1 = q * t + (r - 1) := by omega
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- No carries when adding `a` and `x - 1 - a` in base `p`, if `p ^ e ∣ x` and `a < p ^ e`. -/
theorem nocarry (p e a x i : ℕ) (hp : p.Prime) (hdx : p ^ e ∣ x) (ha : a + 1 ≤ p ^ e)
    (hax : a + 1 ≤ x) : ¬ (p ^ i ≤ a % p ^ i + (x - 1 - a) % p ^ i) := by
  intro hc
  have hq : 0 < p ^ i := pow_pos hp.pos i
  have hx1 : 1 ≤ x := by omega
  -- (x - 1) % q ≥ a % q
  have hge : a % p ^ i ≤ (x - 1) % p ^ i := by
    rw [pred_mod (p ^ i) x hq hx1]
    have haq := Nat.mod_lt a hq
    split_ifs with h0
    · omega
    · rcases le_or_gt i e with hie | hie
      · exact absurd (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p hie).trans hdx)) h0
      · have hd : p ^ e ∣ x % p ^ i :=
          (Nat.dvd_mod_iff (pow_dvd_pow p hie.le)).mpr hdx
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
        have := Nat.mod_le a (p ^ i)
        omega
  have hsum : (a + (x - 1 - a)) % p ^ i = (x - 1) % p ^ i := by
    congr 1; omega
  rw [Nat.add_mod] at hsum
  have hb := Nat.mod_lt (x - 1 - a) hq
  have := Nat.mod_lt a hq
  rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)] at hsum
  omega

theorem not_dvd_choose (p e a x : ℕ) (hp : p.Prime) (hdx : p ^ e ∣ x) (ha : a + 1 ≤ p ^ e)
    (hax : a + 1 ≤ x) : ¬ p ∣ (x - 1).choose a := by
  intro hd
  have hne : (x - 1).choose a ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hpos := hp.factorization_pos_of_dvd hne hd
  rw [Nat.factorization_choose hp (by omega : a ≤ x - 1) (Nat.lt_succ_self _)] at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hi
  exact nocarry p e a x i hp hdx ha hax hi.2

end OMAR15H1Aux

open OMAR15H1Aux in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R15.H1 := by
  intro k B n hkB hkn hP
  set P := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1) with hPdef
  have hqP : ∀ q : ℕ, q.Prime → q ≤ B → q ^ (k + 1) ∣ n + 1 := by
    intro q hq hqB
    refine dvd_trans ?_ hP
    apply Finset.dvd_prod_of_mem
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hq.one_lt.le, hqB⟩, hq⟩
  have hbig : ∀ q : ℕ, q.Prime → k + 2 ≤ q ^ (k + 1) := by
    intro q hq
    have h2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (k + 1) ≤ q ^ (k + 1) := Nat.pow_le_pow_left hq.two_le _
    omega
  have hn1 : n - 1 + 1 = n := by omega
  -- part (c): small primes do not divide the binomial
  have hc : ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n.choose (k + 1) := by
    intro p hp hpB
    have := not_dvd_choose p (k + 1) (k + 1) (n + 1) hp (hqP p hp hpB) (hbig p hp) (by omega)
    simpa using this
  -- part (b): coprimality
  have hb : Nat.Coprime (n + 1) (n.choose (k + 1)) := by
    apply Nat.coprime_of_dvd
    intro p hp hpn
    by_cases hpB : p ≤ B
    · exact hc p hp hpB
    · have := not_dvd_choose p 1 (k + 1) (n + 1) hp (by simpa using hpn) (by
        rw [pow_one]; omega) (by omega)
      simpa using this
  -- part (a): factorial divides n + 1
  have ha : (k + 1).factorial ∣ n + 1 := by
    rw [← Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (by omega)]
    intro q
    by_cases hq : q.Prime
    · by_cases hqk : q ≤ k + 1
      · have h1 := Nat.factorization_factorial_le_div_pred hq (k + 1)
        have h2 : (k + 1) / (q - 1) ≤ k + 1 := Nat.div_le_self _ _
        have h3 := (hq.pow_dvd_iff_le_factorization (by omega : n + 1 ≠ 0)).mp
          (hqP q hq (by omega))
        omega
      · rw [Nat.factorization_factorial_eq_zero_of_lt (by omega)]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]; exact Nat.zero_le _
  refine ⟨ha, hb, hc, ?_, ?_⟩
  · -- part (d)
    obtain ⟨m, hm⟩ := ha
    have hdesc : n.descFactorial (k + 1) = (k + 1).factorial * n.choose (k + 1) :=
      Nat.descFactorial_eq_factorial_mul_choose n (k + 1)
    have hcb : n.centralBinom = (k + 1).factorial * (m * catalan n) := by
      rw [← succ_mul_catalan_eq_centralBinom, hm, mul_assoc]
    have hcm : Nat.Coprime (n.choose (k + 1)) m :=
      (Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ hm.symm) hb).symm
    rw [hdesc, hcb, Nat.mul_dvd_mul_iff_left (Nat.factorial_pos _)]
    exact hcm.dvd_mul_left
  · -- part (e)
    intro hsq
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp' : p.Prime := hp
    by_cases hpB : p ≤ B
    · exact hc p hp' hpB (dvd_trans (Dvd.intro p rfl) hpp)
    · push Not at hpB
      have hdd : p * p ∣ n.descFactorial (k + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Dvd.dvd.mul_left hpp _
      rw [Nat.descFactorial_eq_prod_range] at hdd
      have hp1 : p ∣ ∏ i ∈ range (k + 1), (n - i) := dvd_trans (Dvd.intro p rfl) hdd
      obtain ⟨i0, hi0, hpi0⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hp1
      rw [Finset.mem_range] at hi0
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi0)] at hdd
      have hcop : Nat.Coprime (p * p) (∏ i ∈ (range (k + 1)).erase i0, (n - i)) := by
        apply Nat.Coprime.prod_right
        intro j hj
        rw [Finset.mem_erase, Finset.mem_range] at hj
        apply Nat.Coprime.mul
        all_goals
          rw [Nat.Prime.coprime_iff_not_dvd hp']
          intro hpj
          have d1 := Nat.dvd_sub hpj hpi0
          have d2 := Nat.dvd_sub hpi0 hpj
          have e1 : (n - j) - (n - i0) = 0 := Nat.eq_zero_of_dvd_of_lt d1 (by omega)
          have e2 : (n - i0) - (n - j) = 0 := Nat.eq_zero_of_dvd_of_lt d2 (by omega)
          omega
      have := hcop.dvd_of_dvd_mul_right hdd
      exact hsq p hp' hpB i0 (by omega) (by rw [pow_two]; exact this)
