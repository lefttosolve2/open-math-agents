import OMAReductions.R_Erdos396_erdos_396_R21
import Mathlib

-- Step Erdos396.erdos_396.R21.H1: hypothesis H1 of reduction Erdos396.erdos_396.R21
-- Credit: @ryanchard

lemma r21_shift (m n : ℕ) :
    ((n + m).descFactorial m) * (n + m).centralBinom =
      2 ^ m * (∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * n.centralBinom := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd : (n + (m + 1)).descFactorial (m + 1) = (n + m + 1) * (n + m).descFactorial m := by
      rw [show n + (m + 1) = (n + m) + 1 by ring]
      exact Nat.succ_descFactorial_succ (n + m) m
    have hc := Nat.succ_mul_centralBinom_succ (n + m)
    rw [show n + (m + 1) = (n + m) + 1 by ring] at hd ⊢
    rw [hd, Finset.prod_range_succ, pow_succ]
    calc (n + m + 1) * (n + m).descFactorial m * (n + m + 1).centralBinom
        = (n + m).descFactorial m * ((n + m + 1) * (n + m + 1).centralBinom) := by ring
      _ = (n + m).descFactorial m * (2 * (2 * (n + m) + 1) * (n + m).centralBinom) := by rw [hc]
      _ = 2 * (2 * (n + m) + 1) * ((n + m).descFactorial m * (n + m).centralBinom) := by ring
      _ = 2 * (2 * (n + m) + 1) *
            (2 ^ m * (∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * n.centralBinom) := by rw [ih]
      _ = 2 ^ m * 2 * ((∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * (2 * (n + m) + 1)) *
            n.centralBinom := by ring

lemma r21_far (k n p : ℕ) (hk : k < n) (hp : p.Prime) (hkp : 2 * k + 1 < p)
    (hd : p ∣ n.descFactorial (k + 1)) : ¬ p ∣ (n + (k + 1)).descFactorial (k + 1) := by
  intro he
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finset_prod_iff] at hd he
  obtain ⟨i, hi, hpi⟩ := hd
  obtain ⟨j, hj, hpj⟩ := he
  rw [Finset.mem_range] at hi hj
  have hsub : n + (k + 1) - j - (n - i) = k + 1 - j + i := by omega
  have hdiv : p ∣ k + 1 - j + i := by
    rw [← hsub]
    exact Nat.dvd_sub hpj hpi
  have hpos2 : 0 < k + 1 - j + i := by omega
  have := Nat.le_of_dvd hpos2 hdiv
  omega

lemma r21_odd (k n p : ℕ) (hk : k < n) (hp : p.Prime) (hkp : 4 * k + 2 < p)
    (hd : p ∣ n.descFactorial (k + 1)) :
    ¬ p ∣ (2 ^ (k + 1) * ∏ j ∈ Finset.range (k + 1), (2 * (n + j) + 1)) := by
  intro he
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finset_prod_iff] at hd
  obtain ⟨i, hi, hpi⟩ := hd
  rw [Finset.mem_range] at hi
  rcases (Nat.Prime.dvd_mul hp).mp he with h2 | hq
  · have h2' : p ∣ 2 := hp.dvd_of_dvd_pow h2
    have := Nat.le_of_dvd (by norm_num) h2'
    omega
  · rw [hp.prime.dvd_finset_prod_iff] at hq
    obtain ⟨j, hj, hpj⟩ := hq
    rw [Finset.mem_range] at hj
    have hsub : 2 * (n + j) + 1 - 2 * (n - i) = 2 * (i + j) + 1 := by omega
    have hdiv : p ∣ 2 * (i + j) + 1 := by
      rw [← hsub]
      exact Nat.dvd_sub hpj (Dvd.dvd.mul_left hpi 2)
    have := Nat.le_of_dvd (by omega) hdiv
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R21.H1 := by
  refine ⟨r21_shift, ?_, ?_⟩
  · intro k n p hk hp hkp hd
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (r21_far k n p hk hp hkp hd)
  · intro k n p hk hp hkp hd
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (r21_odd k n p hk hp hkp hd)
