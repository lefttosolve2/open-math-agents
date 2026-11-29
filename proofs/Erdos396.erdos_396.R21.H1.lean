import Mathlib
import OMAReductions.R_Erdos396_erdos_396_R21

open Finset

namespace OMAR21H1Aux

theorem part1 (m n : ℕ) : ((n + m).descFactorial m) * (n + m).centralBinom =
    2 ^ m * (∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * n.centralBinom := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (n + (m + 1)).descFactorial (m + 1) = (n + m + 1) * (n + m).descFactorial m := by
      rw [show n + (m + 1) = (n + m) + 1 by omega, Nat.succ_descFactorial_succ]
    have h2 := Nat.succ_mul_centralBinom_succ (n + m)
    rw [h1, prod_range_succ, pow_succ, show n + (m + 1) = n + m + 1 by omega]
    calc (n + m + 1) * (n + m).descFactorial m * (n + m + 1).centralBinom
        = (n + m).descFactorial m * ((n + m + 1) * (n + m + 1).centralBinom) := by ring
      _ = (n + m).descFactorial m * (2 * (2 * (n + m) + 1) * (n + m).centralBinom) := by rw [h2]
      _ = 2 * (2 * (n + m) + 1) * ((n + m).descFactorial m * (n + m).centralBinom) := by ring
      _ = 2 * (2 * (n + m) + 1) * (2 ^ m * (∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * n.centralBinom) := by rw [ih]
      _ = _ := by ring

theorem dvd_desc {n k p : ℕ} (hp : p.Prime) (h : p ∣ n.descFactorial (k + 1)) :
    ∃ i ≤ k, p ∣ n - i := by
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finset_prod_iff] at h
  obtain ⟨i, hi, hpi⟩ := h
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), hpi⟩

end OMAR21H1Aux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R21.H1 := by
  refine ⟨OMAR21H1Aux.part1, ?_, ?_⟩
  · intro k n p hkn hp hpk hdvd
    obtain ⟨i, hi, hpi⟩ := OMAR21H1Aux.dvd_desc hp hdvd
    rw [hp.coprime_iff_not_dvd]
    intro h2
    obtain ⟨j, hj, hpj⟩ := OMAR21H1Aux.dvd_desc hp h2
    have h3 := Nat.dvd_sub hpj hpi
    rw [show n + (k + 1) - j - (n - i) = k + 1 - j + i by omega] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  · intro k n p hkn hp hpk hdvd
    obtain ⟨i, hi, hpi⟩ := OMAR21H1Aux.dvd_desc hp hdvd
    rw [hp.coprime_iff_not_dvd]
    intro h2
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h | h
    · have := hp.dvd_of_dvd_pow h
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · rw [hp.prime.dvd_finset_prod_iff] at h
      obtain ⟨j, hj, hpj⟩ := h
      rw [mem_range] at hj
      have h4 : p ∣ 2 * (n - i) := dvd_mul_of_dvd_right hpi 2
      have h3 := Nat.dvd_sub hpj h4
      rw [show 2 * (n + j) + 1 - 2 * (n - i) = 2 * (j + i) + 1 by omega] at h3
      have := Nat.le_of_dvd (by omega) h3
      omega
