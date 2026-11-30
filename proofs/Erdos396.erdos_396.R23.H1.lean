import OMAReductions.R_Erdos396_erdos_396_R23
import Mathlib

-- READY step Erdos396.erdos_396.R23.H1 | PR 112998 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1r23

theorem key {k n p m : ℕ} (hp : p.Prime) (hd : p ^ (k + 1) ∣ n) (hm0 : 0 < m) (hmk : m ≤ k)
    (hmn : m < n) : (n - m).factorization p = m.factorization p := by
  set e := m.factorization p with he
  have hm0' : m ≠ 0 := by omega
  have hnm0 : n - m ≠ 0 := by omega
  have helt : e < m := Nat.factorization_lt p hm0'
  have hpe_m : p ^ e ∣ m := (hp.pow_dvd_iff_le_factorization hm0').2 le_rfl
  have hpe_n : p ^ e ∣ n := (pow_dvd_pow p (by omega : e ≤ k + 1)).trans hd
  have hpe1_n : p ^ (e + 1) ∣ n := (pow_dvd_pow p (by omega : e + 1 ≤ k + 1)).trans hd
  have h1 : p ^ e ∣ n - m := Nat.dvd_sub hpe_n hpe_m
  have h2 : ¬ p ^ (e + 1) ∣ n - m := by
    intro h
    have : p ^ (e + 1) ∣ n - (n - m) := Nat.dvd_sub hpe1_n h
    rw [show n - (n - m) = m by omega] at this
    have := (hp.pow_dvd_iff_le_factorization hm0').1 this
    omega
  have a1 := (hp.pow_dvd_iff_le_factorization hnm0).1 h1
  have a2 : ¬ e + 1 ≤ (n - m).factorization p := fun h =>
    h2 ((hp.pow_dvd_iff_le_factorization hnm0).2 h)
  omega

theorem desc {k n p : ℕ} (hkn : k < n) (hp : p.Prime) (hd : p ^ (k + 1) ∣ n) :
    ∀ j, j ≤ k → ((n - 1).descFactorial j).factorization p = (j.factorial).factorization p := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hne1 : n - 1 - j ≠ 0 := by omega
    have hne2 : (n - 1).descFactorial j ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    rw [Nat.descFactorial_succ, Nat.factorial_succ,
      Nat.factorization_mul hne1 hne2, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero j),
      Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply, ih (by omega),
      show n - 1 - j = n - (j + 1) by omega, key hp hd (by omega) hj (by omega)]

end LB1r23

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R23.H1 := by
  refine ⟨fun k n i j hkn hij hjk => ?_, fun k n p hkn hp hd => ?_⟩
  · have hg : Nat.gcd (n - i) (n - j) ∣ j - i := by
      have := Nat.dvd_sub (Nat.gcd_dvd_left (n - i) (n - j)) (Nat.gcd_dvd_right (n - i) (n - j))
      rwa [show n - i - (n - j) = j - i by omega] at this
    exact ⟨hg, hg.trans (Nat.dvd_factorial (by omega) (by omega))⟩
  · have h1 := LB1r23.desc hkn hp hd k le_rfl
    refine ⟨h1, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hne : m.descFactorial k ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    simp only [Nat.add_sub_cancel] at h1
    rw [Nat.succ_descFactorial_succ, Nat.factorization_mul (by omega) hne, Finsupp.coe_add,
      Pi.add_apply, h1]
