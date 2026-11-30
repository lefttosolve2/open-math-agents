import OMAReductions.R_Erdos396_erdos_396_R22
import Mathlib

-- READY step Erdos396.erdos_396.R22.H1 | PR 110528 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1r22

theorem desc_ne_zero {n m : ℕ} (h : m ≤ n) : n.descFactorial m ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

theorem hits {p x w : ℕ} (hp : p.Prime) (hd : p ∣ x.descFactorial w) :
    ∃ i < w, p ∣ x - i := by
  induction w with
  | zero => exfalso; exact hp.not_dvd_one (by simpa using hd)
  | succ w ih =>
    rw [Nat.descFactorial_succ] at hd
    rcases hp.dvd_mul.mp hd with hxw | hprev
    · exact ⟨w, Nat.lt_succ_self w, hxw⟩
    · obtain ⟨i, hiw, hxi⟩ := ih hprev
      exact ⟨i, hiw.trans (Nat.lt_succ_self w), hxi⟩

theorem val_le_one {k n p : ℕ} (hkn : k < n) (hp : p.Prime) (hpk : k < p) (hpn : n < p ^ 2) :
    ∀ j, j ≤ k + 1 → (n.descFactorial j).factorization p ≤ 1 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ih1 := ih (by omega)
    have hne1 : n - j ≠ 0 := by omega
    have hne2 := desc_ne_zero (n := n) (m := j) (by omega)
    rw [Nat.descFactorial_succ, Nat.factorization_mul hne1 hne2, Finsupp.coe_add, Pi.add_apply]
    have hf1 : (n - j).factorization p ≤ 1 := by
      by_contra h
      have h2 : p ^ 2 ∣ n - j := (hp.pow_dvd_iff_le_factorization hne1).2 (by omega)
      have := Nat.le_of_dvd (by omega) h2
      omega
    by_cases hd : p ∣ n - j
    · have hz : (n.descFactorial j).factorization p = 0 := by
        by_contra hz
        have hdv : p ∣ n.descFactorial j := by
          have := (hp.pow_dvd_iff_le_factorization hne2).2 (show 1 ≤ _ by omega)
          rwa [pow_one] at this
        obtain ⟨i, hi, hpi⟩ := hits hp hdv
        have := Nat.dvd_sub hpi hd
        rw [show n - i - (n - j) = j - i by omega] at this
        have := Nat.le_of_dvd (by omega) this
        omega
      omega
    · have hz : (n - j).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hd
      omega

end LB1r22

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R22.H1 := by
  have part1 : ∀ k n p : ℕ, k < n → p.Prime → max k (Nat.sqrt n) < p →
      ¬ p ^ 2 ∣ n.descFactorial (k + 1) := by
    intro k n p hkn hp hmax h
    have hpk : k < p := lt_of_le_of_lt (le_max_left _ _) hmax
    have hsq : Nat.sqrt n < p := lt_of_le_of_lt (le_max_right _ _) hmax
    have hpn : n < p ^ 2 := by rw [sq]; exact Nat.sqrt_lt.mp hsq
    have hne := LB1r22.desc_ne_zero (n := n) (m := k + 1) (by omega)
    have := ((hp.pow_dvd_iff_le_factorization hne).1 h)
    have := LB1r22.val_le_one hkn hp hpk hpn (k + 1) le_rfl
    omega
  refine ⟨part1, fun k n hkn => ⟨fun h => ⟨(Nat.prod_primeFactors_dvd _).trans h, fun p _ _ => ?_⟩,
    fun ⟨hrad, hsmall⟩ => ?_⟩⟩
  · exact (Nat.factorization_le_iff_dvd (LB1r22.desc_ne_zero (by omega))
      (Nat.centralBinom_pos n).ne').2 h p
  · have hD := LB1r22.desc_ne_zero (n := n) (m := k + 1) (by omega)
    have hC := (Nat.centralBinom_pos n).ne'
    rw [← Nat.factorization_le_iff_dvd hD hC]
    intro p
    by_cases hp : p.Prime
    · by_cases hle : p ≤ max k (Nat.sqrt n)
      · exact hsmall p hp hle
      · push Not at hle
        have h1 : (n.descFactorial (k + 1)).factorization p ≤ 1 := by
          by_contra h2
          exact part1 k n p hkn hp hle ((hp.pow_dvd_iff_le_factorization hD).2 (by omega))
        by_cases hz : (n.descFactorial (k + 1)).factorization p = 0
        · rw [hz]; exact Nat.zero_le _
        · have hpD : p ∣ n.descFactorial (k + 1) := by
            have := (hp.pow_dvd_iff_le_factorization hD).2 (show 1 ≤ _ by omega)
            rwa [pow_one] at this
          have hpC : p ∣ n.centralBinom :=
            (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hpD, hD⟩)).trans hrad
          have := (hp.pow_dvd_iff_le_factorization hC).1 (by rwa [pow_one])
          omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
