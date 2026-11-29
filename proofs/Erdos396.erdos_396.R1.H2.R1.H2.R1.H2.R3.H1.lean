import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3
-- Credit: @idyllize
-- Among k + 1 < p consecutive integers at most one is divisible by p, so at most one term is nonzero.

open Finset

namespace OMA.IdyllizePadicWindow

theorem sum_padic (k n p m : ℕ) (hp : p.Prime) (hkn : k < n) (hkp : k + 1 < p)
    (h : ∀ i ≤ k, padicValNat p (n - i) ≤ m) :
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m := by
  have hfact : Fact p.Prime := Fact.mk hp
  by_cases hall : ∀ i ∈ range (k + 1), padicValNat p (n - i) = 0
  · rw [Finset.sum_eq_zero hall]; exact Nat.zero_le _
  · rw [not_forall] at hall
    obtain ⟨i0, hall⟩ := hall
    rw [Classical.not_imp] at hall
    obtain ⟨hi0, hne⟩ := hall
    have hi0k : i0 ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi0)
    have hd0 : p ∣ n - i0 := by
      by_contra hnd
      exact hne (padicValNat.eq_zero_of_not_dvd hnd)
    rw [Finset.sum_eq_single_of_mem i0 hi0]
    · exact h i0 hi0k
    · intro i hi hii
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      rcases Nat.lt_or_gt_of_ne hii with hlt | hgt
      · have h1 : p ∣ (n - i) - (n - i0) := Nat.dvd_sub hd hd0
        have e : (n - i) - (n - i0) = i0 - i := by omega
        rw [e] at h1
        have h2 := Nat.le_of_dvd (by omega) h1
        omega
      · have h1 : p ∣ (n - i0) - (n - i) := Nat.dvd_sub hd0 hd
        have e : (n - i0) - (n - i) = i - i0 := by omega
        rw [e] at h1
        have h2 := Nat.le_of_dvd (by omega) h1
        omega

end OMA.IdyllizePadicWindow

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro k n p m hp hkn hkp h
  exact OMA.IdyllizePadicWindow.sum_padic k n p m hp hkn hkp h
