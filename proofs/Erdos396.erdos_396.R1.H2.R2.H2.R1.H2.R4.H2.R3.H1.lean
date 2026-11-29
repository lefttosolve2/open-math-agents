import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3.H1 := by
  intro p n m hp hmn
  haveI : Fact p.Prime := ⟨hp⟩
  have hle : padicValNat p (m !) + padicValNat p ((n - m) !) ≤ padicValNat p (n !) := by
    obtain ⟨k, hk⟩ := Nat.factorial_mul_factorial_dvd_factorial hmn
    have hfac : m ! * (n - m) ! ≠ 0 :=
      mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    have hk0 : k ≠ 0 := by
      intro hk0
      rw [hk0, Nat.mul_zero] at hk
      exact Nat.factorial_ne_zero n hk
    rw [hk, padicValNat.mul hfac hk0,
      padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    exact Nat.le_add_right _ _
  have hv : padicValNat p (n.choose m) =
      padicValNat p (n !) - (padicValNat p (m !) + padicValNat p ((n - m) !)) := by
    rw [Nat.choose_eq_factorial_div_factorial hmn,
      padicValNat.div_of_dvd (Nat.factorial_mul_factorial_dvd_factorial hmn),
      padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  have hidx : Finset.Icc 1 (Nat.log p n) = Finset.Ico 1 (Nat.log p n + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  have hlogn : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
  have hlognm : Nat.log p (n - m) < Nat.log p n + 1 :=
    Nat.lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le n m)) hlogn
  rw [Nat.factorization_def (m !) hp, Nat.factorization_def (n.choose m) hp, hv]
  have hcancel :
      padicValNat p (m !) +
        (padicValNat p (n !) - (padicValNat p (m !) + padicValNat p ((n - m) !))) =
      padicValNat p (n !) - padicValNat p ((n - m) !) := by
    omega
  rw [hcancel, padicValNat.padicValNat_factorial hlogn,
    padicValNat.padicValNat_factorial hlognm, hidx]
  exact (Finset.sum_tsub_distrib (Finset.Ico 1 (Nat.log p n + 1))
    (fun j _hj => Nat.div_le_div_right (Nat.sub_le n m))).symm
