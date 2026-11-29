import Mathlib
import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2

open Finset

namespace OMAR3KumAux

theorem kumB (p X b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * X) < b) :
    (Nat.centralBinom X).factorization p = ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : X ≤ 2 * X) hb]
  congr 1
  refine Finset.filter_congr (fun j _ => ?_)
  rw [show 2 * X - X = X by omega]
  omega

end OMAR3KumAux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2.H1 := by
  intro p n hp hdvd
  have h1 := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hdvd
  rw [OMAR3KumAux.kumB p n (Nat.log p (2 * n) + 1) hp (by omega)] at h1
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h1
  rw [mem_filter, mem_Ico] at hj
  exact ⟨j, hj.1.1, hj.2⟩
