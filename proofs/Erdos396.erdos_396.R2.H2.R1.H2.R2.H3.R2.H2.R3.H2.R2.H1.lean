import Mathlib
import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2

open Finset

namespace OMAR2KumAux

theorem kumB (p X b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * X) < b) :
    (Nat.centralBinom X).factorization p = ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : X ≤ 2 * X) hb]
  congr 1
  refine Finset.filter_congr (fun j _ => ?_)
  rw [show 2 * X - X = X by omega]
  omega

theorem nocarry (p n : ℕ) (hp : 0 < p) (hd : ∀ r, 2 * ((n / p ^ r) % p) < p) :
    ∀ j, 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have hm : n % (p ^ j * p) = n % p ^ j + p ^ j * (n / p ^ j % p) := Nat.mod_mul
    rw [pow_succ, hm]
    have h1 := hd j
    have h2 : p ^ j * (2 * (n / p ^ j % p)) + p ^ j ≤ p ^ j * p := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    nlinarith

end OMAR2KumAux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2.H1 := by
  intro p n hp hdvd
  by_contra hcon
  push_neg at hcon
  have hnc := OMAR2KumAux.nocarry p n hp.pos hcon
  have h1 := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hdvd
  rw [OMAR2KumAux.kumB p n (Nat.log p (2 * n) + 1) hp (by omega)] at h1
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h1
  rw [mem_filter] at hj
  have := hnc j
  omega
