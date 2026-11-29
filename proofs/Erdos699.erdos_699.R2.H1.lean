import OMAReductions.R_Erdos699_erdos_699_R2
import Mathlib

namespace E699Small

theorem choose_lt (i j n : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j < n) :
    j.choose i < n.choose i := by
  have h1 : j.choose i < (j + 1).choose i := by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    have : 0 < j.choose i' := Nat.choose_pos (by omega)
    omega
  exact lt_of_lt_of_le h1 (Nat.choose_le_choose i hjn)

theorem gcd_gt_one (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjn : j < n) :
    1 < Nat.gcd (n.choose i) (n.choose j) := by
  have hpos : 0 < Nat.gcd (n.choose i) (n.choose j) :=
    Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega))
  by_contra hle
  have hg : Nat.gcd (n.choose i) (n.choose j) = 1 := by omega
  have hmul := Nat.choose_mul (n := n) (k := j) (s := i) hij.le
  have hdvd : n.choose i ∣ n.choose j * j.choose i := ⟨_, hmul⟩
  have hd2 : n.choose i ∣ j.choose i := (Nat.Coprime.dvd_mul_left hg).mp hdvd
  have hlt := choose_lt i j n hi hij.le hjn
  have hjpos : 0 < j.choose i := Nat.choose_pos hij.le
  exact absurd (Nat.le_of_dvd hjpos hd2) (by omega)

theorem main (n i j : ℕ) (hi : 1 ≤ i) (hi2 : i ≤ 2) (hij : i < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hjn : j < n := by omega
  have hg := gcd_gt_one n i j hi hij hjn
  refine ⟨Nat.minFac (Nat.gcd (n.choose i) (n.choose j)), Nat.minFac_prime (by omega), ?_,
    Nat.minFac_dvd _⟩
  exact le_trans hi2 (Nat.minFac_prime (by omega)).two_le

end E699Small

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R2.H1 :=
  fun n i j hi hi2 hij hj => E699Small.main n i j hi hi2 hij hj
