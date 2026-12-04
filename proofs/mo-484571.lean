import OMAStatements.S_mo_484571
import Mathlib

namespace OMA.X_mo_484571

def f (p : ℕ) : ℕ := ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p)

lemma step (m T : ℕ) (h : ∀ n ∈ Finset.Icc 1 24, n ^ (2 + 2 * T) % m = n ^ 2 % m)
    (p : ℕ) (hp : 1 ≤ p) : f (p + T) % m = f p % m := by
  unfold f
  rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  refine congrArg (· % m) (Finset.sum_congr rfl fun n hn => ?_)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have e1 : n ^ (2 * (q + 1 + T)) = n ^ (2 * q) * n ^ (2 + 2 * T) := by
    rw [← pow_add]; congr 1; ring
  have e2 : n ^ (2 * (q + 1)) = n ^ (2 * q) * n ^ 2 := by
    rw [← pow_add]; congr 1
  rw [e1, e2]; exact Nat.ModEq.mul_left _ (h n hn)

lemma reduce (m T : ℕ) (hT : 1 ≤ T) (h : ∀ n ∈ Finset.Icc 1 24, n ^ (2 + 2 * T) % m = n ^ 2 % m) :
    ∀ p, 1 ≤ p → f p % m = f ((p - 1) % T + 1) % m := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    by_cases hpT : p ≤ T
    · have : (p - 1) % T = p - 1 := Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.sub_add_cancel hp]
    · have h1 := ih (p - T) (by omega) (by omega)
      have h3 := step m T h (p - T) (by omega)
      rw [show p - T + T = p by omega] at h3
      have h2 : (p - 1) % T = (p - T - 1) % T := by
        have : p - 1 = (p - T - 1) + T := by omega
        rw [this, Nat.add_mod_right]
      rw [h3, h1, h2]

end OMA.X_mo_484571

open OMA.X_mo_484571 in
theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  refine ⟨by decide, fun p hp h3 => ?_⟩
  have hp1 : 1 ≤ p := by omega
  have hodd : p % 2 = 1 := by
    by_contra hc
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h | h <;> omega
  have h3' : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have A : f p % 4 = 0 := by
    rw [reduce 4 1 le_rfl (by decide) p hp1, Nat.mod_one]; decide
  have B : f p % 25 = 0 := by
    rw [reduce 25 10 (by norm_num) (by decide) p hp1]
    have : (p - 1) % 10 % 2 = 0 := by omega
    have hr : (p - 1) % 10 < 10 := Nat.mod_lt _ (by norm_num)
    interval_cases hq : (p - 1) % 10 <;> first | omega | decide
  have C : f p % 49 = 0 := by
    rw [reduce 49 21 (by norm_num) (by decide) p hp1]
    have : (p - 1) % 21 % 3 ≠ 2 := by omega
    have hr : (p - 1) % 21 < 21 := Nat.mod_lt _ (by norm_num)
    interval_cases hq : (p - 1) % 21 <;> first | omega | decide
  show 70 ^ 2 ∣ f p
  have h4 : 4 ∣ f p := Nat.dvd_of_mod_eq_zero A
  have h25 : 25 ∣ f p := Nat.dvd_of_mod_eq_zero B
  have h49 : 49 ∣ f p := Nat.dvd_of_mod_eq_zero C
  have h100 : 100 ∣ f p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h4 h25
  have : 100 * 49 ∣ f p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h100 h49
  simpa using this
