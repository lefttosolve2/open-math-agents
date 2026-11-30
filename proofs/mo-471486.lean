import OMAStatements.S_mo_471486
import Mathlib

open OMA.S_mo_471486

namespace Aux471486

lemma modfact (N p r X : ℕ) (h : N = r + p*X) (hr : r < p) : N % p = r := by
  subst h; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

lemma per (p q j : ℕ) (hq : Odd q) (hcop : Nat.Coprime p q) (hj0 : 0 < j) (hjp : j < p) :
    (-1:ℚ)^(j*q/p) = 8*(term q (2*p) j + term q (2*p) (p + j)) - 4*term q p j := by
  have hdm : p * (j*q/p) + j*q%p = j*q := Nat.div_add_mod _ _
  have hr : j*q%p < p := Nat.mod_lt _ (by omega)
  have hr0 : j*q%p ≠ 0 := by
    intro h
    have h1 : p ∣ j*q := Nat.dvd_of_mod_eq_zero h
    have h2 := hcop.dvd_of_dvd_mul_right h1
    exact absurd (Nat.le_of_dvd hj0 h2) (by omega)
  obtain ⟨c, hc⟩ := hq
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  unfold term
  generalize hR : j*q%p = r at hdm hr hr0 ⊢
  rcases Nat.even_or_odd (j*q/p) with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hs : (-1:ℚ)^(j*q/p) = 1 := by rw [ha]; exact Even.neg_one_pow ⟨a, rfl⟩
    rw [ha] at hdm
    have m1 : j*q % (2*p) = r := modfact _ _ _ a (by linarith) (by omega)
    have m2 : (p+j)*q % (2*p) = p + r := modfact _ _ _ (c+a) (by rw [hc] at hdm ⊢; linarith) (by omega)
    rw [hs, m1, m2, if_neg hr0, if_neg hr0, if_neg (by omega)]
    push_cast
    field_simp
    ring
  · have hs : (-1:ℚ)^(j*q/p) = -1 := by rw [ha]; exact Odd.neg_one_pow ⟨a, rfl⟩
    rw [ha] at hdm
    have m1 : j*q % (2*p) = p + r := modfact _ _ _ a (by linarith) (by omega)
    have m2 : (p+j)*q % (2*p) = r := modfact _ _ _ (c+a+1) (by rw [hc] at hdm ⊢; linarith) (by omega)
    rw [hs, m1, m2, if_neg hr0, if_neg hr0, if_neg (by omega)]
    push_cast
    field_simp
    ring

end Aux471486

open Aux471486 in
theorem OMA.solution : type_of% @OMA.S_mo_471486.main:= by
  intro p q hq hqp hp hq' hcop
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  unfold dedekind
  have hmid : term q (2*(m+1)) (m+1) = 0 := by
    unfold term
    have : ((m+1:ℕ):ℚ) / ((2*(m+1):ℕ):ℚ) = 1/2 := by
      push_cast; field_simp
    rw [this]; ring
  have key : ∀ i ∈ Finset.range m, (-1:ℚ)^((i+1)*q/(m+1)) =
      8*(term q (2*(m+1)) (i+1) + term q (2*(m+1)) (m + 1 + i + 1)) - 4 * term q (m+1) (i+1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show m + 1 + i + 1 = (m+1) + (i+1) by omega]
    exact per (m+1) q (i+1) hq' hcop (by omega) (by omega)
  rw [show 2*(m+1)-1 = m + 1 + m by omega, Finset.sum_range_add, Finset.sum_range_succ, hmid,
    add_zero, show m + 1 - 1 = m by omega, Finset.sum_congr rfl key, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
