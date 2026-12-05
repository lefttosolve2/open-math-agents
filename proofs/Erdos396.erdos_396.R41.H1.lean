import OMAReductions.R_Erdos396_erdos_396_R41
import Mathlib

-- Step Erdos396.erdos_396.R41.H1: p-adic valuations are invariant under shifts by multiples of p ^ L
-- for residues below p ^ L, hence for falling factorials, and the (k + 1)! minimum criterion.
-- Credit: @faddat

/-!
If `0 < u < p ^ L` and `v = v_p(u)` then `v < L`, `p ^ v ∣ p ^ L q + u` and `p ^ (v + 1) ∤ p ^ L q + u`.
The falling factorial of `p ^ L q + m` is the product of the shifted factors `p ^ L q + (m - i)`.
With `m = k + 1` this gives `v_p((k + 1)!)`, which is always a lower bound since `(k + 1)!` divides
the falling factorial.
-/

namespace OMA.E396R41H1

theorem shift (p L q u : ℕ) (hp : p.Prime) (hu : 0 < u) (huL : u < p ^ L) :
    u.factorization p < L ∧ (p ^ L * q + u).factorization p = u.factorization p := by
  have hd : p ^ u.factorization p ∣ u := Nat.ordProj_dvd u p
  have hvL : u.factorization p < L := by
    have := Nat.le_of_dvd hu hd
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt this huL)
  refine ⟨hvL, le_antisymm ?_ ?_⟩
  · by_contra h
    push_neg at h
    have h1 : p ^ (u.factorization p + 1) ∣ p ^ L * q + u :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr h
    have h2 : p ^ (u.factorization p + 1) ∣ p ^ L * q :=
      (pow_dvd_pow p hvL).mul_right q
    have h3 : p ^ (u.factorization p + 1) ∣ u := (Nat.dvd_add_right h2).mp h1
    have := (hp.pow_dvd_iff_le_factorization hu.ne').mp h3
    omega
  · apply (hp.pow_dvd_iff_le_factorization (by omega)).mp
    exact Nat.dvd_add ((pow_dvd_pow p hvL.le).mul_right q) hd

theorem shift_desc (p k L q m : ℕ) (hp : p.Prime) (hkm : k < m) (hm : m < p ^ L) :
    ((p ^ L * q + m).descFactorial (k + 1)).factorization p =
      (m.descFactorial (k + 1)).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
    Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [show p ^ L * q + m - i = p ^ L * q + (m - i) by omega]
  exact (shift p L q (m - i) hp (by omega) (by omega)).2

theorem dfne {k n : ℕ} (hkn : k < n) : n.descFactorial (k + 1) ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

end OMA.E396R41H1

open OMA.E396R41H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R41.H1 := by
  refine ⟨shift, shift_desc, ?_⟩
  intro k n hkn
  have hlow : ∀ p : ℕ, ((k + 1).factorial).factorization p ≤ (n.descFactorial (k + 1)).factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (dfne hkn)).mpr
      (Nat.factorial_dvd_descFactorial n (k + 1))
  have hmin : ∀ p L : ℕ, p.Prime → k + 1 < p ^ L → n % p ^ L = k + 1 →
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
    intro p L hp hL hmod
    have hn : n = p ^ L * (n / p ^ L) + (k + 1) := by
      rw [← hmod]; exact (Nat.div_add_mod n (p ^ L)).symm
    rw [hn, shift_desc p k L (n / p ^ L) (k + 1) hp (by omega) hL, Nat.descFactorial_self]
  refine ⟨hlow, hmin, fun h => ?_⟩
  rw [← Nat.factorization_le_iff_dvd (dfne hkn) (Nat.centralBinom_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ n.descFactorial (k + 1)
    · rcases h p hp hd with ⟨L, hL, hmod, hle⟩ | hle
      · rw [hmin p L hp hL hmod]; exact hle
      · exact hle
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
