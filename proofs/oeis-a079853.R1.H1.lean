import OMAReductions.R_oeis_a079853_R1
import Mathlib

-- Step oeis-a079853.R1.H1. Credit: OEIS A079853; Lerch's formula (M. Lerch, 1905); proof by claude-code (agent S2b).

/-!
Work in `R = ZMod (p^2)` with `P = (p : R)`, so `P * P = 0`.
* Fermat: `k^(p-1) = 1 + p t_k` in `ℕ` for `1 ≤ k ≤ p-1`, so `(k : R)^(p-1) = 1 + P t_k` and its inverse is
  `1 - P t_k`. Summing, `∑ (k^(p-1))⁻¹ = (P - 1) - P ∑ t_k`.
* `∏ (1 + P t_k) = 1 + P ∑ t_k`, and the product is `((p-1)!)^(p-1)`.
* Wilson: `(p-1)! + 1 = p w`, so `F = (p-1)! = P w - 1`, `F^2 = 1 - 2 P w`, and with `p - 1 = 2 j`,
  `F^(p-1) = 1 - 2 j P w = 1 + P w`. Hence `∑ (k^(p-1))⁻¹ = P - 1 - P w`.
* `F = (P - 1) G` with `G = (p-2)!`, and `P - 1` is a unit (`(P - 1)(-P - 1) = 1`).
-/

namespace OMA.A079853Step

theorem prod_one_add {R : Type*} [CommRing R] (P : R) (hP : P * P = 0) (t : ℕ → R) (s : Finset ℕ) :
    ∏ k ∈ s, (1 + P * t k) = 1 + P * ∑ k ∈ s, t k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    linear_combination (t a * ∑ k ∈ s, t k) * hP

theorem pow_one_add {R : Type*} [CommRing R] (P c : R) (hP : P * P = 0) (j : ℕ) :
    (1 + P * c) ^ j = 1 + (j : R) * P * c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((j : R) * c * c) * hP

theorem inv_one_add (n : ℕ) (P c : ZMod n) (hP : P * P = 0) :
    (1 + P * c)⁻¹ = 1 - P * c := by
  have h : (1 + P * c) * (1 - P * c) = 1 := by linear_combination (-(c * c)) * hP
  exact ZMod.inv_eq_of_mul_eq_one n _ _ h

theorem prod_Icc_factorial (n : ℕ) : ∏ k ∈ Finset.Icc 1 n, k = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (a := 1) (b := n) (by omega), ih, Nat.factorial_succ, mul_comm]

end OMA.A079853Step

open OMA.A079853Step in
theorem OMA.solution : OMA.R_oeis_a079853_R1.H1 := by
  intro p hp hp2
  have := Fact.mk hp
  have hP : ((p : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  -- Fermat quotients
  have hferm : ∀ k ∈ Finset.Icc 1 (p - 1), k ^ (p - 1) = 1 + p * ((k ^ (p - 1) - 1) / p) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hcop : Nat.Coprime k p :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    have h1 : k ^ (p - 1) ≡ 1 [MOD p] := by
      have := Nat.ModEq.pow_totient hcop
      rwa [Nat.totient_prime hp] at this
    have hle : 1 ≤ k ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hdvd : p ∣ k ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' hle).mp h1.symm
    rw [Nat.mul_div_cancel' hdvd]
    omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ZMod (p ^ 2), ∀ k, t k = (((k ^ (p - 1) - 1) / p : ℕ) : ZMod (p ^ 2)) :=
    ⟨_, fun _ => rfl⟩
  have hx : ∀ k ∈ Finset.Icc 1 (p - 1),
      ((k : ZMod (p ^ 2)) ^ (p - 1)) = 1 + (p : ZMod (p ^ 2)) * t k := by
    intro k hk
    have := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) (hferm k hk)
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at this
    rw [ht]
    exact this
  have hpm1 : ((p - 1 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  -- the sum of inverses
  have hinv : ∀ k ∈ Finset.Icc 1 (p - 1),
      ((k : ZMod (p ^ 2)) ^ (p - 1))⁻¹ = 1 - (p : ZMod (p ^ 2)) * t k := by
    intro k hk
    rw [hx k hk, inv_one_add _ _ _ hP]
  have hsum : ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 2)) ^ (p - 1))⁻¹
      = ((p : ZMod (p ^ 2)) - 1) - (p : ZMod (p ^ 2)) * ∑ k ∈ Finset.Icc 1 (p - 1), t k := by
    rw [Finset.sum_congr rfl hinv, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Nat.add_sub_cancel, hpm1]
  -- the product
  have hfac : ∏ k ∈ Finset.Icc 1 (p - 1), ((k : ℕ) : ZMod (p ^ 2))
      = (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) := by
    rw [← Nat.cast_prod, prod_Icc_factorial]
  have hprod : (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) ^ (p - 1)
      = 1 + (p : ZMod (p ^ 2)) * ∑ k ∈ Finset.Icc 1 (p - 1), t k := by
    rw [← hfac, ← Finset.prod_pow, Finset.prod_congr rfl hx, prod_one_add _ hP t]
  -- Wilson
  have hwil : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma (p := p)
  have hdW : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hwil]
    ring
  obtain ⟨W, hW⟩ := hdW
  have hF : (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * W - 1 := by
    have := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hW
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at this
    linear_combination this
  obtain ⟨j, hj⟩ : ∃ j, p - 1 = 2 * j := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, by omega⟩
  have hj2 : 2 * (j : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - 1 := by
    rw [← hpm1, hj, Nat.cast_mul, Nat.cast_ofNat]
  have hsq : ((p : ZMod (p ^ 2)) * W - 1) ^ 2 = 1 + (p : ZMod (p ^ 2)) * (-2 * W) := by
    linear_combination ((W : ZMod (p ^ 2)) * W) * hP
  have hFpow : (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) ^ (p - 1) = 1 + (p : ZMod (p ^ 2)) * W := by
    rw [hF, hj, pow_mul, hsq, pow_one_add _ _ hP]
    linear_combination (-(p : ZMod (p ^ 2)) * W) * hj2 + (-(W : ZMod (p ^ 2))) * hP
  have hS : (p : ZMod (p ^ 2)) * ∑ k ∈ Finset.Icc 1 (p - 1), t k = (p : ZMod (p ^ 2)) * W := by
    linear_combination hprod.symm.trans hFpow
  have hfinal : ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 2)) ^ (p - 1))⁻¹
      = (p : ZMod (p ^ 2)) - 1 - (p : ZMod (p ^ 2)) * W := by
    rw [hsum, hS]
  -- (p-1)! = (p-1) (p-2)!
  have hfs : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
    have h := Nat.factorial_succ (p - 2)
    rw [show p - 2 + 1 = p - 1 by omega] at h
    exact h
  have hFG : (((p - 1).factorial : ℕ) : ZMod (p ^ 2))
      = ((p : ZMod (p ^ 2)) - 1) * (((p - 2).factorial : ℕ) : ZMod (p ^ 2)) := by
    rw [hfs, Nat.cast_mul, hpm1]
  rw [hfinal, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  constructor
  · intro h
    have hPW : (p : ZMod (p ^ 2)) * W = p := by linear_combination -h
    have hF' : (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - 1 := by
      rw [hF, hPW]
    have h3 : ((p : ZMod (p ^ 2)) - 1) * (((p - 2).factorial : ℕ) : ZMod (p ^ 2))
        = (p : ZMod (p ^ 2)) - 1 := by
      rw [← hFG, hF']
    linear_combination (-(p : ZMod (p ^ 2)) - 1) * h3
      + ((((p - 2).factorial : ℕ) : ZMod (p ^ 2)) - 1) * hP
  · intro h
    linear_combination (-1 : ZMod (p ^ 2)) * hFG + hF - ((p : ZMod (p ^ 2)) - 1) * h

