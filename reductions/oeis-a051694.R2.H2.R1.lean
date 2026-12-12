import OMAReductions.R_oeis_a051694_R2
import Mathlib

-- Credit: @Hamster2022
/-!
A first-order product expansion and the rising factorial identity
reduce the interval sum to two binomial coefficients modulo p².
The split distinguishes the two possible lengths of the interval.
-/
namespace OMA.R_oeis_a051694_R2_H2_R1
open Finset

def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p → p % 5 ≤ 2 →
  let a := p/5
  ¬ (p+2*a).choose a ≡ (2*a).choose a [MOD p^2]

def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p → 3 ≤ p % 5 →
  let a := p/5
  ¬ (p+2*a+1).choose (a+1) ≡ (2*a+1).choose (a+1) [MOD p^2]

private lemma block (a k c : ℕ) :
    (∏ j ∈ Icc (a+1) (a+k), (j+c)) = (a+c+1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : insert (a+k+1) (Icc (a+1) (a+k)) = Icc (a+1) (a+k+1) := by
      ext x
      simp only [mem_insert, mem_Icc]
      omega
    rw [← Nat.add_assoc, ← h, prod_insert (by simp), ih, Nat.ascFactorial_succ]
    ring

private lemma cancelBlock {a k p : ℕ} (hp : p.Prime) (hk : k < p)
    (hc : (∏ j ∈ Icc (a+1) (a+k), (j+p)) ≡
      (∏ j ∈ Icc (a+1) (a+k), j) [MOD p^2]) :
    (p+(a+k)).choose k ≡ (a+k).choose k [MOD p^2] := by
  have h0 := block a k 0
  simp only [Nat.add_zero] at h0
  rw [block, h0, Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.ascFactorial_eq_factorial_mul_choose, show a+p+k = p+(a+k) by omega] at hc
  have hcop : Nat.Coprime (Nat.factorial k) (p^2) :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => hk.not_ge ((hp.dvd_factorial).mp hd))).symm.pow_right 2
  exact Nat.ModEq.cancel_left_of_coprime hcop.symm hc

private lemma expansion {p : ℕ} [Fact p.Prime] (s : Finset ℕ)
    (hs : ∀ j ∈ s, (j : ZMod p) ≠ 0) :
    ∃ t : ℕ, (∏ j ∈ s, (j+p)) ≡ (∏ j ∈ s, j) + p*t [MOD p^2] ∧
      (t : ZMod p) = (∏ j ∈ s, (j : ZMod p)) * ∑ j ∈ s, (j : ZMod p)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [Nat.ModEq], by simp⟩
  | @insert a s ha ih =>
    have hu := hs a (mem_insert_self _ _)
    obtain ⟨t,ht,hcast⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    refine ⟨a*t + ∏ j ∈ s, j, ?_, ?_⟩
    · rw [prod_insert ha, prod_insert ha]
      apply (ht.mul_left (a+p)).trans
      rw [show (a+p)*((∏ j ∈ s, j) + p*t) =
        (a*(∏ j ∈ s, j) + p*(a*t + ∏ j ∈ s, j)) + p^2*t by ring]
      exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    · rw [prod_insert ha, sum_insert ha, Nat.cast_add, Nat.cast_mul,
          Nat.cast_prod, hcast, mul_add, mul_right_comm _ _ ((a : ZMod p)⁻¹),
          mul_inv_cancel₀ hu]
      ring

theorem main : H1 → H2 → OMA.R_oeis_a051694_R2.H2 := by
  intro h1 h2 p hp h5 hzero
  let : Fact p.Prime := ⟨hp⟩
  let s := Icc (p/5+1) (2*p/5)
  have hu : ∀ j ∈ s, (j : ZMod p) ≠ 0 := by
    intro j hj he
    obtain ⟨hl,hr⟩ := mem_Icc.mp hj
    have hd := (ZMod.natCast_eq_zero_iff j p).mp he
    exact (by omega : j < p).not_ge (Nat.le_of_dvd (by omega) hd)
  obtain ⟨t,ht,hcast⟩ := expansion s hu
  rw [show (∑ j ∈ s, (j : ZMod p)⁻¹) = 0 from hzero, mul_zero] at hcast
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff t p).mp hcast
  have hc : (∏ j ∈ s, (j+p)) ≡ (∏ j ∈ s, j) [MOD p^2] := by
    apply ht.trans
    rw [hk, ← mul_assoc, ← sq]
    exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
  dsimp only [s] at hc
  by_cases hr : p % 5 ≤ 2
  · rw [show 2*p/5 = p/5 + p/5 by omega] at hc
    have hb := cancelBlock (a := p/5) (k := p/5) hp (by omega) hc
    rw [← two_mul] at hb
    exact h1 p hp h5 hr hb
  · rw [show 2*p/5 = p/5 + (p/5+1) by omega] at hc
    have hb := cancelBlock (a := p/5) (k := p/5+1) hp (by omega) hc
    rw [show p/5 + (p/5+1) = 2*(p/5)+1 by omega, ← Nat.add_assoc] at hb
    exact h2 p hp h5 (by omega) hb

end OMA.R_oeis_a051694_R2_H2_R1
