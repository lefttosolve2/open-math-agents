import OMAReductions.R_OeisA197630_conjecture_R2
import Mathlib

-- Step OeisA197630.conjecture.R2.H1: hypothesis H1 of reduction OeisA197630.conjecture.R2 (Lerch formula via Fermat, Wilson and a mod p^2 product)
-- Credit: @ehsanmok

namespace OMA.A197630H1
open OeisA197630

lemma prod_expand (p : ℤ) (s : Finset ℕ) (q : ℕ → ℤ) :
    ∃ c : ℤ, ∏ k ∈ s, (1 + p * q k) = 1 + p * ∑ k ∈ s, q k + p^2 * c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨q a * ∑ k ∈ s, q k + (1 + p * q a) * c, ?_⟩
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hc]
    ring

lemma pow_expand (p w : ℤ) (m : ℕ) :
    ∃ c : ℤ, (p * w - 1)^m = (-1)^m * (1 - (m : ℤ) * p * w) + p^2 * c := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(-1)^m * (-(m : ℤ) * w^2) + c * (p * w - 1), ?_⟩
    rw [pow_succ, hc]
    push_cast
    ring

lemma fermat_dvd (p k : ℕ) (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (p : ℤ) ∣ (k : ℤ)^(p-1) - 1 := by
  have hcop : IsCoprime (k : ℤ) p := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hk1 hkp))
  exact Int.prime_dvd_pow_sub_one hp hcop

lemma wilson_dvd (p : ℕ) (hp : p.Prime) : (p : ℤ) ∣ (((p-1).factorial : ℕ) : ℤ) + 1 := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.wilsons_lemma]
  ring

lemma fact_bound (m : ℕ) (hm : 2 ≤ m) : m.factorial + m ≤ m^m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h1 : j.factorial ≤ j^j := Nat.factorial_le_pow j
  have h2 : j^j < (j+1)^j := Nat.pow_lt_pow_left (by omega) (by omega)
  have h3 : j.factorial + 1 ≤ (j+1)^j := by omega
  rw [Nat.factorial_succ, pow_succ]
  nlinarith [Nat.mul_le_mul_left (j+1) h3]

end OMA.A197630H1

open OeisA197630 OMA.A197630H1 in
theorem OMA.solution : OMA.R_OeisA197630_conjecture_R2.H1 := by
  intro p hp h7
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hq : ∀ k ∈ Finset.Ico 1 p, (k : ℤ)^(p-1) = 1 + p * fermatQuotient k p := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    unfold fermatQuotient
    rw [Int.mul_ediv_cancel' (fermat_dvd p k hp hk.1 hk.2)]
    ring
  have hw : (((p-1).factorial : ℕ) : ℤ) = p * wilsonQuotient p - 1 := by
    unfold wilsonQuotient
    rw [Int.mul_ediv_cancel' (wilson_dvd p hp)]
    ring
  have hprod : ∏ k ∈ Finset.Ico 1 p, (k : ℤ)^(p-1) = (((p-1).factorial : ℕ) : ℤ)^(p-1) := by
    rw [Finset.prod_pow]
    congr 1
    have := Finset.prod_Ico_id_eq_factorial (p-1)
    rw [Nat.sub_add_cancel hp.one_le] at this
    rw [← this]
    push_cast
    rfl
  have hlhs : ∏ k ∈ Finset.Ico 1 p, (k : ℤ)^(p-1)
      = ∏ k ∈ Finset.Ico 1 p, (1 + p * fermatQuotient k p) := Finset.prod_congr rfl hq
  have heven : (-1 : ℤ)^(p-1) = 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨j, hj⟩
    · omega
    · exact Even.neg_one_pow ⟨j, by omega⟩
  show ((((∑ k ∈ Finset.Ico 1 p, fermatQuotient k p) - wilsonQuotient p) / (p : ℤ)).natAbs : ℤ)
      * p^2 = _
  obtain ⟨c1, hc1⟩ := prod_expand (p : ℤ) (Finset.Ico 1 p) (fun k => fermatQuotient k p)
  obtain ⟨c2, hc2⟩ := pow_expand (p : ℤ) (wilsonQuotient p) (p-1)
  rw [← hlhs, hprod, hw, hc2, heven, hm] at hc1
  set S := ∑ k ∈ Finset.Ico 1 p, fermatQuotient k p with hS
  set w := wilsonQuotient p with hw_def
  have key : (p : ℤ) * (S - w) = p * (p * (c2 - c1 - w)) := by
    linear_combination -hc1
  have hd : S - w = p * (c2 - c1 - w) := mul_left_cancel₀ hp0 key
  have hpS : (p : ℤ) * S = ∑ k ∈ Finset.Ico 1 p, (k : ℤ)^(p-1) - ((p : ℤ) - 1) := by
    rw [hS, Finset.mul_sum]
    rw [Finset.sum_congr rfl hq, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one, hm]
    ring
  have hr : ∑ k ∈ Finset.range p, (k : ℤ)^(p-1) = ∑ k ∈ Finset.Ico 1 p, (k : ℤ)^(p-1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p)]
    simp [zero_pow (by omega : p - 1 ≠ 0)]
  have hsub : ({1, p-1} : Finset ℕ) ⊆ Finset.Ico 1 p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Ico]
    omega
  have hge : (1 : ℤ) + ((p-1 : ℕ) : ℤ)^(p-1) ≤ ∑ k ∈ Finset.Ico 1 p, (k : ℤ)^(p-1) := by
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k : ℕ => (k : ℤ)^(p-1)) (fun i _ _ => by positivity)
    rw [Finset.sum_pair (by omega : (1:ℕ) ≠ p - 1)] at this
    simp only [Nat.cast_one, one_pow] at this
    exact this
  have hfb : (((p-1).factorial : ℕ) : ℤ) + ((p-1 : ℕ) : ℤ) ≤ ((p-1 : ℕ) : ℤ)^(p-1) := by
    exact_mod_cast fact_bound (p-1) (by omega)
  have hd0 : 0 ≤ c2 - c1 - w := by
    by_contra hneg
    rw [not_le] at hneg
    have hpp : (0 : ℤ) < p * p := by positivity
    have := mul_neg_of_pos_of_neg hpp hneg
    linarith [key, hpS, hw, hge, hfb, hm]
  rw [hd, Int.mul_ediv_cancel_left _ hp0, Int.natAbs_of_nonneg hd0]
  linear_combination (-(p : ℤ)) * hd + hpS + hw - hr

