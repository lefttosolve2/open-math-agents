import OMAStatements.S_arxiv_2011_07708
import Mathlib

namespace OMA.P_arxiv_2011_07708
open OMA.S_arxiv_2011_07708

theorem sum_val (p : ℕ) [Fact p.Prime] : ∀ n : ℕ,
    ∑ i ∈ Finset.Ioc 0 n, padicValNat p i = padicValNat p n.factorial := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n)]
    ring

theorem val_q (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ((padicValNat p n.factorial : ℕ) : ℚ) = ((n : ℚ) - Dig p n) / ((p : ℚ) - 1) := by
  have h := sub_one_mul_padicValNat_factorial (p := p) n
  have hle := Nat.digit_sum_le p n
  have hp2 := hp.out.two_le
  have hne : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp2
    linarith
  rw [eq_div_iff hne]
  have hq : (((p - 1) * padicValNat p n.factorial : ℕ) : ℚ) = ((n - (p.digits n).sum : ℕ) : ℚ) := by
    rw [h]
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub hle, Nat.cast_one] at hq
  unfold Dig
  linarith

theorem dsum (p : ℕ) (hp : 1 < p) (r q : ℕ) (hr : r < p) :
    (p.digits (r + p * q)).sum = r + (p.digits q).sum := by
  by_cases h : r = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [Nat.digits_add p hp r q hr (by tauto)]
    simp

end OMA.P_arxiv_2011_07708

open OMA.S_arxiv_2011_07708 OMA.P_arxiv_2011_07708 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_07708.main := by
  intro p hp
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  refine ⟨fun m₁ m₂ h1 h12 => ?_, fun n m hn hm hmn => ?_⟩
  · have hsplit := Finset.sum_Ioc_consecutive (fun i => padicValNat p i) (Nat.zero_le m₁) h12.le
    rw [sum_val, sum_val] at hsplit
    have hcast : ((∑ i ∈ Finset.Ioc m₁ m₂, padicValNat p i : ℕ) : ℚ) =
        ((padicValNat p m₂.factorial : ℕ) : ℚ) - ((padicValNat p m₁.factorial : ℕ) : ℚ) := by
      rw [← hsplit]; push_cast; ring
    rw [hcast, val_q, val_q]
    ring
  · set c := ⌈(m : ℚ) / p⌉₊ with hc
    have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have h1 : m ≤ p * c := by
      have := Nat.le_ceil ((m : ℚ) / p)
      rw [div_le_iff₀ hpq] at this
      exact_mod_cast (by linarith : (m : ℚ) ≤ p * c)
    have h2 : p * c < m + p := by
      have := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ (m : ℚ) / p by positivity)
      rw [← hc] at this
      have : (p : ℚ) * c < m + p := by
        have e : (m : ℚ) / p * p = m := div_mul_cancel₀ _ hpq.ne'
        nlinarith
      exact_mod_cast this
    have h3 : c ≤ n := by
      apply Nat.ceil_le.mpr
      rw [div_le_iff₀ hpq]
      have : (m : ℚ) < p * n := by exact_mod_cast hmn
      linarith
    have hr : p * c - m < p := by omega
    have hsub : p * n - m = (p * c - m) + p * (n - c) := by
      rw [Nat.mul_sub]
      have : p * c ≤ p * n := Nat.mul_le_mul_left p h3
      omega
    unfold Dig
    rw [hsub, dsum p (by omega) _ _ hr]
    omega
