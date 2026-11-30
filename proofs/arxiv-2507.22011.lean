import OMAStatements.S_arxiv_2507_22011
import Mathlib

-- Problem: arXiv 2507.22011, Lemma lemma:a_binomial_identity (double q-binomial sum)
-- Credit: @yhay81
-- Proof: as in the paper. The finite q-binomial (Rothe) identity
-- sum_b (-1)^b q^(b choose 2) x^b / ((q;q)_b (q;q)_(N-b)) = prod_{r<N} (1 - x q^r) / (q;q)_N
-- is proved by induction on N over the antidiagonal (q-Pascal). For fixed a the inner sum is
-- this with x = q^(1-a), which vanishes for 1 <= a <= N (factor r = a - 1); a = 0 gives 1/(q;q)_N.

namespace OMA.PArxiv2507_22011

open Finset OMA.S_arxiv_2507_22011

theorem qPoch_succ (q : ℝ) (k : ℕ) : qPoch q (k + 1) = qPoch q k * (1 - q ^ (k + 1)) := by
  simp [qPoch, prod_range_succ]

theorem qPoch_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (k : ℕ) : 0 < qPoch q k := by
  apply prod_pos; intro r _
  have : q ^ (r + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
  linarith

noncomputable def c (q : ℝ) (b : ℕ) : ℝ := (-1) ^ b * q ^ (b.choose 2)

theorem c_succ (q : ℝ) (b : ℕ) : c q (b + 1) = -(c q b * q ^ b) := by
  simp only [c, Nat.choose_succ_succ, Nat.choose_one_right, pow_succ, pow_add]; ring

noncomputable def Tf (q : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ antidiagonal N, c q p.1 * x ^ p.1 / (qPoch q p.1 * qPoch q p.2)

theorem step (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (N : ℕ) (x : ℝ) :
    (1 - q ^ (N + 1)) * Tf q (N + 1) x = (1 - x) * Tf q N (x * q) := by
  have hP := qPoch_pos q h0 h1
  have split : ∀ p ∈ antidiagonal (N + 1),
      (1 - q ^ (N + 1)) * (c q p.1 * x ^ p.1 / (qPoch q p.1 * qPoch q p.2)) =
        c q p.1 * x ^ p.1 * q ^ p.1 * (1 - q ^ p.2) / (qPoch q p.1 * qPoch q p.2) +
        c q p.1 * x ^ p.1 * (1 - q ^ p.1) / (qPoch q p.1 * qPoch q p.2) := by
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have hq : q ^ (N + 1) = q ^ p.1 * q ^ p.2 := by rw [← pow_add, hp]
    rw [hq]
    have := hP p.1; have := hP p.2
    field_simp
    ring
  rw [Tf, mul_sum, sum_congr rfl split, sum_add_distrib]
  rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ]
  simp only [pow_zero, sub_self, mul_zero, zero_div, zero_add]
  rw [Tf, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have := hP p.1; have := hP p.2
  rw [qPoch_succ, qPoch_succ, c_succ]
  have n1 : (1 - q ^ (p.2 + 1)) ≠ 0 := by
    have : q ^ (p.2 + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
    linarith
  have n2 : (1 - q ^ (p.1 + 1)) ≠ 0 := by
    have : q ^ (p.1 + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
    linarith
  field_simp
  ring

theorem rothe (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ∀ N : ℕ, ∀ x : ℝ, Tf q N x * qPoch q N = ∏ r ∈ range N, (1 - x * q ^ r) := by
  intro N
  induction N with
  | zero => intro x; simp [Tf, qPoch, c]
  | succ N ih =>
    intro x
    rw [qPoch_succ, prod_range_succ', pow_zero, mul_one]
    have e := step q h0 h1 N x
    have := ih (x * q)
    calc Tf q (N + 1) x * (qPoch q N * (1 - q ^ (N + 1)))
        = qPoch q N * ((1 - q ^ (N + 1)) * Tf q (N + 1) x) := by ring
      _ = qPoch q N * ((1 - x) * Tf q N (x * q)) := by rw [e]
      _ = (1 - x) * (Tf q N (x * q) * qPoch q N) := by ring
      _ = _ := by
          rw [this, mul_comm]
          congr 1
          refine prod_congr rfl fun r _ => ?_
          rw [pow_succ]; ring

theorem choose2 (n : ℕ) : ((n.choose 2 : ℕ) : ℤ) * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linear_combination ih

theorem expo (a b : ℕ) : ((((a : ℤ) - b) ^ 2 + a + b) / 2) =
    (((a + 1).choose 2 : ℕ) : ℤ) + (1 - (a : ℤ)) * b + ((b.choose 2 : ℕ) : ℤ) := by
  have h1 := choose2 (a + 1)
  have h2 := choose2 b
  push_cast at h1
  rw [show ((a : ℤ) - b) ^ 2 + a + b =
    2 * ((((a + 1).choose 2 : ℕ) : ℤ) + (1 - (a : ℤ)) * b + ((b.choose 2 : ℕ) : ℤ)) by
      linear_combination -h1 - h2]
  omega

end OMA.PArxiv2507_22011

open Finset OMA.S_arxiv_2507_22011 OMA.PArxiv2507_22011 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22011.main := by
  intro N q h0 h1
  have hq : q ≠ 0 := h0.ne'
  have hP := qPoch_pos q h0 h1
  have inner : ∀ a, ∑ b ∈ range (N + 1),
      (-1) ^ (a + b) * q ^ ((((a : ℤ) - b) ^ 2 + a + b) / 2) /
        (qPoch q (N - a) * qPoch q a * qPoch q (N - b) * qPoch q b) =
      (-1) ^ a * q ^ ((a + 1).choose 2) / (qPoch q (N - a) * qPoch q a) *
        (Tf q N (q ^ (1 - (a : ℤ)))) := by
    intro a
    rw [Tf, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have hb' := mem_range.1 hb
    simp only
    rw [expo, zpow_add₀ hq, zpow_add₀ hq, zpow_natCast, zpow_natCast, zpow_mul, zpow_natCast]
    have := hP (N - a); have := hP a; have := hP (N - b); have := hP b
    simp only [c]
    field_simp
    ring
  rw [sum_congr rfl fun a _ => inner a]
  rw [sum_eq_single 0]
  · have := rothe q h0 h1 N (q ^ (1 - ((0 : ℕ) : ℤ)))
    have e : Tf q N (q ^ (1 - ((0 : ℕ) : ℤ))) = 1 := by
      have hPN := hP N
      rw [← mul_left_inj' hPN.ne', this, one_mul]
      simp [qPoch, pow_succ]
      refine prod_congr rfl fun r _ => by ring
    rw [e]
    simp [qPoch]
  · intro a ha ha0
    have ha' := mem_range.1 ha
    have := rothe q h0 h1 N (q ^ (1 - (a : ℤ)))
    have hz : ∏ r ∈ range N, (1 - q ^ (1 - (a : ℤ)) * q ^ r) = 0 := by
      apply prod_eq_zero (i := a - 1) (mem_range.2 (by omega))
      rw [← zpow_natCast, ← zpow_add₀ hq]
      have : (1 - (a : ℤ)) + ((a - 1 : ℕ) : ℤ) = 0 := by omega
      rw [this]; simp
    rw [hz] at this
    have hT : Tf q N (q ^ (1 - (a : ℤ))) = 0 := by
      have := hP N
      rcases mul_eq_zero.1 ‹Tf q N (q ^ (1 - (a : ℤ))) * qPoch q N = 0› with h | h
      · exact h
      · linarith
    rw [hT, mul_zero]
  · intro h; simp at h

