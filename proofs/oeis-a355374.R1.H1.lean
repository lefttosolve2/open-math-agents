import OMAReductions.R_oeis_a355374_R1

namespace A8A355374

lemma filter_eq (N : ℕ) : ((Finset.Icc 1 N).filter Nat.Prime) = Nat.primesLE N := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.one_lt.le, h⟩, hp⟩

lemma lcm_le (N : ℕ) (hN : N ≠ 0) : Nat.lcmUpto N ≤ N ^ (Nat.primesLE N).card := by
  rw [Nat.lcmUpto_eq_prod_pow_log]
  exact Finset.prod_le_pow_card _ _ _ (fun p _ => Nat.pow_log_le_self p hN)

lemma key (N : ℕ) (hN : N ≠ 0) : 2 ^ N ≤ (N + 1) * N ^ (Nat.primesLE N).card :=
  (Chebyshev.two_pow_le_mul_lcmUpto N).trans (Nat.mul_le_mul_left _ (lcm_le N hN))

lemma grow (k : ℕ) (hk : 10 ≤ k) : 2 * k * (2 * k + 1) + 2 * k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

theorem main : ∃ K : ℕ, ∀ k ≥ K,
    (2 * k + 1) * 2 ^ k < ((Finset.Icc 1 (4 ^ k)).filter Nat.Prime).card := by
  refine ⟨10, fun k hk => ?_⟩
  rw [filter_eq]
  by_contra hcon
  push_neg at hcon
  have hN : (4 : ℕ) ^ k ≠ 0 := by positivity
  have h1 := key (4 ^ k) hN
  have h4 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  have h2 : 4 ^ k + 1 ≤ 2 ^ (2 * k + 1) := by
    rw [pow_succ, ← h4]
    have := Nat.one_le_pow k 4 (by norm_num)
    omega
  have h3 : (4 ^ k) ^ (Nat.primesLE (4 ^ k)).card ≤ 2 ^ (2 * k * ((2 * k + 1) * 2 ^ k)) := by
    calc (4 ^ k) ^ (Nat.primesLE (4 ^ k)).card
        = 2 ^ (2 * k * (Nat.primesLE (4 ^ k)).card) := by rw [pow_mul, ← h4]
      _ ≤ 2 ^ (2 * k * ((2 * k + 1) * 2 ^ k)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hcon)
  have h5 : 2 ^ (4 ^ k) ≤ 2 ^ (2 * k + 1 + 2 * k * ((2 * k + 1) * 2 ^ k)) := by
    rw [pow_add]
    exact h1.trans (Nat.mul_le_mul h2 h3)
  have h6 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h5
  have h7 := grow k hk
  have h8 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [h8] at h6
  have h9 := Nat.mul_le_mul_right (2 ^ k) h7
  have h10 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  nlinarith

end A8A355374

theorem OMA.solution : OMA.R_oeis_a355374_R1.H1 := A8A355374.main
