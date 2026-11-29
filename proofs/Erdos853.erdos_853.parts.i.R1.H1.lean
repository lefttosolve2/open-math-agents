import OMAReductions.R_Erdos853_erdos_853_parts_i_R1
import Mathlib

namespace OMA.Aux_Erdos853_erdos_853_parts_i_R1_H1

/-- Consecutive primes `p` and `p + 2k` give a prime gap equal to `2k` at index `count Prime p`. -/
lemma gap_of_consecutive {p k : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hq : (p + 2 * k).Prime)
    (hno : ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime) :
    primeGap (Nat.count Nat.Prime p) = 2 * k := by
  have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have h2 : Nat.nth Nat.Prime (Nat.count Nat.Prime (p + 2 * k)) = p + 2 * k := Nat.nth_count hq
  have h3 : Nat.count Nat.Prime p < Nat.count Nat.Prime (p + 2 * k) :=
    Nat.count_strict_mono hp (by omega)
  have h4 : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤ p + 2 * k := by
    rw [← h2]
    exact Nat.nth_monotone Nat.infinite_setOf_prime h3
  have h5 : p < Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := by
    have := Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self (Nat.count Nat.Prime p))
    rw [h1] at this
    exact this
  have h6 : (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)).Prime := Nat.prime_nth_prime _
  have h7 : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = p + 2 * k := by
    by_contra hne
    exact hno _ h5 (lt_of_le_of_ne h4 hne) h6
  unfold primeGap
  rw [h7, h1]
  omega

/-- Every even gap below `2M` is realised at an index bounded by one `N`. -/
lemma exists_bound (h : ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime) (M : ℕ) :
    ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → k < M → ∃ n ≤ N, primeGap n = 2 * k := by
  induction M with
  | zero => exact ⟨0, fun k _ hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ M ih =>
    obtain ⟨N, hN⟩ := ih
    rcases Nat.eq_zero_or_pos M with hM | hM
    · exact ⟨0, fun k hk1 hk2 => by omega⟩
    · obtain ⟨p, hp, hq, hno⟩ := h M hM
      refine ⟨max N (Nat.count Nat.Prime p), fun k hk1 hk2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk2 with hlt | heq
      · obtain ⟨n, hn, hg⟩ := hN k hk1 hlt
        exact ⟨n, le_trans hn (le_max_left _ _), hg⟩
      · subst heq
        exact ⟨_, le_max_right _ _, gap_of_consecutive hk1 hp hq hno⟩

/-- The set defining `r x` is never empty: gaps up to index `x` are bounded. -/
lemma nonempty_set (x : ℕ) :
    {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ (∃ n ≤ x, primeGap n = t)}.Nonempty := by
  refine ⟨2 * (Nat.nth Nat.Prime (x + 1) + 1), by omega, by omega, ?_⟩
  rintro ⟨n, hn, hg⟩
  have h1 : primeGap n ≤ Nat.nth Nat.Prime (n + 1) := Nat.sub_le _ _
  have h2 : Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime (x + 1) :=
    Nat.nth_monotone Nat.infinite_setOf_prime (by omega)
  omega

end OMA.Aux_Erdos853_erdos_853_parts_i_R1_H1

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1.H1 := by
  intro h
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := OMA.Aux_Erdos853_erdos_853_parts_i_R1_H1.exists_bound h M
  refine ⟨N, fun x hx => ?_⟩
  have hmem : Erdos853.r x ∈ {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ (∃ n ≤ x, primeGap n = t)} :=
    Nat.sInf_mem (OMA.Aux_Erdos853_erdos_853_parts_i_R1_H1.nonempty_set x)
  obtain ⟨hpos, heven, hno⟩ := hmem
  by_contra hlt
  apply hno
  obtain ⟨n, hn, hg⟩ := hN (Erdos853.r x / 2) (by omega) (by omega)
  exact ⟨n, le_trans hn hx, by omega⟩
