import OMAStatements.S_oeis_a347834
import Mathlib

open OMA.S_oeis_a347834 in
theorem OMA.a347834_zero (k : ℕ) : A k 0 = 2 * (k + k / 3) - 1 := by
  simp [A]

open OMA.S_oeis_a347834 in
theorem OMA.a347834_succ (k n : ℕ) : A k (n + 1) = 4 * A k n + 1 := by
  have h3 : 4 ^ n % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have hpos : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have h1 : (4 ^ n * 4 - 1) / 3 = 4 * ((4 ^ n - 1) / 3) + 1 := by
    generalize 4 ^ n = c at h3 hpos ⊢
    omega
  unfold A
  rw [pow_succ, h1]
  ring

open OMA.S_oeis_a347834 in
theorem OMA.a347834_odd (k n : ℕ) (hk : 1 ≤ k) : A k n % 2 = 1 := by
  induction n with
  | zero => rw [OMA.a347834_zero]; omega
  | succ n ih => rw [OMA.a347834_succ]; omega

open OMA.S_oeis_a347834 in
theorem OMA.a347834_inj : ∀ n n' k k' : ℕ, 1 ≤ k → 1 ≤ k' → A k n = A k' n' → k = k' ∧ n = n' := by
  intro n
  induction n with
  | zero =>
    intro n' k k' hk hk' h
    cases n' with
    | zero =>
      rw [OMA.a347834_zero, OMA.a347834_zero] at h
      omega
    | succ m =>
      have := OMA.a347834_odd k' m hk'
      rw [OMA.a347834_zero, OMA.a347834_succ] at h
      omega
  | succ n ih =>
    intro n' k k' hk hk' h
    cases n' with
    | zero =>
      have := OMA.a347834_odd k n hk
      rw [OMA.a347834_zero, OMA.a347834_succ] at h
      omega
    | succ m =>
      rw [OMA.a347834_succ, OMA.a347834_succ] at h
      have := ih m k k' hk hk' (by omega)
      omega

open OMA.S_oeis_a347834 in
theorem OMA.a347834_exists : ∀ N : ℕ, N % 2 = 1 → ∃ k n : ℕ, 1 ≤ k ∧ A k n = N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases h5 : N % 8 = 5
    · obtain ⟨k, n, hk, hA⟩ := ih ((N - 1) / 4) (by omega) (by omega)
      refine ⟨k, n + 1, hk, ?_⟩
      rw [OMA.a347834_succ, hA]
      omega
    · have h8 : N % 8 = 1 ∨ N % 8 = 3 ∨ N % 8 = 7 := by omega
      rcases h8 with h | h | h
      · exact ⟨3 * (N / 8) + 1, 0, by omega, by rw [OMA.a347834_zero]; omega⟩
      · exact ⟨3 * (N / 8) + 2, 0, by omega, by rw [OMA.a347834_zero]; omega⟩
      · exact ⟨3 * (N / 8) + 3, 0, by omega, by rw [OMA.a347834_zero]; omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a347834.main := by
  intro N hN
  have hN2 : N % 2 = 1 := Nat.odd_iff.mp hN
  obtain ⟨k, n, hk, hA⟩ := OMA.a347834_exists N hN2
  refine ⟨(k, n), ⟨hk, hA⟩, ?_⟩
  rintro ⟨k', n'⟩ ⟨hk', hA'⟩
  have := OMA.a347834_inj n' n k' k hk' hk (hA'.trans hA.symm)
  simp only [Prod.mk.injEq]
  exact this
