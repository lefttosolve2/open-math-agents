import OMAStatements.S_oeis_a347834
import Mathlib

/-!
Column 0 is B k = 2 * (k + k / 3) - 1, which runs injectively over the odd numbers not
congruent to 5 mod 8 (as k ≥ 1 varies), and A k (n + 1) = 4 * A k n + 1, which is 5 mod 8.
Strong induction on N: if N is not 5 mod 8 the pair is (k, 0); otherwise N = 4 * (N / 4) + 1
and the pair is obtained from the unique pair of N / 4 by shifting the column.
-/

open OMA.S_oeis_a347834 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347834.main := by
  have h3 : ∀ n : ℕ, ∃ t, 4 ^ n = 3 * t + 1 := by
    intro n
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨4 * t + 1, by rw [pow_succ, ht]; ring⟩
  have hrec : ∀ k n, A k (n + 1) = 4 * A k n + 1 := by
    intro k n
    obtain ⟨t, ht⟩ := h3 n
    simp only [A]
    generalize 2 * (k + k / 3) - 1 = b
    rw [pow_succ, ht]
    have e1 : ((3 * t + 1) * 4 - 1) / 3 = 4 * t + 1 := by omega
    have e2 : (3 * t + 1 - 1) / 3 = t := by omega
    rw [e1, e2]
    ring
  have hA0 : ∀ k, A k 0 = 2 * (k + k / 3) - 1 := by
    intro k
    simp [A]
  have hB : ∀ k, 1 ≤ k → (2 * (k + k / 3) - 1) % 8 ≠ 5 ∧ (2 * (k + k / 3) - 1) % 2 = 1 := by
    intro k hk
    omega
  have hBinj : ∀ k k', 1 ≤ k → 1 ≤ k' → 2 * (k + k / 3) - 1 = 2 * (k' + k' / 3) - 1 →
      k = k' := by
    intro k k' hk hk' h
    omega
  have hBsurj : ∀ m, m % 2 = 1 → m % 8 ≠ 5 → ∃ k, 1 ≤ k ∧ 2 * (k + k / 3) - 1 = m := by
    intro m h1 h2
    have h : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 7 := by omega
    rcases h with h | h | h
    · exact ⟨3 * (m / 8) + 1, by omega, by omega⟩
    · exact ⟨3 * (m / 8) + 2, by omega, by omega⟩
    · exact ⟨3 * (m / 8 + 1), by omega, by omega⟩
  have hodd : ∀ k n, 1 ≤ k → A k n % 2 = 1 := by
    intro k n hk
    induction n with
    | zero =>
      rw [hA0]
      exact (hB k hk).2
    | succ n ih =>
      rw [hrec]
      omega
  intro N
  refine Nat.strong_induction_on N ?_
  intro N ih hN
  have hN2 : N % 2 = 1 := Nat.odd_iff.mp hN
  by_cases h5 : N % 8 = 5
  · have hM2 : (N / 4) % 2 = 1 := by omega
    have hlt : N / 4 < N := by omega
    obtain ⟨⟨k, m⟩, ⟨hk, hkm⟩, huniq⟩ := ih (N / 4) hlt (Nat.odd_iff.mpr hM2)
    have e : A k m = N / 4 := hkm
    refine ⟨(k, m + 1), ⟨hk, ?_⟩, ?_⟩
    · show A k (m + 1) = N
      rw [hrec]
      omega
    · rintro ⟨k', n'⟩ ⟨hk', hA'⟩
      have e' : A k' n' = N := hA'
      cases n' with
      | zero =>
        rw [hA0] at e'
        have := (hB k' hk').1
        exfalso
        omega
      | succ m' =>
        rw [hrec] at e'
        have e2 : A k' m' = N / 4 := by omega
        have := huniq (k', m') ⟨hk', e2⟩
        rw [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        rfl
  · obtain ⟨k, hk, hkB⟩ := hBsurj N hN2 h5
    refine ⟨(k, 0), ⟨hk, ?_⟩, ?_⟩
    · show A k 0 = N
      rw [hA0]
      exact hkB
    · rintro ⟨k', n'⟩ ⟨hk', hA'⟩
      have e' : A k' n' = N := hA'
      cases n' with
      | zero =>
        rw [hA0] at e'
        rw [hBinj k' k hk' hk (e'.trans hkB.symm)]
      | succ m' =>
        have := hodd k' m' hk'
        rw [hrec] at e'
        exfalso
        omega
