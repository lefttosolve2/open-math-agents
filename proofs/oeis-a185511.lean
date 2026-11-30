import OMAStatements.S_oeis_a185511

/-!
A185511: if every row of the natural number array A000027 contains infinitely many primes
(the conjecture of A185510), then A185511 read by antidiagonals is a permutation of the
positive integers.

Proof: `T` is a bijection from pairs of positive integers onto the positive integers (every
`x` lies in exactly one cell, `T_exists` and `T_unique`), so every prime lies in exactly one
row and the sets `S n` partition the positive integers. The hypothesis makes every `S n`
infinite (`k ↦ count Prime (T n k) + 1` maps the infinitely many good columns `k` injectively
into `S n`), so `Nat.nth` enumerates each `S n` bijectively, and the antidiagonal reading is
a bijection.
-/

namespace OMA.P_oeis_a185511

open OMA.S_oeis_a185511

lemma two_T (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    2 * T n k = 2 * n + (n + k - 2) * (n + k - 2 + 1) := by
  unfold T
  have e : n + k - 1 = n + k - 2 + 1 := by omega
  rw [e, mul_comm (n + k - 2 + 1)]
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self (n + k - 2)
  rw [hr]
  omega

lemma T_exists : ∀ x : ℕ, 1 ≤ x → ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ T n k = x := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => exact ⟨1, 1, le_refl _, le_refl _, by decide⟩
  | succ x hx ih =>
    obtain ⟨n, k, hn, hk, hT⟩ := ih
    rcases Nat.lt_or_ge 1 k with h | h
    · refine ⟨n + 1, k - 1, by omega, by omega, ?_⟩
      have e1 : n + 1 + (k - 1) - 1 = n + k - 1 := by omega
      have e2 : n + 1 + (k - 1) - 2 = n + k - 2 := by omega
      unfold T at hT ⊢
      rw [e1, e2]
      generalize (n + k - 1) * (n + k - 2) = P at hT ⊢
      omega
    · have hk1 : k = 1 := by omega
      subst hk1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨1, m + 2, le_refl _, by omega, ?_⟩
      have h2 := two_T (m + 1) 1 hn (le_refl _)
      have h3 := two_T 1 (m + 2) (le_refl _) (by omega)
      have e1 : m + 1 + 1 - 2 = m := by omega
      have e2 : 1 + (m + 2) - 2 = m + 1 := by omega
      rw [e1] at h2
      rw [e2] at h3
      have : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [this] at h3
      generalize m * (m + 1) = P at h2 h3
      omega

lemma T_unique (n k n' k' : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hn' : 1 ≤ n') (hk' : 1 ≤ k')
    (h : T n k = T n' k') : n = n' ∧ k = k' := by
  have h1 := two_T n k hn hk
  have h2 := two_T n' k' hn' hk'
  obtain ⟨d, hd⟩ : ∃ d, d = n + k - 2 := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', d' = n' + k' - 2 := ⟨_, rfl⟩
  rw [← hd] at h1
  rw [← hd'] at h2
  have hnd : n ≤ d + 1 := by omega
  have hnd' : n' ≤ d' + 1 := by omega
  have hdd : d = d' := by
    rcases Nat.lt_trichotomy d d' with c | c | c
    · exfalso
      have m1 : (d + 1) * (d + 1 + 1) ≤ d' * (d' + 1) := Nat.mul_le_mul c (by omega)
      nlinarith
    · exact c
    · exfalso
      have m1 : (d' + 1) * (d' + 1 + 1) ≤ d * (d + 1) := Nat.mul_le_mul c (by omega)
      nlinarith
  subst hdd
  constructor <;> omega

end OMA.P_oeis_a185511

open OMA.S_oeis_a185511 OMA.P_oeis_a185511

theorem OMA.solution : type_of% @OMA.S_oeis_a185511.main := by
  classical
  intro H a ha
  have hS : ∀ n, 1 ≤ n → (S n).Infinite := by
    intro n hn
    refine Set.infinite_of_injOn_mapsTo (f := fun k => Nat.count Nat.Prime (T n k) + 1)
      ?_ ?_ (H n hn)
    · intro k hk k' hk' h
      have h' : Nat.count Nat.Prime (T n k) = Nat.count Nat.Prime (T n k') := by simpa using h
      have hTT := Nat.count_injective hk.2 hk'.2 h'
      exact (T_unique n k n k' hn hk.1 hn hk'.1 hTT).2
    · intro k hk
      have hp : (T n k).Prime := hk.2
      show 1 ≤ Nat.count Nat.Prime (T n k) + 1 ∧
        InRow n (prime (Nat.count Nat.Prime (T n k) + 1))
      refine ⟨by omega, k, hk.1, ?_⟩
      show T n k = Nat.nth Nat.Prime (Nat.count Nat.Prime (T n k) + 1 - 1)
      rw [Nat.add_sub_cancel]
      exact (Nat.nth_count hp).symm
  have hU : ∀ n k, 1 ≤ n → U n k ∈ S n := fun n k hn =>
    Nat.nth_mem_of_infinite (hS n hn) (k - 1)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨n, k, hn, hk, rfl⟩ := T_exists i hi
    rw [ha n k hn hk]
    exact (hU n k hn).1
  · intro i hi i' hi' h
    obtain ⟨n, k, hn, hk, rfl⟩ := T_exists i hi
    obtain ⟨n', k', hn', hk', rfl⟩ := T_exists i' hi'
    rw [ha n k hn hk, ha n' k' hn' hk'] at h
    have m1 := (hU n k hn).2
    have m2 := (hU n' k' hn').2
    rw [h] at m1
    obtain ⟨k1, hk1, e1⟩ := m1
    obtain ⟨k2, hk2, e2⟩ := m2
    have hnn := (T_unique n k1 n' k2 hn hk1 hn' hk2 (e1.trans e2.symm)).1
    subst hnn
    have hkk' := Nat.nth_injective (p := fun m => m ∈ S n) (hS n hn) h
    have hkk : k = k' := by omega
    rw [hkk]
  · intro m hm
    have h2 : 2 ≤ prime m := (Nat.prime_nth_prime (m - 1)).two_le
    obtain ⟨n, k0, hn, hk0, e⟩ := T_exists (prime m) (by omega)
    have hmS : m ∈ S n := ⟨hm, k0, hk0, e⟩
    refine ⟨T n (Nat.count (fun x => x ∈ S n) m + 1), ?_, ?_⟩
    · show 1 ≤ T n _
      unfold T
      omega
    · rw [ha n (Nat.count (fun x => x ∈ S n) m + 1) hn (by omega)]
      simp only [U, Nat.add_sub_cancel]
      exact Nat.nth_count hmS
