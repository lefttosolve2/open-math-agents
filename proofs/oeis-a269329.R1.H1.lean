import OMAReductions.R_oeis_a269329_R1
-- Step oeis-a269329.R1.H1: hypothesis H1 of reduction oeis-a269329.R1
-- Credit: @muhuuh

/-!
A finite check. Below `18 ^ 2`, trial division by `2, …, 17` decides primality; for each
`6 < n ≤ 300` the kernel finds a prime `p` with `n - p` (even `n`) or `n - 2p` (odd `n`) a
different prime.
-/

theorem OMA.a269329_certificate : ∀ n ∈ List.range 301, 6 < n →
    (n % 2 = 0 → ∃ p ∈ List.range 301, p < n ∧ p ≠ n - p ∧
      ∀ x ∈ [p, n - p], 2 ≤ x ∧ ∀ d ∈ List.range 18, 2 ≤ d → d < x → ¬d ∣ x) ∧
    (n % 2 = 1 → ∃ p ∈ List.range 301, 2 * p < n ∧ p ≠ n - 2 * p ∧
      ∀ x ∈ [p, n - 2 * p], 2 ≤ x ∧ ∀ d ∈ List.range 18, 2 ≤ d → d < x → ¬d ∣ x) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a269329_R1.H1 := by
  have key : ∀ x, (2 ≤ x ∧ ∀ d ∈ List.range 18, 2 ≤ d → d < x → ¬d ∣ x) → x < 18 ^ 2 → x.Prime :=
    fun x ⟨h2, hx⟩ hl => Nat.prime_def_le_sqrt.mpr ⟨h2, fun d hd hle hdv => hx d
      (List.mem_range.mpr (hle.trans_lt (Nat.sqrt_lt'.mpr hl))) hd (hle.trans_lt (Nat.sqrt_lt_self (by omega))) hdv⟩
  intro n hn h6
  obtain ⟨h1, h2⟩ := OMA.a269329_certificate n (List.mem_range.mpr (by omega)) h6
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · obtain ⟨p, -, hp, hne, hT⟩ := h1 (Nat.even_iff.mp he)
    exact ⟨p, n - p, key _ (hT _ (by simp)) (by omega), key _ (hT _ (by simp)) (by omega), hne, by omega⟩
  · obtain ⟨p, -, hp, hne, hT⟩ := h2 (Nat.odd_iff.mp ho)
    exact ⟨p, n - 2 * p, key _ (hT _ (by simp)) (by omega), key _ (hT _ (by simp)) (by omega), hne,
      by omega⟩
