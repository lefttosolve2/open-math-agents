import OMAReductions.R_oeis_a106575_R1
-- Step oeis-a106575.R1.H1: hypothesis H1 of reduction oeis-a106575.R1
-- Credit: @muhuuh

/-!
A finite check. Below `302 ^ 2`, trial division by `2, …, 301` decides primality; for each
`1 ≤ m ≤ 150` the kernel finds primes `q, r` from a short list with `(2m)^2 - q` and
`r + (2m)^2` prime.
-/

theorem OMA.a106575_certificate : ∀ m ∈ List.range 151, 0 < m →
    (∃ q ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 73],
      ∀ n ∈ [q, (2 * m) ^ 2 - q], 2 ≤ n ∧ ∀ d ∈ List.range 302, 2 ≤ d → d < n → ¬d ∣ n) ∧
    ∃ q ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 73],
      ∀ n ∈ [q, q + (2 * m) ^ 2], 2 ≤ n ∧ ∀ d ∈ List.range 302, 2 ≤ d → d < n → ¬d ∣ n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a106575_R1.H1 := by
  have key : ∀ n, (2 ≤ n ∧ ∀ d ∈ List.range 302, 2 ≤ d → d < n → ¬d ∣ n) → n < 302 ^ 2 → n.Prime :=
    fun n ⟨h2, hn⟩ hl => Nat.prime_def_le_sqrt.mpr ⟨h2, fun d hd hle hdv => hn d
      (List.mem_range.mpr (hle.trans_lt (Nat.sqrt_lt'.mpr hl))) hd (hle.trans_lt (Nat.sqrt_lt_self (by omega))) hdv⟩
  intro m hm h0
  obtain ⟨⟨q, hq, h1⟩, r, hr, h2⟩ := OMA.a106575_certificate m (List.mem_range.mpr (by omega)) h0
  have hq : q ≤ 73 := by simp at hq; omega
  have hr : r ≤ 73 := by simp at hr; omega
  have hm2 : (2 * m) ^ 2 ≤ 300 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have a := h1 q (by simp)
  have b := h1 ((2 * m) ^ 2 - q) (by simp)
  have c := h2 r (by simp)
  have e := h2 (r + (2 * m) ^ 2) (by simp)
  exact ⟨⟨_, q, key _ b (by omega), key _ a (by omega), by omega⟩,
    ⟨_, r, key _ e (by omega), key _ c (by omega), rfl⟩⟩
