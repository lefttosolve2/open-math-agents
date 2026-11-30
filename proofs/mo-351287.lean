import OMAStatements.S_mo_351287

private theorem minimalIndex (n m : ℕ) (hd : n ∣ Nat.fib m)
    (hmin : ∀ k : Fin m, 0 < k.val → k.val ∣ m → ¬ n ∣ Nat.fib k.val) :
    ∀ k : ℕ, 0 < k → k < m → ¬ n ∣ Nat.fib k := by
  intro k hk hkm h
  let d := Nat.gcd k m
  have hd₀ : 0 < d := Nat.gcd_pos_of_pos_left m hk
  have hdk : d ≤ k := Nat.gcd_le_left m hk
  exact hmin ⟨d, hdk.trans_lt hkm⟩ hd₀ (Nat.gcd_dvd_right k m) (by
    change n ∣ Nat.fib (Nat.gcd k m)
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd h hd)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkedBound :
    ∀ n : Fin 151, 0 < n.val →
      ∃ k : Fin (2 * n.val + 1), 0 < k.val ∧ n.val ∣ Nat.fastFib k.val := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_351287.main := by
  constructor
  · intro n hn hn₁₅₀
    obtain ⟨k, hk, hd⟩ := checkedBound ⟨n, by omega⟩ hn
    exact ⟨k.val, hk, Nat.le_of_lt_succ k.isLt, Nat.fastFib_eq k.val ▸ hd⟩
  · intro j hj
    refine ⟨?_, ?_⟩
    · rw [← Nat.fastFib_eq]
      interval_cases j <;> decide
    · apply minimalIndex
      · rw [← Nat.fastFib_eq]
        interval_cases j <;> decide
      · simp only [Nat.fib_eq_fastFib]
        interval_cases j <;> decide +kernel
