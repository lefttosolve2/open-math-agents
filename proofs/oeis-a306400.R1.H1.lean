import OMAReductions.R_oeis_a306400_R1
-- Step oeis-a306400.R1.H1: hypothesis H1 of reduction oeis-a306400.R1
-- Credit: @muhuuh

/-!
A finite check. Below `708 ^ 2`, trial division by `2, …, 707` decides primality; the kernel
runs it for every `p = 6k + 5 ≤ 1000`, refuting composite `p` and checking a witness `q` from a
short list for each prime `p`.
-/

theorem OMA.a306400_certificate : ∀ k ∈ List.range 166,
    (∃ m ∈ List.range 708, 2 ≤ m ∧ m < 6 * k + 5 ∧ m ∣ 6 * k + 5) ∨
      ∃ q ∈ [7, 11, 5, 13, 29, 41, 23, 37, 19, 31, 53, 71, 59, 97, 157, 43, 79, 701],
        ∀ n ∈ [q, 6 * k + 5 + q ^ 2 - 1, 6 * k + 5 + q ^ 2 + 1],
          2 ≤ n ∧ ∀ m ∈ List.range 708, 2 ≤ m → m < n → ¬m ∣ n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a306400_R1.H1 := by
  have key : ∀ n, (2 ≤ n ∧ ∀ m ∈ List.range 708, 2 ≤ m → m < n → ¬m ∣ n) → n < 708 ^ 2 → n.Prime :=
    fun n ⟨h2, hn⟩ hl => Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm hle hd => hn m
      (List.mem_range.mpr (hle.trans_lt (Nat.sqrt_lt'.mpr hl))) hm (hle.trans_lt (Nat.sqrt_lt_self (by omega))) hd⟩
  intro p hp hprime h5
  obtain ⟨k, rfl⟩ : ∃ k, p = 6 * k + 5 := ⟨p / 6, by omega⟩
  rcases OMA.a306400_certificate k (List.mem_range.mpr (by omega)) with ⟨m, -, hm, hmp, hd⟩ | ⟨q, hq, hall⟩
  · rcases hprime.eq_one_or_self_of_dvd m hd with e | e <;> exact absurd e (by omega)
  · have hq : q ≤ 701 := by simp at hq; omega
    have hq2 : q ^ 2 ≤ 701 ^ 2 := Nat.pow_le_pow_left hq 2
    exact ⟨q, key _ (hall _ (by simp)) (by omega), key _ (hall _ (by simp)) (by omega),
      key _ (hall _ (by simp)) (by omega)⟩
