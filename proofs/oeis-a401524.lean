import OMAStatements.S_oeis_a401524

open OMA.S_oeis_a401524

private theorem valueBound (n : ℕ) : value n ≤ 2 := by
  unfold value
  split_ifs <;> omega

private theorem valDouble (n : ℕ) (hn : 0 < n) : v₂ (2 * n) = v₂ n + 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold v₂
  rw [padicValNat.mul (by decide) (by omega), padicValNat_self, Nat.add_comm]

private theorem valTriple (n : ℕ) (hn : 0 < n) : v₂ (3 * n) = v₂ n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold v₂
  rw [padicValNat.mul (by decide) (by omega), padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide),
    Nat.zero_add]

private theorem doubleValue (n : ℕ) (hn : 0 < n) : value (2 * n) = mexOne (value n) := by
  by_cases h1 : n = 1
  · subst n
    have hv : v₂ 2 = 1 := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact padicValNat_self
    norm_num [value, hv, mexOne]
  have hdouble : 2 * n ≠ 1 := by omega
  have hmod : 2 * n % 2 ≠ 1 := by omega
  have hpowers : 2 * n = 2 ^ v₂ (2 * n) ↔ n = 2 ^ v₂ n := by
    rw [valDouble n hn, pow_succ]
    omega
  by_cases hodd : n % 2 = 1
  · have hv : v₂ n = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have hpow : n ≠ 2 ^ v₂ n := by simpa [hv] using h1
    have hpow' : 2 * n ≠ 2 ^ v₂ (2 * n) := mt hpowers.mp hpow
    simp only [value, if_neg h1, if_neg hdouble, if_neg hmod, if_pos hodd,
      valDouble n hn, hv, mexOne]
    split_ifs <;> omega
  · by_cases hpow : n = 2 ^ v₂ n
    · have hpow' := hpowers.mpr hpow
      simp only [value, if_neg h1, if_neg hdouble, if_neg hmod, if_neg hodd,
        if_pos hpow, valDouble n hn, mexOne]
      split_ifs <;> omega
    · have hpow' : 2 * n ≠ 2 ^ v₂ (2 * n) := mt hpowers.mp hpow
      simp only [value, if_neg h1, if_neg hdouble, if_neg hmod, if_neg hodd,
        if_neg hpow, valDouble n hn, mexOne]
      split_ifs <;> omega

private theorem oddValue (n : ℕ) (hn : 1 < n) (hodd : Odd n) :
    value n = mexTwo (value (3 * n + 1)) (value ((3 * n + 1) / 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := (3 * n + 1) / 2
  have hnmod : n % 2 = 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hm : 1 < m := by dsimp [m]; omega
  have htarget : 3 * n + 1 = 2 * m := by dsimp [m]; omega
  have hvTarget : 2 * (m + 1) = 3 * (n + 1) := by omega
  have hv := congrArg v₂ hvTarget
  rw [valDouble (m + 1) (by omega), valTriple (n + 1) (by omega)] at hv
  have hmOdd : m % 2 = 1 ↔ v₂ (m + 1) ≠ 0 := by
    unfold v₂
    rw [← dvd_iff_padicValNat_ne_zero (show m + 1 ≠ 0 by omega)]
    omega
  have hiff : value m = 2 ↔ v₂ (n + 1) % 2 = 0 := by
    by_cases hmo : m % 2 = 1
    · simp only [value, show m ≠ 1 by omega, hmo, if_false, if_true]
      omega
    · have hz : v₂ (m + 1) = 0 := by
        by_contra hmne
        exact hmo (hmOdd.mpr hmne)
      simp only [value, show m ≠ 1 by omega, hmo, if_false]
      split_ifs <;> omega
  rw [htarget, doubleValue m (by omega), show 2 * m / 2 = m by omega]
  change value n = mexTwo (mexOne (value m)) (value m)
  conv_lhs => simp [value, show n ≠ 1 by omega, hnmod]
  have hbound := valueBound m
  have hnval : v₂ (n + 1) % 2 ≤ 1 := by omega
  change 1 + v₂ (n + 1) % 2 = mexTwo (mexOne (value m)) (value m)
  interval_cases h : value m <;> simp [mexOne, mexTwo] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a401524.main := by
  refine ⟨by decide, doubleValue, oddValue, ?_⟩
  intro n
  let f : (Fin n → Fin 3) → (Fin n → ℕ) := fun a i => a i
  refine ((Set.toFinite (Set.univ : Set (Fin n → Fin 3))).image f).subset ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨fun i => ⟨value (s + 1 + i), by have := valueBound (s + 1 + i); omega⟩, by simp, rfl⟩
