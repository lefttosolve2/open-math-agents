import OMAStatements.S_oeis_a226617

namespace A9c

def F (n r : ℕ) (T : ℤ) (i : ℕ) : ℤ :=
  if i < n then (2:ℤ) ^ (n - i) * T * ((3:ℤ) ^ i - (2:ℤ) ^ i) + 1 else (2:ℤ) ^ (n + r - i)

lemma F_lt (n r : ℕ) (T : ℤ) (i : ℕ) (h : i < n) :
    F n r T i = (2:ℤ) ^ (n - i) * T * ((3:ℤ) ^ i - (2:ℤ) ^ i) + 1 := by
  unfold F
  rw [if_pos h]

lemma F_ge (n r : ℕ) (T : ℤ) (i : ℕ) (h : n ≤ i) :
    F n r T i = (2:ℤ) ^ (n + r - i) := by
  unfold F
  rw [if_neg (Nat.not_lt.mpr h)]

lemma F_odd (n r : ℕ) (T : ℤ) (i : ℕ) (h : i < n) : Odd (F n r T i) := by
  obtain ⟨j, hj⟩ : ∃ j, n - i = j + 1 := ⟨n - i - 1, by omega⟩
  rw [F_lt n r T i h, hj]
  exact ⟨(2:ℤ) ^ j * T * ((3:ℤ) ^ i - (2:ℤ) ^ i), by ring⟩

lemma F_not_odd (n r : ℕ) (T : ℤ) (i : ℕ) (h : n ≤ i) (hL : i < n + r) :
    ¬ Odd (F n r T i) := by
  obtain ⟨j, hj⟩ : ∃ j, n + r - i = j + 1 := ⟨n + r - i - 1, by omega⟩
  intro ho
  rw [F_ge n r T i h, hj, pow_succ] at ho
  obtain ⟨m, hm⟩ := ho
  omega

lemma step_lt (n r k : ℕ) (T D : ℤ) (hD : D + (2:ℤ) ^ n = (3:ℤ) ^ n)
    (hT : D * T + 1 = (2:ℤ) ^ r) (hk : (k:ℤ) + 1 = (2:ℤ) ^ n * T) (i : ℕ) (hi : i < n) :
    F n r T (i + 1) = OMA.S_oeis_a226617.step k (F n r T i) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = i + j + 1 := ⟨n - i - 1, by omega⟩
  unfold OMA.S_oeis_a226617.step
  rw [if_pos (F_odd (i + j + 1) r T i hi)]
  rw [F_lt (i + j + 1) r T i hi]
  have e : i + j + 1 - i = j + 1 := by omega
  rw [e]
  have h2 : 3 * ((2:ℤ) ^ (j + 1) * T * ((3:ℤ) ^ i - (2:ℤ) ^ i) + 1) + (k:ℤ)
      = 2 * ((2:ℤ) ^ j * T * ((3:ℤ) ^ (i + 1) - (2:ℤ) ^ (i + 1)) + 1) := by
    linear_combination hk
  rw [h2, Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [F_ge (i + 0 + 1) r T (i + 1) (by omega)]
    have e2 : i + 0 + 1 + r - (i + 1) = r := by omega
    rw [e2]
    linear_combination T * hD - hT
  · rw [F_lt (i + j + 1) r T (i + 1) (by omega)]
    have e2 : i + j + 1 - (i + 1) = j := by omega
    rw [e2]

lemma step_ge (n r k : ℕ) (T : ℤ) (i : ℕ) (hi : n ≤ i) (hL : i < n + r) :
    F n r T (i + 1) = OMA.S_oeis_a226617.step k (F n r T i) := by
  obtain ⟨j, hj⟩ : ∃ j, n + r - i = j + 1 := ⟨n + r - i - 1, by omega⟩
  unfold OMA.S_oeis_a226617.step
  rw [if_neg (F_not_odd n r T i hi hL)]
  rw [F_ge n r T i hi, F_ge n r T (i + 1) (by omega)]
  have e2 : n + r - (i + 1) = j := by omega
  rw [hj, e2, pow_succ', Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)]

lemma F_pos (n r : ℕ) (T : ℤ) (hT : 0 < T) (i : ℕ) : 0 < F n r T i := by
  rcases Nat.lt_or_ge i n with h | h
  · rw [F_lt n r T i h]
    have h32 : (2:ℤ) ^ i ≤ (3:ℤ) ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
    have h0 : 0 ≤ (2:ℤ) ^ (n - i) * T * ((3:ℤ) ^ i - (2:ℤ) ^ i) :=
      mul_nonneg (mul_nonneg (by positivity) hT.le) (by linarith)
    linarith
  · rw [F_ge n r T i h]
    positivity

lemma F_gt (n r : ℕ) (T : ℤ) (hT : 0 < T) (i : ℕ) (h0 : 0 < i) (hL : i < n + r) :
    1 < F n r T i := by
  rcases Nat.lt_or_ge i n with h | h
  · rw [F_lt n r T i h]
    have h32 : (2:ℤ) ^ i < (3:ℤ) ^ i :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have hp : 0 < (2:ℤ) ^ (n - i) * T * ((3:ℤ) ^ i - (2:ℤ) ^ i) :=
      mul_pos (mul_pos (by positivity) hT) (by linarith)
    linarith
  · obtain ⟨j, hj⟩ : ∃ j, n + r - i = j + 1 := ⟨n + r - i - 1, by omega⟩
    rw [F_ge n r T i h, hj, pow_succ]
    have hp : 0 < (2:ℤ) ^ j := by positivity
    omega

lemma key (n r k T D : ℕ) (hn : 0 < n) (hr : 0 < r) (hT0 : 0 < T)
    (hD : D + 2 ^ n = 3 ^ n) (hT : D * T + 1 = 2 ^ r) (hk : k + 1 = 2 ^ n * T) :
    OMA.S_oeis_a226617.qualifies n k := by
  have hDz : (D:ℤ) + (2:ℤ) ^ n = (3:ℤ) ^ n := by exact_mod_cast hD
  have hTz : (D:ℤ) * (T:ℤ) + 1 = (2:ℤ) ^ r := by exact_mod_cast hT
  have hkz : (k:ℤ) + 1 = (2:ℤ) ^ n * (T:ℤ) := by exact_mod_cast hk
  have hTp : (0:ℤ) < (T:ℤ) := by exact_mod_cast hT0
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk2 : k + 1 = 2 * (2 ^ m * T) := by
    rw [hk, hm, pow_succ]
    ring
  have hX : 0 < 2 ^ m * T := Nat.mul_pos (by positivity) hT0
  unfold OMA.S_oeis_a226617.qualifies
  refine ⟨by omega, Nat.odd_iff.mpr (by omega), n + r, F n r (T:ℤ), by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [F_lt n r (T:ℤ) 0 hn]
    simp
  · rw [F_ge n r (T:ℤ) (n + r) (by omega)]
    simp
  · intro i hi
    refine ⟨F_pos n r (T:ℤ) hTp i, ?_⟩
    rcases Nat.lt_or_ge i n with h | h
    · exact step_lt n r k (T:ℤ) (D:ℤ) hDz hTz hkz i h
    · exact step_ge n r k (T:ℤ) i h hi
  · intro i h0 hi
    exact F_gt n r (T:ℤ) hTp i h0 hi
  · have hfil : (Finset.range (n + r)).filter (fun i => Odd (F n r (T:ℤ) i))
        = Finset.range n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, ho⟩
        by_contra hc
        exact F_not_odd n r (T:ℤ) i (by omega) hi ho
      · intro hi
        exact ⟨by omega, F_odd n r (T:ℤ) i hi⟩
    rw [hfil, Finset.card_range]
  · intro d hd hall
    have h1 : d ∣ F n r (T:ℤ) 0 := hall 0 (by omega)
    have hF0 : F n r (T:ℤ) 0 = 1 := by
      rw [F_lt n r (T:ℤ) 0 hn]
      simp
    rw [hF0] at h1
    have := Int.le_of_dvd (by norm_num) h1
    omega

lemma exists_qual (n : ℕ) (hn : 0 < n) : ∃ k, OMA.S_oeis_a226617.qualifies n k := by
  have hlt : 2 ^ n < 3 ^ n := Nat.pow_lt_pow_left (by norm_num) (by omega)
  obtain ⟨D, hD⟩ : ∃ D, D + 2 ^ n = 3 ^ n := ⟨3 ^ n - 2 ^ n, Nat.sub_add_cancel hlt.le⟩
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hDodd : Odd D := by
    obtain ⟨c, hc⟩ : Odd (3 ^ n) := Odd.pow (by decide)
    have h2 : 2 ^ n = 2 * 2 ^ m := by
      rw [hm, pow_succ]
      ring
    rw [hc, h2] at hD
    exact Nat.odd_iff.mpr (by omega)
  have hDpos : 0 < D := hDodd.pos
  have hr : 0 < Nat.totient D := Nat.totient_pos.mpr hDpos
  have hmod : 2 ^ Nat.totient D ≡ 1 [MOD D] :=
    Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hDodd)
  have h1 : 1 ≤ 2 ^ Nat.totient D := Nat.one_le_two_pow
  obtain ⟨T, hT⟩ : D ∣ 2 ^ Nat.totient D - 1 := (Nat.modEq_iff_dvd' h1).mp hmod.symm
  have h2r : 1 < 2 ^ Nat.totient D := Nat.one_lt_two_pow (by omega)
  have hT1 : D * T + 1 = 2 ^ Nat.totient D := by omega
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, Nat.mul_zero] at hT1
      omega
    · exact h
  have hX : 0 < 2 ^ n * T := Nat.mul_pos (by positivity) hT0
  exact ⟨2 ^ n * T - 1, key n (Nat.totient D) (2 ^ n * T - 1) T D hn hr hT0 hD hT1
    (Nat.sub_add_cancel hX)⟩

end A9c

theorem OMA.solution : type_of% @OMA.S_oeis_a226617.main := by
  intro n hn
  have h : ∃ k, OMA.S_oeis_a226617.qualifies n k := A9c.exists_qual n hn
  unfold OMA.S_oeis_a226617.sequence
  rw [dif_pos h]
  exact (Nat.find_spec h).1
