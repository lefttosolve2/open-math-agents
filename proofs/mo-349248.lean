import OMAStatements.S_mo_349248

private def progressionSum (n d m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => progressionSum n d m k + (n + k * d) ^ m

private theorem progressionSum_eq (n d m k : ℕ) :
    progressionSum n d m k = ∑ q ∈ Finset.range k, (n + q * d) ^ m := by
  induction k with
  | zero => simp [progressionSum]
  | succ k ih => rw [progressionSum, Finset.sum_range_succ, ih]

-- Binary search over the candidate bases in [start, start + 2^bits).
private def containsPower (m target : ℕ) : ℕ → ℕ → Bool
  | 0, start => start ^ m == target
  | bits + 1, start =>
    let middle := start + 2 ^ bits
    if target < middle ^ m then
      containsPower m target bits start
    else
      containsPower m target bits middle

private theorem containsPower_self (m : ℕ) (hm : m ≠ 0) (a bits start : ℕ)
    (hlo : start ≤ a) (hhi : a < start + 2 ^ bits) :
    containsPower m (a ^ m) bits start = true := by
  induction bits generalizing start with
  | zero =>
    have : a = start := Nat.le_antisymm (by simpa using hhi) hlo
    simp [containsPower, this]
  | succ bits ih =>
    simp only [containsPower]
    split
    · rename_i h
      apply ih start hlo
      by_contra! hge
      exact (not_lt_of_ge (Nat.pow_le_pow_left hge m)) h
    · rename_i h
      apply ih
      · by_contra! hlt
        exact h (Nat.pow_lt_pow_left hlt hm)
      · rw [pow_succ] at hhi
        omega

private def checkedRow (n : ℕ) : Bool :=
  (List.range 7).all fun m =>
    (List.range 20).all fun d =>
      (List.range 10).all fun u =>
        !(containsPower (m + 4) (progressionSum n (d + 1) (m + 4) (u + 2)) 7 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkedRows (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 60) :
    checkedRow n = true := by
  interval_cases n <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_349248.main := by
  intro n hn u hu d hd a ha m hm
  simp only [Finset.mem_Icc] at hn hu hd ha hm
  have hcheck := checkedRows n hn.1 hn.2
  simp only [checkedRow, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hcheck
  have h := hcheck (m - 4) (by omega) (d - 1) (by omega) (u - 1) (by omega)
  have hm' : m - 4 + 4 = m := by omega
  have hd' : d - 1 + 1 = d := by omega
  have hu' : u - 1 + 2 = u + 1 := by omega
  rw [hm', hd', hu', progressionSum_eq] at h
  intro heq
  rw [heq, containsPower_self m (by omega) a 7 0 (by omega)
    (by norm_num; omega)] at h
  contradiction
