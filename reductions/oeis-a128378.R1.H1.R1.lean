import OMAReductions.R_oeis_a128378_R1

-- Reduction oeis-a128378.R1.H1.R1 of step oeis-a128378.R1.H1
-- Credit: @para1lel
-- Generalize the parent reduction’s truncated coefficient calculation and
-- check all subcritical partial-sum depths through index 96.

namespace OMA.R_oeis_a128378_R1_H1_R1

open PowerSeries OMA.S_oeis_a128378

private theorem coeff_mul_one_sub_pow {F : PowerSeries ℤ} {k m : ℕ} (hkm : k < m) (r : ℕ) :
    coeff k (F * ((1 : PowerSeries ℤ) - X ^ m) ^ r) = coeff k F := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, map_sub, coeff_mul_X_pow',
      if_neg (by omega), sub_zero, ih]

private theorem tau_coeff {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    tau n = coeff (n - 1) (∏ i ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) - X ^ i) ^ 24) := by
  rw [tau]
  nth_rw 1 [show n = n - 1 + 1 by omega]
  rw [coeff_succ_X_mul]
  obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
  clear hN
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih, Nat.add_succ, Finset.prod_Icc_succ_top (by omega),
      coeff_mul_one_sub_pow (by omega) 24]

private def subShift (m : ℕ) (v : List ℤ) : List ℤ :=
  List.zipWith (· - ·) v (List.replicate m 0 ++ v)

private theorem subShift_length (m : ℕ) (v : List ℤ) : (subShift m v).length = v.length := by
  simp [subShift]

private theorem subShift_spec (m : ℕ) {v : List ℤ} {F : PowerSeries ℤ}
    (hv : ∀ i < v.length, v[i]? = some (coeff i F)) :
    ∀ i < v.length, (subShift m v)[i]? = some (coeff i (F * ((1 : PowerSeries ℤ) - X ^ m))) := by
  intro i hi
  have hget : v[i] = coeff i F := by simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using hv i hi
  rw [subShift, List.getElem?_eq_getElem (by simp [hi]), List.getElem_zipWith,
    mul_sub, mul_one, map_sub, coeff_mul_X_pow', hget]
  congr 2
  by_cases hm : m ≤ i
  · rw [if_pos hm, List.getElem_append_right (by simp [hm])]
    simp only [List.length_replicate]
    have hij : i - m < v.length := by omega
    simpa only [List.getElem?_eq_getElem hij, Option.some.injEq] using hv (i - m) hij
  · rw [if_neg hm, List.getElem_append_left (by simp; omega)]
    simp

private def shiftPower (m : ℕ) : ℕ → List ℤ → List ℤ
  | 0, v => v
  | r + 1, v => subShift m (shiftPower m r v)

private theorem shiftPower_length (m r : ℕ) (v : List ℤ) : (shiftPower m r v).length = v.length := by
  induction r with
  | zero => rfl
  | succ r ih => rw [shiftPower, subShift_length, ih]

private theorem shiftPower_spec (m r : ℕ) {v : List ℤ} {F : PowerSeries ℤ}
    (hv : ∀ i < v.length, v[i]? = some (coeff i F)) :
    ∀ i < v.length, (shiftPower m r v)[i]? = some (coeff i (F * ((1 : PowerSeries ℤ) - X ^ m) ^ r)) := by
  induction r with
  | zero => simpa [shiftPower] using hv
  | succ r ih =>
    intro i hi
    rw [shiftPower, pow_succ, ← mul_assoc]
    exact subShift_spec m (by rwa [shiftPower_length]) i (by rwa [shiftPower_length])

private def etaRows (N : ℕ) : ℕ → List ℤ
  | 0 => 1 :: List.replicate N 0
  | m + 1 => shiftPower (m + 1) 24 (etaRows N m)

private theorem etaRows_length (N m : ℕ) : (etaRows N m).length = N + 1 := by
  induction m with
  | zero => simp [etaRows]
  | succ m ih => rw [etaRows, shiftPower_length, ih]

private theorem etaRows_spec (N m : ℕ) :
    ∀ i < N + 1, (etaRows N m)[i]? =
      some (coeff i (∏ j ∈ Finset.Icc 1 m, ((1 : PowerSeries ℤ) - X ^ j) ^ 24)) := by
  induction m with
  | zero =>
    intro i hi
    have he : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
    rw [he, Finset.prod_empty, coeff_one, etaRows]
    cases i with
    | zero => simp
    | succ i => simp [show i < N by omega]
  | succ m ih =>
    intro i hi
    rw [etaRows, Finset.prod_Icc_succ_top (by omega)]
    exact shiftPower_spec (m + 1) 24 (by rwa [etaRows_length]) i (by rwa [etaRows_length])

private def prefixSums (v : List ℤ) : List ℤ := (v.scanl (· + ·) 0).tail

private theorem prefixSums_length (v : List ℤ) : (prefixSums v).length = v.length := by
  simp [prefixSums, List.length_scanl]

private theorem sum_take_spec {v : List ℤ} {f : ℕ → ℤ}
    (hv : ∀ i < v.length, v[i]? = some (f (i + 1))) {n : ℕ} (hn : n ≤ v.length) :
    (v.take n).sum = ∑ j ∈ Finset.Icc 1 n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, hv n (by omega), Option.toList_some, List.sum_append,
      List.sum_singleton, ih (by omega), Finset.sum_Icc_succ_top (by omega)]

private theorem prefixSums_spec {v : List ℤ} {k : ℕ}
    (hv : ∀ i < v.length, v[i]? = some (S k (i + 1))) :
    ∀ i < v.length, (prefixSums v)[i]? = some (S (k + 1) (i + 1)) := by
  intro i hi
  rw [prefixSums, List.getElem?_tail, List.getElem?_scanl, if_pos (by omega : i + 1 ≤ v.length),
    ← List.sum_eq_foldl, sum_take_spec hv (by omega), S]

private def tauSums (N k : ℕ) : List ℤ := prefixSums^[k] (etaRows N (N + 1))

private theorem tauSums_length (N k : ℕ) : (tauSums N k).length = N + 1 := by
  induction k with
  | zero => exact etaRows_length _ _
  | succ k ih =>
    change (prefixSums^[k + 1] (etaRows N (N + 1))).length = N + 1
    rwa [Function.iterate_succ_apply', prefixSums_length]

private theorem tauSums_spec (N k : ℕ) : ∀ i < N + 1, (tauSums N k)[i]? = some (S k (i + 1)) := by
  induction k with
  | zero =>
    intro i hi
    change (etaRows N (N + 1))[i]? = some (tau (i + 1))
    rw [tau_coeff (by omega) hi, show i + 1 - 1 = i by omega]
    exact etaRows_spec N (N + 1) i hi
  | succ k ih =>
    intro i hi
    change (prefixSums^[k + 1] (etaRows N (N + 1)))[i]? = _
    rw [Function.iterate_succ_apply']
    change (prefixSums (tauSums N k))[i]? = _
    exact prefixSums_spec (by rwa [tauSums_length]) i (by rwa [tauSums_length])

private def scanNonzero (fuel : ℕ) (row : List ℤ) : Bool :=
  match fuel with
  | 0 => true
  | r + 1 =>
    let next := prefixSums row
    (next.drop 5).all (· != 0) && scanNonzero r next

private theorem scanNonzero_spec {N fuel k : ℕ}
    (h : scanNonzero fuel (tauSums N k) = true) {d i : ℕ} (hd : 0 < d) (hdf : d ≤ fuel)
    (hi : 5 ≤ i) (hb : i < N + 1) : S (k + d) (i + 1) ≠ 0 := by
  induction fuel generalizing k d with
  | zero => omega
  | succ fuel ih =>
    have hpartial : prefixSums (tauSums N k) = tauSums N (k + 1) := by
      simp [tauSums, Function.iterate_succ_apply']
    rw [scanNonzero, hpartial] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, hs⟩ := h
    by_cases he : d = 1
    · subst d
      have hi' : ((tauSums N (k + 1)).drop 5)[i - 5]? = some (S (k + 1) (i + 1)) := by
        rw [List.getElem?_drop, show 5 + (i - 5) = i by omega]
        exact tauSums_spec N (k + 1) i hb
      simpa only [bne_iff_ne] using List.all_eq_true.mp hr _ (List.mem_of_getElem? hi')
    · rw [show k + d = (k + 1) + (d - 1) by omega]
      exact ih hs (by omega) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scanNonzero 22 (tauSums 95 0) = true := by decide +kernel

/-- All 22 subcritical depths are nonvanishing from index six through 96. -/
theorem nonzero_through_96 {k n : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 22)
    (hn : 6 ≤ n) (hn' : n ≤ 96) : S k n ≠ 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa only [Nat.zero_add] using scanNonzero_spec checked hk hk' (i := i) (by omega) (by omega)

/-- Unbounded indices for the first eleven subcritical depths. -/
def H1 : Prop := ∀ k n : ℕ, 1 ≤ k → k ≤ 11 → 96 < n → S k n ≠ 0

/-- Unbounded indices for the remaining eleven subcritical depths. -/
def H2 : Prop := ∀ k n : ℕ, 12 ≤ k → k ≤ 22 → 96 < n → S k n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a128378_R1.H1 := by
  intro h₁ h₂ k n hk hk' hn
  by_cases hn' : n ≤ 96
  · exact nonzero_through_96 hk hk' hn hn'
  by_cases hlo : k ≤ 11
  · exact h₁ k n hk hlo (by omega)
  · exact h₂ k n (by omega) hk' (by omega)

end OMA.R_oeis_a128378_R1_H1_R1
