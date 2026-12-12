import OMAStatements.S_oeis_a097060

namespace OMA.R_oeis_a097060_R1

open OMA.S_oeis_a097060

private theorem iterate_prefix (P Q : List ℕ) : ∃ R, (step^[P.length]) (P ++ Q) = Q ++ R := by
  induction P generalizing Q with
  | nil => exact ⟨[], by simp⟩
  | cons a P ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    let x := (a :: (P ++ Q)).sum
    change ∃ R, (step^[P.length]) ((P ++ Q) ++ [x]) = Q ++ R
    rw [List.append_assoc]
    obtain ⟨R, hR⟩ := ih (Q ++ [x])
    exact ⟨[x] ++ R, by rw [hR, List.append_assoc]⟩

private theorem initial_head {L : List ℕ} {j : ℕ} (hj : j < L.length) :
    ((step^[j]) L).headD 0 = L[j] := by
  have hsplit : L.take j ++ L.drop j = L := List.take_append_drop j L
  have hlen : (L.take j).length = j := by simp [Nat.min_eq_left hj.le]
  obtain ⟨R, hR⟩ := iterate_prefix (L.take j) (L.drop j)
  rw [hsplit, hlen] at hR
  rw [hR]
  simp [List.getElem?_eq_getElem hj]

private theorem head_after_window {L : List ℕ} (hL : L ≠ []) :
    ((step^[L.length]) L).headD 0 = L.sum := by
  cases L with
  | nil => contradiction
  | cons a T =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change ((step^[T.length]) (T ++ [(a :: T).sum])).headD 0 = _
    obtain ⟨R, hR⟩ := iterate_prefix T [(a :: T).sum]
    rw [hR]
    rfl

private theorem length_step (L : List ℕ) (hL : L ≠ []) : (step L).length = L.length := by
  cases L with
  | nil => contradiction
  | cons a T => simp [step]

private theorem length_iterate (L : List ℕ) (hL : L ≠ []) (j : ℕ) :
    ((step^[j]) L).length = L.length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', length_step _]
    · exact ih
    · intro h
      exact hL (List.length_eq_zero_iff.mp (by simpa [h] using ih.symm))

/-- The term a full window later equals the sum of the current window. -/
theorem term_after_window {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    term n ((Nat.digits 10 n).length + j) = ((step^[j]) (Nat.digits 10 n).reverse).sum := by
  let L := (Nat.digits 10 n).reverse
  have hL : L ≠ [] := by simpa [L] using (Nat.digits_ne_nil_iff_ne_zero.mpr hn : Nat.digits 10 n ≠ [])
  have hlen := length_iterate L hL j
  have hne : (step^[j]) L ≠ [] := by
    intro h
    exact hL (List.length_eq_zero_iff.mp (by simpa [h] using hlen.symm))
  unfold term
  rw [Function.iterate_add_apply]
  have h := head_after_window hne
  rw [hlen] at h
  simpa [L] using h

private theorem sum_step_le (L : List ℕ) : (step L).sum ≤ L.sum * 2 := by
  cases L with
  | nil => simp [step]
  | cons a T => simp [step]; omega

private theorem sum_iterate_le (L : List ℕ) (j : ℕ) :
    ((step^[j]) L).sum ≤ L.sum * 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← Nat.mul_assoc]
    exact (sum_step_le _).trans (Nat.mul_le_mul_right 2 ih)

private theorem digits_sum_le {L : List ℕ} (h : ∀ a ∈ L, a < 10) : L.sum ≤ 9 * L.length := by
  induction L with
  | nil => simp
  | cons a T ih =>
    have ha := h a (by simp)
    have hT := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem reverse_ge_power {n : ℕ} (hn : n % 10 ≠ 0) :
    10 ^ ((Nat.digits 10 n).length - 1) ≤ rev n := by
  have hne : n ≠ 0 := by intro h; simp [h] at hn
  cases h : Nat.digits 10 n with
  | nil => exact ((Nat.digits_ne_nil_iff_ne_zero.mpr hne) h).elim
  | cons a T =>
    have ha : a = n % 10 := by
      simpa [h] using (Nat.head!_digits (b := 10) (n := n) (by decide))
    have hpos : 1 ≤ a := by omega
    unfold rev
    rw [h, Nat.ofDigits_reverse_cons]
    simp only [List.length_cons, Nat.add_sub_cancel]
    exact (by simpa using Nat.mul_le_mul_left (10 ^ T.length) hpos :
      10 ^ T.length ≤ 10 ^ T.length * a).trans (Nat.le_add_left _ _)

private theorem power_dominates {d : ℕ} (hd : 4 ≤ d) : 9 * d * 2 ^ d < 10 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have h : 9 * (d + 1) ≤ (9 * d) * 2 := by omega
    calc
      9 * (d + 1) * 2 ^ (d + 1) ≤ (9 * d) * 2 * 2 ^ (d + 1) := Nat.mul_le_mul_right _ h
      _ = (9 * d * 2 ^ d) * 4 := by rw [pow_succ]; ring
      _ < 10 ^ (d - 1) * 4 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ 10 ^ (d - 1) * 10 := Nat.mul_le_mul_left _ (by decide)
      _ = 10 ^ (d + 1 - 1) := by rw [← pow_succ]; congr 1; omega

/-- With at least four digits, the first two complete windows cannot contain the reversal. -/
theorem return_after_two_windows {n m : ℕ} (hd : 4 ≤ (Nat.digits 10 n).length)
    (hn : n % 10 ≠ 0) (hm : term n m = rev n) : 2 * (Nat.digits 10 n).length < m := by
  let d := (Nat.digits 10 n).length
  let L := (Nat.digits 10 n).reverse
  have hL : L.length = d := by simp [L, d]
  have hdigits : ∀ a ∈ L, a < 10 := by
    intro a ha
    exact Nat.digits_lt_base (by decide) (by simpa [L] using ha)
  have hrev : 10 ^ (d - 1) ≤ rev n := reverse_ge_power hn
  have hdom : 9 * d * 2 ^ d < 10 ^ (d - 1) := power_dominates hd
  by_contra! hbound
  change m ≤ 2 * d at hbound
  by_cases hsmall : m < d
  · have hml : m < L.length := by simpa [hL] using hsmall
    have hval := hdigits L[m] (List.getElem_mem hml)
    change ((step^[m]) L).headD 0 = rev n at hm
    rw [initial_head hml] at hm
    have hp : 10 ≤ 10 ^ (d - 1) := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ d - 1))
    omega
  · let j := m - d
    have hm' : d + j = m := by dsimp [j]; omega
    have hj : j ≤ d := by dsimp [j]; omega
    have hn0 : n ≠ 0 := by intro h; simp [h] at hn
    rw [← hm', term_after_window hn0] at hm
    have hval : ((step^[j]) L).sum ≤ 9 * d * 2 ^ d := calc
      ((step^[j]) L).sum ≤ L.sum * 2 ^ j := sum_iterate_le L j
      _ ≤ (9 * L.length) * 2 ^ d := Nat.mul_le_mul (digits_sum_le hdigits) (Nat.pow_le_pow_right (by decide) hj)
      _ = _ := by rw [hL]
    change ((step^[j]) L).sum = rev n at hm
    omega

private theorem sum_step_ge (L : List ℕ) : L.sum ≤ (step L).sum := by
  simp [step]

private theorem sum_two_steps_ge {L : List ℕ} (h : 2 ≤ L.length) :
    2 * L.sum ≤ (step (step L)).sum := by
  rcases L with _ | ⟨a, _ | ⟨b, T⟩⟩
  · simp at h
  · simp at h
  · simp [step]
    omega

private theorem sum_even_steps_ge {L : List ℕ} (h : 2 ≤ L.length) (i : ℕ) :
    2 ^ i * L.sum ≤ ((step^[2 * i]) L).sum := by
  have hL : L ≠ [] := by intro he; simp [he] at h
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 + 2 * i by omega, Function.iterate_add_apply]
    have hlen : 2 ≤ ((step^[2 * i]) L).length := by rw [length_iterate L hL]; exact h
    calc
      2 ^ (i + 1) * L.sum = 2 * (2 ^ i * L.sum) := by rw [pow_succ]; ring
      _ ≤ 2 * ((step^[2 * i]) L).sum := Nat.mul_le_mul_left _ ih
      _ ≤ _ := sum_two_steps_ge hlen

private theorem sum_iterate_monotone (L : List ℕ) : Monotone (fun j => ((step^[j]) L).sum) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [Function.iterate_succ_apply']
  exact sum_step_ge _

/-- A return in a window of length at least four occurs before nine times that length. -/
theorem return_before_nine_windows {n m : ℕ} (hd : 4 ≤ (Nat.digits 10 n).length)
    (hn : n % 10 ≠ 0) (hm : term n m = rev n) : m < 9 * (Nat.digits 10 n).length := by
  let d := (Nat.digits 10 n).length
  let L := (Nat.digits 10 n).reverse
  have hL : L.length = d := by simp [L, d]
  have hlen : 2 ≤ L.length := by rw [hL]; omega
  have hsum : 1 ≤ L.sum := by
    have hn0 : n ≠ 0 := by intro h; simp [h] at hn
    cases h : Nat.digits 10 n with
    | nil => exact ((Nat.digits_ne_nil_iff_ne_zero.mpr hn0) h).elim
    | cons a T =>
      have ha : a = n % 10 := by
        simpa [h] using (Nat.head!_digits (b := 10) (n := n) (by decide))
      simp [L, h]
      omega
  have hrev : rev n < 10 ^ d := by
    unfold rev
    rw [← hL]
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro a ha
    exact Nat.digits_lt_base (by decide) (by simpa using ha)
  by_contra! hbound
  change 9 * d ≤ m at hbound
  let j := m - d
  have hmd : d + j = m := by dsimp [j]; omega
  have hj : 2 * (4 * d) ≤ j := by dsimp [j]; omega
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  rw [← hmd, term_after_window hn0] at hm
  change ((step^[j]) L).sum = rev n at hm
  have hge : 10 ^ d ≤ ((step^[j]) L).sum := calc
    10 ^ d ≤ 16 ^ d := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (4 * d) := by rw [pow_mul]; rfl
    _ ≤ 2 ^ (4 * d) * L.sum := by simpa using Nat.mul_le_mul_left (2 ^ (4 * d)) hsum
    _ ≤ ((step^[2 * (4 * d)]) L).sum := sum_even_steps_ge hlen (4 * d)
    _ ≤ ((step^[j]) L).sum := sum_iterate_monotone L hj
  omega

/-- Cofinal even digit-length cutoffs admit a late matching window sum. -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → Even k → ∃ n j : ℕ,
  k ≤ (Nat.digits 10 n).length ∧ n % 10 ≠ 0 ∧ (Nat.digits 10 n).length < j ∧
    j < 8 * (Nat.digits 10 n).length ∧
    ((step^[j]) (Nat.digits 10 n).reverse).sum = rev n

/-- Cofinal odd digit-length cutoffs admit a late matching window sum. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → Odd k → ∃ n j : ℕ,
  k ≤ (Nat.digits 10 n).length ∧ n % 10 ≠ 0 ∧ (Nat.digits 10 n).length < j ∧
    j < 8 * (Nat.digits 10 n).length ∧
    ((step^[j]) (Nat.digits 10 n).reverse).sum = rev n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a097060.main := by
  intro h₁ h₂
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  let k := max 4 (N + 2)
  have hk : 4 ≤ k := le_max_left _ _
  obtain ⟨n, j, hn, hn₀, _, _, hj⟩ := k.even_or_odd.elim (h₁ k hk) (h₂ k hk)
  have hlength : N + 1 < (Nat.digits 10 n).length := by
    have := le_max_right 4 (N + 2)
    omega
  have hnlarge := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mp hlength
  have hpow : N < 10 ^ (N + 1) := by
    have h := Nat.lt_two_pow_self (n := N + 1)
    exact (by omega : N < 2 ^ (N + 1)).trans_le (Nat.pow_le_pow_left (by decide) _)
  have hn10 : 10 ≤ n := by
    simpa using (Nat.lt_digits_length_iff (k := 1) (by decide : 1 < 10) n).mp (by omega)
  have hn0 : n ≠ 0 := by omega
  exact ⟨n, ⟨hn10, hn₀, (Nat.digits 10 n).length + j, (term_after_window hn0 j).trans hj⟩,
    hpow.trans_le hnlarge⟩

/-- An unbounded family of revrepfigits supplies both digit-length cutoff obligations. -/
theorem target_iff_late_windows : (type_of% @OMA.S_oeis_a097060.main) ↔ H1 ∧ H2 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  intro ht
  have core (k : ℕ) (hk : 4 ≤ k) : ∃ n j : ℕ,
      k ≤ (Nat.digits 10 n).length ∧ n % 10 ≠ 0 ∧ (Nat.digits 10 n).length < j ∧
      j < 8 * (Nat.digits 10 n).length ∧
      ((step^[j]) (Nat.digits 10 n).reverse).sum = rev n := by
    obtain ⟨n, ⟨hn10, hn, m, hm⟩, hb⟩ := Set.infinite_iff_exists_gt.mp ht (10 ^ k)
    have hd : k < (Nat.digits 10 n).length :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr hb.le
    have hlate := return_after_two_windows (hk.trans hd.le) hn hm
    have hupper := return_before_nine_windows (hk.trans hd.le) hn hm
    let j := m - (Nat.digits 10 n).length
    have hj : (Nat.digits 10 n).length + j = m := by dsimp [j]; omega
    refine ⟨n, j, hd.le, hn, by dsimp [j]; omega, by dsimp [j]; omega, ?_⟩
    rw [← term_after_window (by omega : n ≠ 0), hj]
    exact hm
  exact ⟨fun k hk _ => core k hk, fun k hk _ => core k hk⟩

end OMA.R_oeis_a097060_R1
