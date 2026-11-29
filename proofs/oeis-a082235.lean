import OMAStatements.S_oeis_a082235

/-!
Disproof of the conjecture in OEIS A082235: the triangular number `21 = 6 * 7 / 2` is not a
concatenation of two successive terms of A081847.

Every step of the construction succeeds (for any prefix `p` and finite set `S` there is
`m > 0` with `concat p m` triangular and outside `S`: take `10^e > p + max S`, and the first
triangular number `T ≥ (10p+1)·10^e`; it is below `(10p+10)·10^e`, so `m = T - p·10^(e+1)`
has exactly `e+1` digits and `concat p m = T`). Hence every term after the first is positive
and is the end of a triangular number, so its last digit is `0, 1, 3, 5, 6` or `8`
(triangular numbers mod 10); in particular no term equals 2 (and `a(1) = 1`). A concatenation
`x ‖ y = 21` of positive numbers forces `y` to have one digit, so `x = 2`: impossible.
(Robert Israel noted in A081847 that 21, 28, 45, 78, 91 are never obtained.)
-/

namespace OMA.X_oeis_a082235

open OMA.S_oeis_a082235

theorem two_tri (j : ℕ) : j * (j + 1) / 2 * 2 = j * (j + 1) :=
  Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd

/-- Triangular numbers end in 0, 1, 3, 5, 6 or 8. -/
theorem tri_mod {t : ℕ} (h : IsTriangular t) : t % 10 ≠ 2 := by
  obtain ⟨k, rfl⟩ := h
  have e := two_tri k
  have hm : k * (k + 1) % 20 = (k % 20) * (k % 20 + 1) % 20 := by
    rw [Nat.mul_mod, Nat.add_mod]
    rcases Nat.lt_or_ge (k % 20 + 1 % 20) 20 with h | h
    · simp [Nat.mod_eq_of_lt h]
    · have : k % 20 = 19 := by omega
      rw [this]
  have hr : k % 20 < 20 := Nat.mod_lt _ (by norm_num)
  have key : (k % 20) * (k % 20 + 1) % 20 ≠ 4 := by
    interval_cases (k % 20) <;> norm_num
  omega

theorem digits_len_pos {y : ℕ} (hy : 0 < y) : 1 ≤ (Nat.digits 10 y).length := by
  have : Nat.digits 10 y ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hy.ne'
  exact List.length_pos_iff.mpr this

theorem concat_mod {x y : ℕ} (hy : 0 < y) : concat x y % 10 = y % 10 := by
  unfold concat
  obtain ⟨L, hL⟩ : ∃ L, (Nat.digits 10 y).length = L + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (digits_len_pos hy)).symm⟩
  rw [hL, pow_succ, ← mul_assoc]
  omega

/-- For every prefix `p` and finite set `S`, some positive `m` makes `concat p m` a triangular
number outside `S`. -/
theorem exists_m (p : ℕ) (S : Finset ℕ) :
    ∃ m, 0 < m ∧ IsTriangular (concat p m) ∧ concat p m ∉ S := by
  set M := S.sup id
  set e := p + M + 1
  set B := 10 ^ e with hB
  have hBe : e < B := Nat.lt_pow_self (by norm_num)
  have hBpos : 0 < B := by positivity
  set A := (10 * p + 1) * B with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hex : ∃ j, A ≤ j * (j + 1) / 2 := ⟨A, by
    have := two_tri A
    have : 2 * A ≤ A * (A + 1) := by nlinarith
    omega⟩
  set j := Nat.find hex with hj
  have hjA : A ≤ j * (j + 1) / 2 := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0] at hjA
    simp at hjA
    nlinarith
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hiA : ¬ A ≤ i * (i + 1) / 2 := Nat.find_min hex (by omega)
  have e1 := two_tri i
  have e2 := two_tri (i + 1)
  rw [hi] at hjA
  have hstep : (i + 1) * (i + 1 + 1) / 2 = i * (i + 1) / 2 + (i + 1) := by
    have : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
    omega
  have hib : i + 1 ≤ 9 * B := by
    by_contra hc
    push Not at hc
    have h1 : 9 * B ≤ i := by omega
    have h2 : 81 * B * B ≤ i * (i + 1) := by nlinarith
    have h3 : p + 1 ≤ B := by omega
    have h4 : i * (i + 1) < 2 * A := by omega
    rw [hA] at h4
    nlinarith
  set T := (i + 1) * (i + 1 + 1) / 2
  have hT1 : A ≤ T := hjA
  have hT2 : T < A + 9 * B := by omega
  set m := T - p * (10 * B)
  have hm1 : B ≤ m := by
    have : p * (10 * B) + B ≤ T := by rw [hA] at hT1; nlinarith
    omega
  have hm2 : m < 10 * B := by
    have : T < p * (10 * B) + 10 * B := by rw [hA] at hT2; nlinarith
    omega
  have hlen : (Nat.digits 10 m).length = e + 1 := by
    rw [Nat.length_digits 10 m (by norm_num) (by omega)]
    congr 1
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact hm1
    · rw [pow_succ]; omega
  have hcat : concat p m = T := by
    unfold concat
    rw [hlen, pow_succ, ← hB]
    have : p * (10 * B) ≤ T := by rw [hA] at hT1; nlinarith
    rw [show p * (B * 10) = p * (10 * B) by ring]
    omega
  refine ⟨m, by omega, ⟨i + 1, by rw [hcat]⟩, ?_⟩
  rw [hcat]
  intro hS
  have hle : T ≤ M := by
    have := Finset.le_sup (f := id) hS
    simpa using this
  have : B ≤ T := by rw [hA] at hT1; nlinarith
  omega

/-- Each step picks a positive `m` with `concat p m` triangular. -/
theorem next_spec (st : ℕ × Finset ℕ) :
    0 < (next st).1 ∧ IsTriangular (concat st.1 (next st).1) := by
  have hne : ({m : ℕ | 0 < m ∧ IsTriangular (concat st.1 m) ∧ concat st.1 m ∉ st.2}).Nonempty :=
    exists_m st.1 st.2
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2.1⟩

theorem state_pos_ne_two (n : ℕ) : 0 < (state n).1 ∧ (state n).1 ≠ 2 := by
  cases n with
  | zero => simp [state]
  | succ n =>
    have hs : state (n + 1) = next (state n) := Function.iterate_succ_apply' next n (1, ∅)
    obtain ⟨hpos, htri⟩ := next_spec (state n)
    rw [hs]
    refine ⟨hpos, fun h2 => ?_⟩
    have := concat_mod (x := (state n).1) hpos
    have h := tri_mod htri
    rw [this, h2] at h
    exact h rfl

theorem not_mem : (21 : ℕ) ∉ A082235Set := by
  rintro ⟨n, hn, h⟩
  have hx := state_pos_ne_two (n - 1 - 1)
  have hy := state_pos_ne_two (n - 1)
  unfold a at h
  set x := (state (n - 1 - 1)).1
  set y := (state (n - 1)).1
  have hlen := digits_len_pos hy.1
  have hlt : y < 10 ^ (Nat.digits 10 y).length := Nat.lt_base_pow_length_digits (by norm_num)
  unfold concat at h
  rcases Nat.lt_or_ge (Nat.digits 10 y).length 2 with hl | hl
  · have hl1 : (Nat.digits 10 y).length = 1 := by omega
    rw [hl1] at h hlt
    norm_num at h hlt
    omega
  · have : 10 ^ 2 ≤ 10 ^ (Nat.digits 10 y).length := Nat.pow_le_pow_right (by norm_num) hl
    have : 100 ≤ x * 10 ^ (Nat.digits 10 y).length := by nlinarith [hx.1]
    omega

end OMA.X_oeis_a082235

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a082235.main) := by
  intro h
  exact OMA.X_oeis_a082235.not_mem
    (h 21 ⟨6, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
