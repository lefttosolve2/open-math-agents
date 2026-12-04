import OMAStatements.S_oeis_a372283

namespace OMA.X_oeis_a372283

open OMA.S_oeis_a372283

theorem C_even (n : ℕ) (h : n % 2 = 0) : C n = n / 2 := by simp [C, h]

theorem C_odd (n : ℕ) (h : n % 2 = 1) : C n = 3 * n + 1 := by simp [C, h]

theorem halve : ∀ f n, n ≤ f → ∃ s, C^[s] n = oddPart f n ∧ ∀ i < s, C^[i] n % 2 = 0 := by
  intro f
  induction f with
  | zero =>
    intro n hn
    exact ⟨0, by simp [oddPart], fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ f ih =>
    intro n hn
    by_cases h : n % 2 = 0
    · obtain ⟨s, hs1, hs2⟩ := ih (n / 2) (by omega)
      refine ⟨s + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, C_even n h, hs1]
        simp [oddPart, h]
      · intro i hi
        rcases i with _ | i
        · simpa using h
        · rw [Function.iterate_succ_apply, C_even n h]
          exact hs2 i (by omega)
    · exact ⟨0, by simp [oddPart, h], fun i hi => absurd hi (Nat.not_lt_zero _)⟩

theorem odd_part_odd : ∀ f n, n ≤ f → 0 < n → oddPart f n % 2 = 1 := by
  intro f
  induction f with
  | zero => intro n hn hpos; omega
  | succ f ih =>
    intro n hn hpos
    by_cases h : n % 2 = 0
    · simp only [oddPart, h, if_true]
      exact ih _ (by omega) (by omega)
    · simp only [oddPart, h, if_false]
      omega

theorem R_odd (x : ℕ) : R x % 2 = 1 := odd_part_odd _ _ le_rfl (by omega)

theorem reach (x : ℕ) (hx : x % 2 = 1) :
    ∃ t, 0 < t ∧ C^[t] x = R x ∧ ∀ i, 0 < i → i < t → C^[i] x % 2 = 0 := by
  obtain ⟨s, hs1, hs2⟩ := halve (3 * x + 1) (3 * x + 1) le_rfl
  refine ⟨s + 1, by omega, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, C_odd x hx, hs1]
    rfl
  · intro i hi1 hi2
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [Function.iterate_succ_apply, C_odd x hx]
    exact hs2 i' (by omega)

theorem iterR_odd (x : ℕ) (hx : x % 2 = 1) : ∀ N, R^[N] x % 2 = 1 := by
  intro N
  rcases N with _ | N
  · simpa using hx
  · rw [Function.iterate_succ_apply']
    exact R_odd _

theorem iterR (x : ℕ) (hx : x % 2 = 1) : ∀ N, ∃ j, C^[j] x = R^[N] x := by
  intro N
  induction N with
  | zero => exact ⟨0, rfl⟩
  | succ N ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨t, -, ht, -⟩ := reach _ (iterR_odd x hx N)
    refine ⟨t + j, ?_⟩
    rw [Function.iterate_add_apply, hj, ht, Function.iterate_succ_apply']

theorem down : ∀ j x, x % 2 = 1 → C^[j] x = 1 → ∃ N, R^[N] x = 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro x hx hj
    by_cases hx1 : x = 1
    · exact ⟨0, by simp [hx1]⟩
    obtain ⟨t, ht0, ht, hev⟩ := reach x hx
    have hjt : t ≤ j := by
      by_contra hlt
      push_neg at hlt
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp at hj
        exact hx1 hj
      · have := hev j hpos hlt
        rw [hj] at this
        omega
    have h2 : C^[j - t] (R x) = 1 := by
      rw [← ht, ← Function.iterate_add_apply, Nat.sub_add_cancel hjt]
      exact hj
    obtain ⟨N, hN⟩ := ih (j - t) (by omega) (R x) (R_odd x) h2
    exact ⟨N + 1, by rw [Function.iterate_succ_apply]; exact hN⟩

end OMA.X_oeis_a372283

open OMA.S_oeis_a372283 OMA.X_oeis_a372283 in
theorem OMA.solution : type_of% @OMA.S_oeis_a372283.main := by
  constructor
  · intro hC k hk
    obtain ⟨j, hj⟩ := hC (2 * k - 1) (by omega)
    obtain ⟨N, hN⟩ := down j (2 * k - 1) (by omega) hj
    refine ⟨N + 1, by omega, ?_⟩
    show R^[N + 1 - 1] (2 * k - 1) = 1
    simpa using hN
  · intro hA m hm
    obtain ⟨s, hs, -⟩ := halve m m le_rfl
    have ho : oddPart m m % 2 = 1 := odd_part_odd m m le_rfl hm
    obtain ⟨n, hn, hAn⟩ := hA ((oddPart m m + 1) / 2) (by omega)
    have e : 2 * ((oddPart m m + 1) / 2) - 1 = oddPart m m := by omega
    have hAn' : R^[n - 1] (oddPart m m) = 1 := by
      have : A n ((oddPart m m + 1) / 2) = R^[n - 1] (2 * ((oddPart m m + 1) / 2) - 1) := rfl
      rw [this, e] at hAn
      exact hAn
    obtain ⟨j, hj⟩ := iterR (oddPart m m) ho (n - 1)
    refine ⟨j + s, ?_⟩
    rw [Function.iterate_add_apply, hs, hj, hAn']
