import OMAReductions.R_arxiv_1810_01210_R1

-- Step arxiv-1810.01210.R1.H1: hypothesis H1 of reduction arxiv-1810.01210.R1
-- Credit: @MatEE404

namespace OMA.ThueSquareFree

/-- The Thue–Morse sequence: `tm (2k) = tm k`, `tm (2k+1) = !tm k`. -/
def tm : ℕ → Bool
  | 0 => false
  | n + 1 =>
    if (n + 1) % 2 = 0 then tm ((n + 1) / 2) else !tm ((n + 1) / 2)
decreasing_by all_goals omega

lemma tm_even (k : ℕ) : tm (2 * k) = tm k := by
  rcases k with _ | k
  · simp [tm]
  · have h : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h, tm]
    have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [if_pos h1, h2]

lemma tm_odd (k : ℕ) : tm (2 * k + 1) = !tm k := by
  rw [tm]
  have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [if_neg h1, h2]

lemma tm_ne_succ_even (m : ℕ) : tm (2 * m) ≠ tm (2 * m + 1) := by
  rw [tm_even, tm_odd]
  cases tm m <;> simp

lemma tm_ne_succ_of_even {k : ℕ} (hk : k % 2 = 0) : tm k ≠ tm (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
  exact tm_ne_succ_even m

/-- No three equal consecutive symbols. -/
lemma no_cube (i : ℕ) : ¬ (tm i = tm (i + 1) ∧ tm (i + 1) = tm (i + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · exact tm_ne_succ_even m h1
  · have := tm_ne_succ_even (m + 1)
    apply this
    have e1 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    have e2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    rw [e1, e2] at h2
    exact h2

lemma bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Overlap-freeness of the Thue–Morse sequence. -/
theorem overlap_free : ∀ L : ℕ, 1 ≤ L → ∀ i : ℕ,
    ¬ ∀ j : ℕ, j ≤ L → tm (i + j) = tm (i + j + L) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro hL i h
  rcases Nat.even_or_odd' L with ⟨M, hM | hM⟩
  · -- even period
    have hM1 : 1 ≤ M := by omega
    have hML : M < L := by omega
    rcases Nat.even_or_odd' i with ⟨m, hi | hi⟩
    · apply ih M hML hM1 m
      intro j hj
      have := h (2 * j) (by omega)
      have e1 : i + 2 * j = 2 * (m + j) := by omega
      have e2 : i + 2 * j + L = 2 * (m + j + M) := by omega
      rw [e2, e1, tm_even, tm_even] at this
      exact this
    · apply ih M hML hM1 m
      intro j hj
      rcases j with _ | j
      · have := h 0 (by omega)
        have e1 : i + 0 = 2 * m + 1 := by omega
        have e2 : i + 0 + L = 2 * (m + M) + 1 := by omega
        rw [e2, e1, tm_odd, tm_odd] at this
        simpa using this
      · have := h (2 * j + 1) (by omega)
        have e1 : i + (2 * j + 1) = 2 * (m + (j + 1)) := by omega
        have e2 : i + (2 * j + 1) + L = 2 * (m + (j + 1) + M) := by omega
        rw [e2, e1, tm_even, tm_even] at this
        exact this
  · -- odd period: the window alternates
    have alt : ∀ k, i ≤ k → k + 1 ≤ i + 2 * L → tm k ≠ tm (k + 1) := by
      intro k hk1 hk2
      by_cases hpar : k % 2 = 0
      · exact tm_ne_succ_of_even hpar
      · by_cases hlow : i + L ≤ k
        · have ha := h (k - L - i) (by omega)
          have hb := h (k - L - i + 1) (by omega)
          have e1 : i + (k - L - i) = k - L := by omega
          have e2 : i + (k - L - i) + L = k := by omega
          have e3 : i + (k - L - i + 1) = k - L + 1 := by omega
          have e4 : i + (k - L - i + 1) + L = k + 1 := by omega
          rw [e2, e1] at ha
          rw [e4, e3] at hb
          have hne := tm_ne_succ_of_even (k := k - L) (by omega)
          rw [ha, hb] at hne
          exact hne
        · have ha := h (k - i) (by omega)
          have hb := h (k - i + 1) (by omega)
          have e1 : i + (k - i) = k := by omega
          have e3 : i + (k - i + 1) = k + 1 := by omega
          have e4 : i + (k - i + 1) + L = k + L + 1 := by omega
          rw [e1] at ha
          rw [e4, e3] at hb
          have hne := tm_ne_succ_of_even (k := k + L) (by omega)
          rw [← ha, ← hb] at hne
          exact hne
    rcases (show L = 1 ∨ 3 ≤ L by omega) with hL1 | hL3
    · subst hL1
      apply no_cube i
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      simp only [Nat.add_zero] at h0 h1
      refine ⟨h0, ?_⟩
      rw [show i + 1 + 1 = i + 2 by ring] at h1
      exact h1
    · -- pick an even start `e` with `e, …, e+4` in the window
      obtain ⟨m, he, hm⟩ : ∃ m, i ≤ 2 * m ∧ 2 * m + 5 ≤ i + 2 * L := by
        refine ⟨(i + 1) / 2, by omega, by omega⟩
      have a0 := alt (2 * m) he (by omega)
      have a1 := alt (2 * m + 1) (by omega) (by omega)
      have a2 := alt (2 * m + 2) (by omega) (by omega)
      have a3 := alt (2 * m + 3) (by omega) (by omega)
      have c1 : tm (2 * m) = tm (2 * m + 2) := bool_eq_of_ne_ne a0 a1
      have c2 : tm (2 * m + 2) = tm (2 * m + 4) := bool_eq_of_ne_ne a2 a3
      have e2 : 2 * m + 2 = 2 * (m + 1) := by ring
      have e4 : 2 * m + 4 = 2 * (m + 2) := by ring
      rw [e2, tm_even, tm_even] at c1
      rw [e2, e4, tm_even, tm_even] at c2
      exact no_cube m ⟨c1, c2⟩

/-- Encoding of a step of the Thue–Morse sequence by three symbols. -/
def code (a b : Bool) : Fin 3 :=
  if a = b then 0 else if a then 1 else 2

lemma code_spec {a b c d : Bool} (h : code a b = code c d) :
    (a = c → b = d) ∧ (a ≠ c → a = b) := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma code_spec2 {a b c d : Bool} (h : code a b = code c d) (hac : a ≠ c) : b ≠ d := by
  revert h hac
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The ternary word of Thue–Morse steps. -/
def x (i : ℕ) : Fin 3 := code (tm i) (tm (i + 1))

theorem x_square_free (i t : ℕ) (ht : 1 ≤ t) :
    ¬ ∀ j, j < t → x (i + j) = x (i + j + t) := by
  intro h
  by_cases h0 : tm i = tm (i + t)
  · apply overlap_free t ht i
    intro j hj
    induction j with
    | zero => simpa using h0
    | succ j ihj =>
      have hx := h j (by omega)
      have hprev := ihj (by omega)
      have := (code_spec hx).1 hprev
      rw [show i + (j + 1) = i + j + 1 by ring, show i + j + 1 + t = i + j + t + 1 by ring]
      exact this
  · have key : ∀ j, j ≤ t → tm (i + j) ≠ tm (i + j + t) ∧ tm (i + j) = tm i := by
      intro j hj
      induction j with
      | zero => exact ⟨by simpa using h0, by simp⟩
      | succ j ihj =>
        obtain ⟨hne, heq⟩ := ihj (by omega)
        have hx := h j (by omega)
        have hstep := (code_spec hx).2 hne
        have hb : tm (i + j + 1) ≠ tm (i + j + t + 1) := code_spec2 hx hne
        rw [show i + (j + 1) = i + j + 1 by ring, show i + j + 1 + t = i + j + t + 1 by ring]
        exact ⟨hb, by rw [← hstep, heq]⟩
    obtain ⟨_, hL⟩ := key t le_rfl
    exact h0 hL.symm

end OMA.ThueSquareFree

open OMA.ThueSquareFree in
theorem OMA.solution : OMA.R_arxiv_1810_01210_R1.H1 := by
  intro n _hn
  refine ⟨x, ?_⟩
  intro d hd i _hi t ht _hbound hrep
  rw [Finset.mem_Icc] at hd ht
  have hd1 : d = 1 := by omega
  subst hd1
  apply x_square_free i t ht.1
  intro j hj
  have := hrep j (Finset.mem_range.mpr hj)
  simpa [Nat.mul_one, Nat.add_assoc, Nat.add_comm t j] using this
