import OMAStatements.S_oeis_a208327
import Mathlib

/-!
Since pi is irrational, cos m and sin m (m > 0) and cos (2 m) never vanish. So f j and g k lie
strictly between j and j + 1 (k > 0), and every comparison with f n reduces to comparing indices,
except g n < f n, which holds iff sin n ^ 2 < cos n ^ 2, i.e. iff 0 < cos (2 n). The two sets are
then Ico 1 n and Ico 1 n or Icc 1 n, and the count is arithmetic.
-/

open OMA.S_oeis_a208327 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208327.main := by
  have key : ∀ a b : ℤ, a ≠ 0 → (a : ℝ) * Real.pi ≠ b := by
    intro a b ha h
    apply irrational_pi.ne_rat ((b : ℚ) / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    push_cast
    rw [eq_div_iff ha', ← h]
    ring
  have L1 : ∀ m : ℕ, Real.cos m ≠ 0 := by
    intro m h
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
    apply key (2 * k + 1) (2 * m) (by omega)
    push_cast
    linear_combination (-2) * hk
  have L2 : ∀ m : ℕ, 0 < m → Real.sin m ≠ 0 := by
    intro m hm h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    rcases eq_or_ne k 0 with h0 | h0
    · subst h0
      apply (Nat.cast_ne_zero (R := ℝ)).mpr hm.ne'
      rw [← hk]
      simp
    · exact key k m h0 (by exact_mod_cast hk)
  have L3 : ∀ m : ℕ, |Real.cos m| ≠ |Real.sin m| := by
    intro m h
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp
      (show Real.cos (2 * (m : ℝ)) = 0 by
        have h2 : Real.cos m ^ 2 = Real.sin m ^ 2 := by rw [← sq_abs, h, sq_abs]
        rw [Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (m : ℝ)])
    apply key (2 * k + 1) (4 * m) (by omega)
    push_cast
    linear_combination (-2) * hk
  have hfe : ∀ m : ℕ, f m = m + |Real.cos m| := fun _ => rfl
  have hge : ∀ m : ℕ, g m = m + |Real.sin m| := fun _ => rfl
  have hf1 : ∀ m : ℕ, (m : ℝ) < f m := by
    intro m
    have := abs_pos.mpr (L1 m)
    linarith [hfe m]
  have hf2 : ∀ m : ℕ, f m ≤ m + 1 := by
    intro m
    linarith [hfe m, Real.abs_cos_le_one (m : ℝ)]
  have hg0 : ∀ m : ℕ, (m : ℝ) ≤ g m := by
    intro m
    linarith [hge m, abs_nonneg (Real.sin m)]
  have hg2 : ∀ m : ℕ, g m ≤ m + 1 := by
    intro m
    linarith [hge m, Real.abs_sin_le_one (m : ℝ)]
  have cast_lt : ∀ a b : ℕ, a < b → (a : ℝ) + 1 ≤ b := by
    intro a b h
    exact_mod_cast Nat.lt_iff_add_one_le.mp h
  intro n _
  have Q : g n < f n ↔ 0 < Real.cos (2 * (n : ℝ)) := by
    rw [Real.cos_two_mul, hfe n, hge n, add_lt_add_iff_left, ← sq_lt_sq]
    have := Real.sin_sq_add_cos_sq (n : ℝ)
    constructor <;> intro h <;> linarith
  have P1 : ∀ j : ℕ, (f j < f n ↔ j < n) := by
    intro j
    rcases lt_trichotomy j n with h | h | h
    · have := cast_lt j n h
      exact ⟨fun _ => h, fun _ => by linarith [hf2 j, hf1 n]⟩
    · subst h
      exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
    · have := cast_lt n j h
      constructor
      · intro h'
        linarith [hf1 j, hf2 n]
      · intro h'
        omega
  have P2 : ∀ k : ℕ, (g k < f n ↔ k < n ∨ (k = n ∧ 0 < Real.cos (2 * (n : ℝ)))) := by
    intro k
    rcases lt_trichotomy k n with h | h | h
    · have := cast_lt k n h
      exact ⟨fun _ => Or.inl h, fun _ => by linarith [hg2 k, hf1 n]⟩
    · subst h
      rw [Q]
      constructor
      · intro h'
        exact Or.inr ⟨rfl, h'⟩
      · rintro (h' | ⟨_, h'⟩)
        · exact absurd h' (lt_irrefl _)
        · exact h'
    · have := cast_lt n k h
      constructor
      · intro h'
        linarith [hg0 k, hf2 n]
      · rintro (h' | ⟨h', _⟩) <;> omega
  have e1 : {j : ℕ | 0 < j ∧ f j < f n} = ↑(Finset.Ico 1 n) := by
    ext j
    rw [Finset.mem_coe, Finset.mem_Ico]
    show (0 < j ∧ f j < f n) ↔ (1 ≤ j ∧ j < n)
    rw [P1 j]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  refine ⟨fun h => L3 n ?_, ?_⟩
  · linarith [hfe n, hge n]
  rw [e1, Set.ncard_coe_finset, Nat.card_Ico]
  by_cases hP : 0 < Real.cos (2 * (n : ℝ))
  · rw [if_pos hP]
    have e2 : {k : ℕ | 0 < k ∧ g k < f n} = ↑(Finset.Icc 1 n) := by
      ext k
      rw [Finset.mem_coe, Finset.mem_Icc]
      show (0 < k ∧ g k < f n) ↔ (1 ≤ k ∧ k ≤ n)
      rw [P2 k]
      constructor
      · rintro ⟨h1, h2 | ⟨h2, _⟩⟩ <;> omega
      · rintro ⟨h1, h2⟩
        rcases h2.lt_or_eq with h | h
        · exact ⟨h1, Or.inl h⟩
        · exact ⟨h1, Or.inr ⟨h, hP⟩⟩
    rw [e2, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  · rw [if_neg hP]
    have e2 : {k : ℕ | 0 < k ∧ g k < f n} = ↑(Finset.Ico 1 n) := by
      ext k
      rw [Finset.mem_coe, Finset.mem_Ico]
      show (0 < k ∧ g k < f n) ↔ (1 ≤ k ∧ k < n)
      rw [P2 k]
      constructor
      · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
        · exact ⟨h1, h2⟩
        · exact absurd h2 hP
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inl h2⟩
    rw [e2, Set.ncard_coe_finset, Nat.card_Ico]
    omega
