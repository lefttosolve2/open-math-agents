import OMAStatements.S_oeis_a284791

namespace OMA.P284791
open OMA.S_oeis_a284791

lemma tm_lt (n : ℕ) : tm n < 2 := Nat.mod_lt _ (by norm_num)

lemma tm_two_mul_add (n b : ℕ) (hb : b < 2) : tm (2 * n + b) = (tm n + b) % 2 := by
  rcases Nat.eq_zero_or_pos (2 * n + b) with h | h
  · have h1 : n = 0 := by omega
    have h2 : b = 0 := by omega
    subst h1 h2
    simp [tm]
  · unfold tm
    rw [Nat.digits_def' (by norm_num) h]
    have h1 : (2 * n + b) % 2 = b := by omega
    have h2 : (2 * n + b) / 2 = n := by omega
    rw [h1, h2, List.sum_cons]
    omega

lemma tm_even (n : ℕ) : tm (2 * n) = tm n := by
  have := tm_two_mul_add n 0 (by norm_num)
  have h := tm_lt n
  simp only [add_zero] at this
  omega

lemma tm_odd (n : ℕ) : tm (2 * n + 1) = 1 - tm n := by
  have := tm_two_mul_add n 1 (by norm_num)
  have h := tm_lt n
  omega

lemma b0 (k : ℕ) : tm (4 * k) = tm k := by
  rw [show 4 * k = 2 * (2 * k) by ring, tm_even, tm_even]

lemma b1 (k : ℕ) : tm (4 * k + 1) = 1 - tm k := by
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, tm_odd, tm_even]

lemma b2 (k : ℕ) : tm (4 * k + 2) = 1 - tm k := by
  rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, tm_even, tm_odd]

lemma b3 (k : ℕ) : tm (4 * k + 3) = tm k := by
  rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, tm_odd, tm_odd]
  have := tm_lt k
  omega

lemma b4 (k : ℕ) : tm (4 * k + 4) = tm (k + 1) := by
  rw [show 4 * k + 4 = 4 * (k + 1) by ring, b0]

lemma b5 (k : ℕ) : tm (4 * k + 5) = 1 - tm (k + 1) := by
  rw [show 4 * k + 5 = 4 * (k + 1) + 1 by ring, b1]

/-- no three equal consecutive letters -/
lemma no_run (k : ℕ) : ¬ (tm k = tm (k + 1) ∧ tm (k + 1) = tm (k + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have := tm_even m
    have h3 := tm_odd m
    have h4 := tm_lt m
    rw [show 2 * m + 1 = 2 * m + 1 from rfl] at h1
    omega
  · have e1 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    have e2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    rw [e1] at h1 h2
    rw [e2] at h2
    have := tm_even (m + 1)
    have h3 := tm_odd (m + 1)
    have h4 := tm_lt (m + 1)
    omega

lemma inS_4 (k : ℕ) : inS (4 * k) ↔ tm k = 1 := by
  unfold inS
  rw [b0, b1, b2, b3]
  have := tm_lt k
  omega

lemma inS_41 (k : ℕ) : ¬ inS (4 * k + 1) := by
  unfold inS
  rw [b1, show 4 * k + 1 + 1 = 4 * k + 2 by ring, b2]
  have := tm_lt k
  omega

lemma inS_42 (k : ℕ) : inS (4 * k + 2) ↔ tm k = 0 ∧ tm (k + 1) = 0 := by
  unfold inS
  rw [b2, show 4 * k + 2 + 1 = 4 * k + 3 by ring, b3, show 4 * k + 2 + 2 = 4 * k + 4 by ring, b4,
    show 4 * k + 2 + 3 = 4 * k + 5 by ring, b5]
  have := tm_lt k
  have := tm_lt (k + 1)
  omega

lemma inS_43 (k : ℕ) : ¬ inS (4 * k + 3) := by
  unfold inS
  rw [b3, show 4 * k + 3 + 1 = 4 * k + 4 by ring, b4, show 4 * k + 3 + 2 = 4 * k + 5 by ring, b5]
  have := tm_lt k
  have := tm_lt (k + 1)
  omega

lemma tail_iff (i : ℕ) : tail i ↔ (1 ≤ i ∧ inS (i - 1)) ∨ (2 ≤ i ∧ inS (i - 2)) ∨
    (3 ≤ i ∧ inS (i - 3)) := by
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    have : i = j + 1 ∨ i = j + 2 ∨ i = j + 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl ⟨by omega, by simpa using h3⟩
    · exact Or.inr (Or.inl ⟨by omega, by simpa using h3⟩)
    · exact Or.inr (Or.inr ⟨by omega, by simpa using h3⟩)
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨i - 1, by omega, by omega, h'⟩
    · exact ⟨i - 2, by omega, by omega, h'⟩
    · exact ⟨i - 3, by omega, by omega, h'⟩

/-- block `k` is the second letter of a `00` run -/
def Z2 (k : ℕ) : Prop := 1 ≤ k ∧ tm (k - 1) = 0 ∧ tm k = 0

/-- block `k` is the first letter of a `00` run -/
def Z1 (k : ℕ) : Prop := tm k = 0 ∧ tm (k + 1) = 0

lemma inS_prev2 (k : ℕ) (hk : 1 ≤ k) : inS (4 * k - 2) ↔ tm (k - 1) = 0 ∧ tm k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show 4 * (m + 1) - 2 = 4 * m + 2 by omega, inS_42]
  simp

lemma tail_40 (k : ℕ) : tail (4 * k) ↔ Z2 k := by
  rw [tail_iff]
  unfold Z2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (m + 1) - 1 = 4 * m + 3 by omega, show 4 * (m + 1) - 2 = 4 * m + 2 by omega,
      show 4 * (m + 1) - 3 = 4 * m + 1 by omega, inS_42]
    simp only [inS_43, inS_41, and_false, false_or, or_false, Nat.add_sub_cancel]
    constructor
    · rintro ⟨_, h⟩; exact ⟨by omega, h⟩
    · rintro ⟨_, h⟩; exact ⟨by omega, h⟩

lemma tail_41 (k : ℕ) : tail (4 * k + 1) ↔ Z2 k ∨ tm k = 1 := by
  rw [tail_iff]
  unfold Z2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 := inS_4 0
    simp only [mul_zero] at h0
    simp
    exact h0
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (m + 1) + 1 - 1 = 4 * (m + 1) by omega,
      show 4 * (m + 1) + 1 - 2 = 4 * m + 3 by omega,
      show 4 * (m + 1) + 1 - 3 = 4 * m + 2 by omega, inS_42, inS_4]
    simp only [inS_43, and_false, false_or, Nat.add_sub_cancel]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact Or.inr h
      · exact Or.inl ⟨by omega, h⟩
    · rintro (⟨_, h⟩ | h)
      · exact Or.inr ⟨by omega, h⟩
      · exact Or.inl ⟨by omega, h⟩

lemma tail_42 (k : ℕ) : tail (4 * k + 2) ↔ tm k = 1 := by
  rw [tail_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 := inS_4 0
    have h1 := inS_41 0
    simp only [mul_zero, zero_add] at h0 h1
    simp
    constructor
    · rintro (h | h)
      · exact absurd h h1
      · exact h0.1 h
    · intro h; exact Or.inr (h0.2 h)
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (m + 1) + 2 - 1 = 4 * (m + 1) + 1 by omega,
      show 4 * (m + 1) + 2 - 2 = 4 * (m + 1) by omega,
      show 4 * (m + 1) + 2 - 3 = 4 * m + 3 by omega, inS_4]
    simp only [inS_41, inS_43, and_false, false_or, or_false]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩

lemma tail_43 (k : ℕ) : tail (4 * k + 3) ↔ tm k = 1 ∨ Z1 k := by
  rw [tail_iff]
  unfold Z1
  rw [show 4 * k + 3 - 1 = 4 * k + 2 by omega, show 4 * k + 3 - 2 = 4 * k + 1 by omega,
    show 4 * k + 3 - 3 = 4 * k by omega, inS_42, inS_4]
  simp only [inS_41, and_false, false_or]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr ⟨by omega, h⟩
    · exact Or.inl ⟨by omega, h⟩

/-- Thue-Morse positions that produce a `1` in the transformed word. -/
def ONE (i : ℕ) : Prop := keep i ∧ letter i = 1

lemma letter_eq (i : ℕ) : letter i = 1 ↔ ¬ inS i ∧ tm i = 1 := by
  unfold letter
  split_ifs with h <;> simp [h]

lemma one_40 (k : ℕ) : ¬ ONE (4 * k) := by
  rintro ⟨_, h⟩
  rw [letter_eq, inS_4, b0] at h
  exact h.1 h.2

lemma one_41 (k : ℕ) : ONE (4 * k + 1) ↔ tm k = 0 ∧ ¬ Z2 k := by
  unfold ONE keep
  rw [letter_eq, tail_41, b1]
  simp only [inS_41, not_false_eq_true, true_and, not_or]
  have := tm_lt k
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨by omega, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2, by omega⟩, by omega⟩

lemma one_42 (k : ℕ) : ONE (4 * k + 2) ↔ tm k = 0 ∧ tm (k + 1) = 1 := by
  unfold ONE keep
  rw [letter_eq, tail_42, b2, inS_42]
  have := tm_lt k
  have := tm_lt (k + 1)
  constructor
  · rintro ⟨_, h1, h2⟩; omega
  · rintro ⟨h1, h2⟩; refine ⟨by omega, by omega, by omega⟩

lemma one_43 (k : ℕ) : ¬ ONE (4 * k + 3) := by
  rintro ⟨h1, h2⟩
  rw [letter_eq, b3] at h2
  exact h1 ((tail_43 k).2 (Or.inl h2.2))


open Classical

lemma keep_40 (k : ℕ) : keep (4 * k) ↔ ¬ Z2 k := by
  unfold keep; rw [tail_40]

lemma keep_41 (k : ℕ) : keep (4 * k + 1) ↔ ¬ Z2 k ∧ tm k = 0 := by
  unfold keep; rw [tail_41]
  have := tm_lt k
  constructor
  · intro h
    refine ⟨fun h' => h (Or.inl h'), ?_⟩
    by_contra h''
    exact h (Or.inr (by omega))
  · rintro ⟨h1, h2⟩ (h | h)
    · exact h1 h
    · omega

lemma keep_42 (k : ℕ) : keep (4 * k + 2) ↔ tm k = 0 := by
  unfold keep; rw [tail_42]
  have := tm_lt k
  omega

lemma keep_43 (k : ℕ) : keep (4 * k + 3) ↔ tm k = 0 ∧ ¬ Z1 k := by
  unfold keep; rw [tail_43]
  have := tm_lt k
  constructor
  · intro h
    refine ⟨?_, fun h' => h (Or.inr h')⟩
    by_contra h'
    exact h (Or.inl (by omega))
  · rintro ⟨h1, h2⟩ (h | h)
    · omega
    · exact h2 h

lemma one_40' (k : ℕ) : ONE (4 * k) ↔ False := ⟨one_40 k, False.elim⟩
lemma one_43' (k : ℕ) : ONE (4 * k + 3) ↔ False := ⟨one_43 k, False.elim⟩

lemma no_run' (k : ℕ) (hk : 1 ≤ k) : ¬ (tm (k - 1) = tm k ∧ tm k = tm (k + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have := no_run m
  simpa using this

lemma countQ (i : ℕ) :
    Nat.count (fun k => bval k = 1) (Nat.count keep i) = Nat.count ONE i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.count_succ keep, Nat.count_succ ONE]
    by_cases hk : keep i
    · rw [if_pos hk, Nat.count_succ, ih]
      have hb : bval (Nat.count keep i) = letter i := by
        unfold bval; rw [Nat.nth_count hk]
      by_cases h : letter i = 1
      · have h1 : ONE i := ⟨hk, h⟩
        rw [if_pos (by rw [hb]; exact h), if_pos h1]
      · have h1 : ¬ ONE i := fun h' => h h'.2
        rw [if_neg (by rw [hb]; exact h), if_neg h1]
    · have h1 : ¬ ONE i := fun h' => hk h'.1
      rw [if_neg hk, if_neg h1, add_zero, add_zero, ih]

lemma one_of_zero (k : ℕ) (h : tm k = 0) : ONE (4 * k + 1) ∨ ONE (4 * k + 2) := by
  rw [one_41, one_42]
  by_cases hz : Z2 k
  · right
    refine ⟨h, ?_⟩
    obtain ⟨hk, h1, _⟩ := hz
    have := no_run' k hk
    have := tm_lt (k + 1)
    omega
  · left; exact ⟨h, hz⟩

lemma ONE_inf : (setOf ONE).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hz : tm (2 * N) = 0 ∨ tm (2 * N + 1) = 0 := by
    rw [tm_even, tm_odd]; have := tm_lt N; omega
  rcases hz with h | h
  · rcases one_of_zero _ h with h' | h'
    · exact ⟨_, h', by omega⟩
    · exact ⟨_, h', by omega⟩
  · rcases one_of_zero _ h with h' | h'
    · exact ⟨_, h', by omega⟩
    · exact ⟨_, h', by omega⟩

lemma a_eq (n : ℕ) : a n = Nat.count keep (Nat.nth ONE (n - 1)) + 1 := by
  unfold a
  congr 1
  have hx : ONE (Nat.nth ONE (n - 1)) := Nat.nth_mem_of_infinite ONE_inf _
  have hQ : bval (Nat.count keep (Nat.nth ONE (n - 1))) = 1 := by
    unfold bval; rw [Nat.nth_count hx.1]; exact hx.2
  have hc : Nat.count (fun k => bval k = 1) (Nat.count keep (Nat.nth ONE (n - 1))) = n - 1 := by
    rw [countQ, Nat.count_nth_of_infinite ONE_inf]
  conv_lhs => rw [← hc]
  exact Nat.nth_count (p := fun k => bval k = 1) hQ

lemma cs (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    Nat.count p (n + 1) = Nat.count p n + if p n then 1 else 0 := Nat.count_succ p n

lemma cs4 (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    Nat.count p (4 * (k + 1)) = Nat.count p (4 * k + 3) + if p (4 * k + 3) then 1 else 0 := by
  rw [show 4 * (k + 1) = 4 * k + 3 + 1 by ring]; exact Nat.count_succ p _

lemma c1 (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    Nat.count p (4 * k + 1) = Nat.count p (4 * k) + if p (4 * k) then 1 else 0 := cs p _
lemma c2 (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    Nat.count p (4 * k + 2) = Nat.count p (4 * k + 1) + if p (4 * k + 1) then 1 else 0 := cs p _
lemma c3 (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    Nat.count p (4 * k + 3) = Nat.count p (4 * k + 2) + if p (4 * k + 2) then 1 else 0 := cs p _

lemma k11 (k : ℕ) : k + 1 + 1 = k + 2 := rfl
lemma k21 (k : ℕ) : k + 2 + 1 = k + 3 := rfl
lemma k12 (k : ℕ) : k + 1 + 2 = k + 3 := rfl

lemma sp (p : ℕ → Prop) [DecidablePred p] {n m : ℕ} (hm : m = n + 1) (h : p n) :
    Nat.count p m = Nat.count p n + 1 := by
  subst hm; rw [Nat.count_succ, if_pos h]

lemma sn (p : ℕ → Prop) [DecidablePred p] {n m : ℕ} (hm : m = n + 1) (h : ¬ p n) :
    Nat.count p m = Nat.count p n := by
  subst hm; rw [Nat.count_succ, if_neg h, add_zero]

/-- the gap from one `1` to the next -/
lemma gap (x : ℕ) (hx : ONE x) : ∃ y, ONE y ∧ Nat.count ONE y = Nat.count ONE x + 1 ∧
    ((Nat.count keep y : ℤ) - Nat.count keep x) ∈ ({1, 2, 4, 5} : Set ℤ) := by
  have hxk : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
  set k := x / 4
  have hr : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have t0 := tm_lt k
  have t1 := tm_lt (k + 1)
  have t2 := tm_lt (k + 2)
  have t3 := tm_lt (k + 3)
  have r0 := no_run k
  have r1 := no_run (k + 1)
  rw [k11, k12] at r1
  interval_cases hm : x % 4
  · rw [hxk] at hx; exact absurd hx (one_40 k)
  · rw [hxk] at hx ⊢
    have hx' := (one_41 k).1 hx
    rcases (show tm (k + 1) = 1 ∨ tm (k + 1) = 0 by omega) with h1 | h1
    · refine ⟨4 * k + 2, (one_42 k).2 ⟨hx'.1, h1⟩, ?_, ?_⟩
      · rw [c2 ONE k, if_pos hx]
      · rw [c2 keep k, if_pos hx.1]; push_cast; simp
    · have h2 : tm (k + 2) = 1 := by omega
      have hy : ONE (4 * (k + 1) + 2) := (one_42 (k + 1)).2 ⟨h1, h2⟩
      refine ⟨4 * (k + 1) + 2, hy, ?_, ?_⟩
      · have e1 := c2 ONE k
        have e2 := c3 ONE k
        have e3 := cs4 ONE k
        have e4 := c1 ONE (k + 1)
        have e5 := c2 ONE (k + 1)
        rw [if_pos hx] at e1
        simp only [one_41, one_42, one_40', one_43', Z2, Z1, Nat.add_sub_cancel, k11] at e2 e3 e4 e5
        simp only [hx'.1, h1, h2] at e2 e3 e4 e5
        simp at e2 e3 e4 e5
        omega
      · have e1 := c2 keep k
        have e2 := c3 keep k
        have e3 := cs4 keep k
        have e4 := c1 keep (k + 1)
        have e5 := c2 keep (k + 1)
        rw [if_pos hx.1] at e1
        simp only [keep_40, keep_41, keep_42, keep_43, Z2, Z1, Nat.add_sub_cancel, k11] at e2 e3 e4 e5
        simp only [hx'.1, h1, h2] at e2 e3 e4 e5
        simp at e2 e3 e4 e5
        have : ((Nat.count keep (4 * (k + 1) + 2) : ℤ) - Nat.count keep (4 * k + 1)) = 2 := by
          omega
        rw [this]; simp
  · rw [hxk] at hx ⊢
    have hx' := (one_42 k).1 hx
    rcases (show tm (k + 2) = 0 ∨ tm (k + 2) = 1 by omega) with h2 | h2
    · have hy : ONE (4 * (k + 2) + 1) := (one_41 (k + 2)).2 ⟨h2, fun h => by
        obtain ⟨_, h', _⟩ := h; simp at h'; omega⟩
      refine ⟨4 * (k + 2) + 1, hy, ?_, ?_⟩
      · have e1 := c3 ONE k
        have e2 := cs4 ONE k
        have e3 := c1 ONE (k + 1)
        have e4 := c2 ONE (k + 1)
        have e5 := c3 ONE (k + 1)
        have e6 := cs4 ONE (k + 1)
        have e7 := c1 ONE (k + 2)
        rw [if_pos hx] at e1
        rw [k11] at e6
        simp only [one_41, one_42, one_40', one_43', Z2, Z1, Nat.add_sub_cancel, k11, k21, k12] at e2 e3 e4 e5 e6 e7
        simp only [hx'.1, hx'.2, h2] at e2 e3 e4 e5 e6 e7
        simp at e2 e3 e4 e5 e6 e7
        omega
      · have s1 : Nat.count keep (4 * k + 3) = Nat.count keep (4 * k + 2) + 1 :=
          sp keep (by ring) ((keep_42 k).2 hx'.1)
        have s2 : Nat.count keep (4 * (k + 1)) = Nat.count keep (4 * k + 3) + 1 :=
          sp keep (by ring) ((keep_43 k).2 ⟨hx'.1, fun h => by unfold Z1 at h; omega⟩)
        have s3 : Nat.count keep (4 * (k + 1) + 1) = Nat.count keep (4 * (k + 1)) + 1 :=
          sp keep (by ring) ((keep_40 (k + 1)).2 (fun h => by unfold Z2 at h; omega))
        have s4 : Nat.count keep (4 * (k + 1) + 2) = Nat.count keep (4 * (k + 1) + 1) :=
          sn keep (by ring) (fun h => absurd ((keep_41 (k + 1)).1 h).2 (by omega))
        have s5 : Nat.count keep (4 * (k + 1) + 3) = Nat.count keep (4 * (k + 1) + 2) :=
          sn keep (by ring) (fun h => absurd ((keep_42 (k + 1)).1 h) (by omega))
        have s6 : Nat.count keep (4 * (k + 2)) = Nat.count keep (4 * (k + 1) + 3) :=
          sn keep (by ring) (fun h => absurd ((keep_43 (k + 1)).1 h).1 (by omega))
        have s7 : Nat.count keep (4 * (k + 2) + 1) = Nat.count keep (4 * (k + 2)) + 1 :=
          sp keep (by ring) ((keep_40 (k + 2)).2 (fun h => by
            unfold Z2 at h; obtain ⟨_, h', _⟩ := h
            rw [show k + 2 - 1 = k + 1 by omega] at h'; omega))
        have : ((Nat.count keep (4 * (k + 2) + 1) : ℤ) - Nat.count keep (4 * k + 2)) = 4 := by
          omega
        rw [this]; simp
    · have h3 : tm (k + 3) = 0 := by omega
      have hy : ONE (4 * (k + 3) + 1) := (one_41 (k + 3)).2 ⟨h3, fun h => by
        obtain ⟨_, h', _⟩ := h; simp at h'; omega⟩
      refine ⟨4 * (k + 3) + 1, hy, ?_, ?_⟩
      · have e1 := c3 ONE k
        have e2 := cs4 ONE k
        have e3 := c1 ONE (k + 1)
        have e4 := c2 ONE (k + 1)
        have e5 := c3 ONE (k + 1)
        have e6 := cs4 ONE (k + 1)
        have e7 := c1 ONE (k + 2)
        have e8 := c2 ONE (k + 2)
        have e9 := c3 ONE (k + 2)
        have e10 := cs4 ONE (k + 2)
        have e11 := c1 ONE (k + 3)
        rw [if_pos hx] at e1
        rw [k11] at e6
        rw [k21] at e10
        simp only [one_41, one_42, one_40', one_43', Z2, Z1, Nat.add_sub_cancel, k11, k21, k12] at e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
        simp only [hx'.1, hx'.2, h2, h3] at e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
        simp at e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
        omega
      · have s1 : Nat.count keep (4 * k + 3) = Nat.count keep (4 * k + 2) + 1 :=
          sp keep (by ring) ((keep_42 k).2 hx'.1)
        have s2 : Nat.count keep (4 * (k + 1)) = Nat.count keep (4 * k + 3) + 1 :=
          sp keep (by ring) ((keep_43 k).2 ⟨hx'.1, fun h => by unfold Z1 at h; omega⟩)
        have s3 : Nat.count keep (4 * (k + 1) + 1) = Nat.count keep (4 * (k + 1)) + 1 :=
          sp keep (by ring) ((keep_40 (k + 1)).2 (fun h => by unfold Z2 at h; omega))
        have s4 : Nat.count keep (4 * (k + 1) + 2) = Nat.count keep (4 * (k + 1) + 1) :=
          sn keep (by ring) (fun h => absurd ((keep_41 (k + 1)).1 h).2 (by omega))
        have s5 : Nat.count keep (4 * (k + 1) + 3) = Nat.count keep (4 * (k + 1) + 2) :=
          sn keep (by ring) (fun h => absurd ((keep_42 (k + 1)).1 h) (by omega))
        have s6 : Nat.count keep (4 * (k + 2)) = Nat.count keep (4 * (k + 1) + 3) :=
          sn keep (by ring) (fun h => absurd ((keep_43 (k + 1)).1 h).1 (by omega))
        have s7 : Nat.count keep (4 * (k + 2) + 1) = Nat.count keep (4 * (k + 2)) + 1 :=
          sp keep (by ring) ((keep_40 (k + 2)).2 (fun h => by
            unfold Z2 at h; obtain ⟨_, h', _⟩ := h
            rw [show k + 2 - 1 = k + 1 by omega] at h'; omega))
        have s8 : Nat.count keep (4 * (k + 2) + 2) = Nat.count keep (4 * (k + 2) + 1) :=
          sn keep (by ring) (fun h => absurd ((keep_41 (k + 2)).1 h).2 (by omega))
        have s9 : Nat.count keep (4 * (k + 2) + 3) = Nat.count keep (4 * (k + 2) + 2) :=
          sn keep (by ring) (fun h => absurd ((keep_42 (k + 2)).1 h) (by omega))
        have s10 : Nat.count keep (4 * (k + 3)) = Nat.count keep (4 * (k + 2) + 3) :=
          sn keep (by ring) (fun h => absurd ((keep_43 (k + 2)).1 h).1 (by omega))
        have s11 : Nat.count keep (4 * (k + 3) + 1) = Nat.count keep (4 * (k + 3)) + 1 :=
          sp keep (by ring) ((keep_40 (k + 3)).2 (fun h => by
            unfold Z2 at h; obtain ⟨_, h', _⟩ := h
            rw [show k + 3 - 1 = k + 2 by omega] at h'; omega))
        have : ((Nat.count keep (4 * (k + 3) + 1) : ℤ) - Nat.count keep (4 * k + 2)) = 5 := by
          omega
        rw [this]; simp
  · rw [hxk] at hx; exact absurd hx (one_43 k)

noncomputable def O1 (K : ℕ) : ℕ := Nat.count (fun k => tm k = 1) K
noncomputable def D (K : ℕ) : ℕ := Nat.count Z1 K
noncomputable def E (M : ℕ) : ℕ := Nat.count (fun m => tm m = 1 ∧ tm (m + 1) = 0) M

lemma O1_even (m : ℕ) : O1 (2 * m) = m := by
  induction m with
  | zero => simp [O1]
  | succ m ih =>
    have e1 := cs (fun k => tm k = 1) (2 * m)
    have e2 := cs (fun k => tm k = 1) (2 * m + 1)
    unfold O1 at *
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, e2, e1, ih]
    simp only [tm_even, tm_odd]
    have := tm_lt m
    split_ifs <;> omega

lemma O1_bound (K : ℕ) : K ≤ 2 * O1 K + 1 ∧ 2 * O1 K ≤ K + 1 := by
  rcases Nat.even_or_odd' K with ⟨m, rfl | rfl⟩
  · rw [O1_even]; omega
  · have e := cs (fun k => tm k = 1) (2 * m)
    unfold O1 at *
    rw [e, show Nat.count (fun k => tm k = 1) (2 * m) = m from O1_even m]
    split_ifs <;> omega

lemma D_even (M : ℕ) : D (2 * M) = E M := by
  induction M with
  | zero => simp [D, E]
  | succ M ih =>
    have e1 := cs Z1 (2 * M)
    have e2 := cs Z1 (2 * M + 1)
    have f := cs (fun m => tm m = 1 ∧ tm (m + 1) = 0) M
    unfold D E at *
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, e2, e1, ih, f]
    simp only [Z1, show 2 * M + 1 + 1 = 2 * (M + 1) by ring, tm_even, tm_odd]
    have := tm_lt M
    have := tm_lt (M + 1)
    split_ifs <;> omega

lemma E_even (J : ℕ) : E (2 * J) = O1 J + D J := by
  induction J with
  | zero => simp [D, E, O1]
  | succ J ih =>
    have e1 := cs (fun m => tm m = 1 ∧ tm (m + 1) = 0) (2 * J)
    have e2 := cs (fun m => tm m = 1 ∧ tm (m + 1) = 0) (2 * J + 1)
    have f1 := cs (fun k => tm k = 1) J
    have f2 := cs Z1 J
    unfold D E O1 at *
    rw [show 2 * (J + 1) = 2 * J + 1 + 1 by ring, e2, e1, ih, f1, f2]
    have t0 : tm (2 * J) = tm J := tm_even J
    have t1 : tm (2 * J + 1) = 1 - tm J := tm_odd J
    have t2 : tm (2 * J + 1 + 1) = tm (J + 1) := by
      rw [show 2 * J + 1 + 1 = 2 * (J + 1) by ring]; exact tm_even _
    simp only [Z1, t0, t1, t2]
    have := tm_lt J
    have := tm_lt (J + 1)
    rcases (show tm J = 0 ∨ tm J = 1 by omega) with h | h <;>
    rcases (show tm (J + 1) = 0 ∨ tm (J + 1) = 1 by omega) with h' | h' <;>
    simp [h, h'] <;> omega

lemma D_four (J : ℕ) : D (4 * J) = O1 J + D J := by
  rw [show 4 * J = 2 * (2 * J) by ring, D_even, E_even]

lemma D_le (a b : ℕ) : D a ≤ D (a + b) ∧ D (a + b) ≤ D a + b := by
  unfold D
  rw [Nat.count_add]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.count_le _) _⟩

noncomputable def G (K : ℕ) : ℤ := 6 * (D K : ℤ) - K

lemma G_step (K : ℕ) : |G K| ≤ |G (K / 4)| + 21 := by
  have hK : K = 4 * (K / 4) + K % 4 := (Nat.div_add_mod K 4).symm
  set J := K / 4
  have hr : K % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h1 := D_le (4 * J) (K % 4)
  rw [← hK] at h1
  have h2 := D_four J
  have h3 := O1_bound J
  have a1 := le_abs_self (G J)
  have a2 := neg_abs_le (G J)
  unfold G at *
  have c1 : (D K : ℤ) ≤ D (4 * J) + (K % 4 : ℕ) := by exact_mod_cast h1.2
  have c2 : (D (4 * J) : ℤ) ≤ D K := by exact_mod_cast h1.1
  have c3 : (D (4 * J) : ℤ) = O1 J + D J := by exact_mod_cast h2
  have c4 : (J : ℤ) ≤ 2 * O1 J + 1 := by exact_mod_cast h3.1
  have c5 : 2 * (O1 J : ℤ) ≤ J + 1 := by exact_mod_cast h3.2
  have c6 : (K : ℤ) = 4 * J + (K % 4 : ℕ) := by exact_mod_cast hK
  have c7 : ((K % 4 : ℕ) : ℤ) < 4 := by exact_mod_cast hr
  have c8 : (0 : ℤ) ≤ ((K % 4 : ℕ) : ℤ) := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma G_iter (K j : ℕ) : |G K| ≤ |G (K / 4 ^ j)| + 21 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := G_step (K / 4 ^ j)
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at this
    push_cast
    linarith

lemma G_base (M : ℕ) : |G M| ≤ 5 * M := by
  have h : D M ≤ M := Nat.count_le _
  unfold G
  rw [abs_le]
  have : (D M : ℤ) ≤ M := by exact_mod_cast h
  have : (0 : ℤ) ≤ D M := by positivity
  constructor <;> linarith

lemma G_bound (K j : ℕ) : |G K| ≤ 5 * ((K / 4 ^ j : ℕ) : ℤ) + 21 * j := by
  have := G_iter K j
  have := G_base (K / 4 ^ j)
  linarith

lemma ite_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℕ) else 0) = if Q then 1 else 0 := if_congr h rfl rfl

noncomputable def KC (K : ℕ) : ℕ := Nat.count keep (4 * K)
noncomputable def OC (K : ℕ) : ℕ := Nat.count ONE (4 * K)

lemma block_step (p : ℕ → Prop) [DecidablePred p] (K : ℕ) :
    Nat.count p (4 * (K + 1)) = Nat.count p (4 * K) + ((if p (4 * K) then 1 else 0) +
      (if p (4 * K + 1) then 1 else 0) + (if p (4 * K + 2) then 1 else 0) +
      (if p (4 * K + 3) then 1 else 0)) := by
  have e1 := cs p (4 * K)
  have e2 := cs p (4 * K + 1)
  have e3 := cs p (4 * K + 2)
  have e4 := cs4 p K
  rw [e4, e3, e2, e1]
  ring

lemma block_nat (K : ℕ) : 3 * OC K + 3 * O1 K + 3 * D K =
    KC K + 2 * K + (if Z2 K then 1 else 0) := by
  induction K with
  | zero => simp [OC, KC, O1, D, Z2]
  | succ K ih =>
    have eo := block_step ONE K
    have ek := block_step keep K
    have f1 := cs (fun k => tm k = 1) K
    have f2 := cs Z1 K
    unfold OC KC O1 D at *
    rw [eo, ek, f1, f2]
    have hz : Z2 (K + 1) ↔ Z1 K := by
      unfold Z2 Z1; simp
    rw [ite_iff hz, ite_iff (one_40' K), ite_iff (one_43' K), ite_iff (one_41 K),
      ite_iff (one_42 K), ite_iff (keep_40 K), ite_iff (keep_41 K), ite_iff (keep_42 K),
      ite_iff (keep_43 K)]
    have nr := no_run' K
    have h0 := tm_lt K
    have h1 := tm_lt (K + 1)
    have hm := tm_lt (K - 1)
    clear eo ek f1 f2
    simp only [Z1, Z2] at ih nr ⊢
    rcases (show tm K = 0 ∨ tm K = 1 by omega) with a | a <;>
    rcases (show tm (K + 1) = 0 ∨ tm (K + 1) = 1 by omega) with b | b <;>
    rcases (show tm (K - 1) = 0 ∨ tm (K - 1) = 1 by omega) with c | c <;>
    simp [a, b, c] at ih nr ⊢ <;> (try split_ifs at ih ⊢) <;> omega

lemma block_id (K : ℕ) : 3 * (OC K : ℤ) - KC K =
    2 * K - 3 * O1 K - 3 * D K + (if Z2 K then 1 else 0) := by
  have h := block_nat K
  split_ifs at h ⊢ <;> omega

lemma OC_ge (K : ℕ) : K ≤ OC K + O1 K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have eo := block_step ONE K
    have f1 := cs (fun k => tm k = 1) K
    unfold OC O1 at *
    rw [eo, f1]
    have := tm_lt K
    rcases (show tm K = 0 ∨ tm K = 1 by omega) with h | h
    · rcases one_of_zero K h with h' | h'
      · rw [if_pos h']
        split_ifs <;> omega
      · rw [if_pos h']
        split_ifs <;> omega
    · rw [if_pos h]
      split_ifs <;> omega

lemma key_int (n j : ℕ) (hn : 1 ≤ n) :
    2 * |(a n : ℤ) - 3 * n| ≤ 5 * (((2 * n) / 4 ^ j : ℕ) : ℤ) + 21 * j + 15 := by
  set x := Nat.nth ONE (n - 1) with hxdef
  have hx : ONE x := Nat.nth_mem_of_infinite ONE_inf _
  have hcx : Nat.count ONE x = n - 1 := Nat.count_nth_of_infinite ONE_inf _
  have ha := a_eq n
  rw [← hxdef] at ha
  have hxk : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
  set k := x / 4
  have hr : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  -- counts at `x` versus the block start `4 k`
  have hc : ∃ d1 d2 : ℕ, d1 ≤ 1 ∧ d2 ≤ 2 ∧ Nat.count ONE x = OC k + d1 ∧
      Nat.count keep x = KC k + d2 := by
    unfold OC KC
    interval_cases hm : x % 4
    · rw [hxk] at hx; exact absurd hx (one_40 k)
    · rw [hxk, cs ONE, cs keep, if_neg (one_40 k)]
      exact ⟨0, if keep (4 * k) then 1 else 0, by omega, by split_ifs <;> omega, by simp, rfl⟩
    · rw [hxk, show 4 * k + 2 = 4 * k + 1 + 1 by ring, cs ONE, cs keep, cs ONE (4 * k), cs keep (4 * k),
        if_neg (one_40 k)]
      refine ⟨if ONE (4 * k + 1) then 1 else 0,
        (if keep (4 * k) then 1 else 0) + (if keep (4 * k + 1) then 1 else 0), ?_, ?_, by ring, by ring⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
    · rw [hxk] at hx; exact absurd hx (one_43 k)
  obtain ⟨d1, d2, hd1, hd2, hc1, hc2⟩ := hc
  have hb := block_id k
  have hO := O1_bound k
  have hOC := OC_ge k
  have hG := G_bound k j
  unfold G at hG
  have hk2 : k ≤ 2 * n := by omega
  have hdiv : k / 4 ^ j ≤ 2 * n / 4 ^ j := Nat.div_le_div_right hk2
  have hdiv' : ((k / 4 ^ j : ℕ) : ℤ) ≤ ((2 * n / 4 ^ j : ℕ) : ℤ) := by exact_mod_cast hdiv
  rw [ha]
  have z1 : (0 : ℤ) ≤ (if Z2 k then 1 else 0) := by split_ifs <;> norm_num
  have z2 : (if Z2 k then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have q1 : (k : ℤ) ≤ 2 * O1 k + 1 := by exact_mod_cast hO.1
  have q2 : 2 * (O1 k : ℤ) ≤ k + 1 := by exact_mod_cast hO.2
  have q3 : ((n - 1 : ℕ) : ℤ) = OC k + d1 := by rw [← hcx]; exact_mod_cast hc1
  have q4 : ((Nat.count keep x : ℕ) : ℤ) = KC k + d2 := by exact_mod_cast hc2
  have q5 : ((n - 1 : ℕ) : ℤ) = n - 1 := by push_cast [Nat.cast_sub hn]; ring
  rw [Nat.cast_add, Nat.cast_one, q4]
  rw [abs_le] at hG
  rw [show ∀ t : ℤ, 2 * |t| = |2 * t| from fun t => by rw [abs_mul, abs_two], abs_le]
  constructor <;> linarith [hG.1, hG.2]

lemma limit : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds 3) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (20 / ε) (by norm_num : (1 : ℝ) < 4)
  refine ⟨Nat.ceil ((21 * j + 15) / ε) + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk := key_int n j hn1
  have hk' : (2 : ℝ) * |(a n : ℝ) - 3 * n| ≤ 5 * (((2 * n) / 4 ^ j : ℕ) : ℝ) + 21 * j + 15 := by
    have h := (Int.cast_le (R := ℝ)).mpr hk
    simp only [Int.cast_mul, Int.cast_add, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
      Int.cast_ofNat] at h
    linarith
  have hdiv : (((2 * n) / 4 ^ j : ℕ) : ℝ) ≤ (2 * n : ℝ) / 4 ^ j := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 4 ^ j)
    push_cast at this
    exact this
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  have hceil : (21 * j + 15) / ε < n := by
    have := Nat.le_ceil ((21 * j + 15) / ε)
    have : ((Nat.ceil ((21 * j + 15) / ε) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith
  rw [Real.dist_eq, show (a n : ℝ) / n - 3 = ((a n : ℝ) - 3 * n) / n by field_simp,
    abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  have e1 : (2 * n : ℝ) / 4 ^ j * 20 ≤ ε * (2 * n) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h4]
    have h20 : 20 < 4 ^ j * ε := by rw [div_lt_iff₀ hε] at hj; linarith
    have h2n : (0 : ℝ) ≤ 2 * n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h20.le h2n]
  have e2 : 21 * (j : ℝ) + 15 < ε * n := by
    rw [div_lt_iff₀ hε] at hceil; linarith
  nlinarith

end OMA.P284791

open Classical OMA.P284791 OMA.S_oeis_a284791 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284791.main := by
  refine ⟨?_, limit⟩
  intro n hn
  have hx : ONE (Nat.nth ONE (n - 2)) := Nat.nth_mem_of_infinite ONE_inf _
  obtain ⟨y, hy, hcy, hg⟩ := gap _ hx
  have hcx : Nat.count ONE (Nat.nth ONE (n - 2)) = n - 2 := Nat.count_nth_of_infinite ONE_inf _
  have hy' : Nat.nth ONE (n - 1) = y := by
    have : Nat.count ONE y = n - 1 := by rw [hcy, hcx]; omega
    rw [← this]; exact Nat.nth_count hy
  rw [a_eq n, a_eq (n - 1), hy', show n - 1 - 1 = n - 2 by omega]
  push_cast
  convert hg using 1
  ring
