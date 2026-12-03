import OMAStatements.S_arxiv_2209_13571
import Mathlib

theorem OMA.p2 (q : ℕ) (hq : 5 ≤ q) : ∀ a b c d : ℕ, q ^ a ≠ q ^ b + q ^ c + q ^ d := by
  have h1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
  have h3 : 3 % q = 3 := Nat.mod_eq_of_lt (by omega)
  have hq0 : 0 < q := by omega
  intro a
  induction a with
  | zero =>
    intro b c d h
    have hb := Nat.one_le_pow b q hq0
    have hc := Nat.one_le_pow c q hq0
    have hd := Nat.one_le_pow d q hq0
    simp at h
    omega
  | succ a ih =>
    intro b c d h
    rcases b with _ | b <;> rcases c with _ | c <;> rcases d with _ | d
    all_goals first
      | (have := congrArg (· % q) h
         simp [Nat.add_mod, Nat.pow_succ, h1, h2, h3] at this; done)
      | (apply ih b c d
         have e : q * q ^ a = q * (q ^ b + q ^ c + q ^ d) := by
           simp only [pow_succ] at h; linarith
         exact Nat.eq_of_mul_eq_mul_left hq0 e)

theorem OMA.p1 (q : ℕ) (hq : 5 ≤ q) : ∀ a b c d : ℕ, q ^ a + q ^ b = q ^ c + q ^ d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
  have h3 : 3 % q = 3 := Nat.mod_eq_of_lt (by omega)
  have hq0 : 0 < q := by omega
  have hinj := Nat.pow_right_injective (show 2 ≤ q by omega)
  intro a
  induction a with
  | zero =>
    intro b c d h
    rcases b with _ | b <;> rcases c with _ | c <;> rcases d with _ | d
    all_goals first
      | (have := congrArg (· % q) h
         simp [Nat.add_mod, Nat.pow_succ, h1, h2, h3] at this; done)
      | (simp; done)
      | (have e := hinj (show q ^ (b+1) = q ^ (c+1) by simp at h; omega)
         simp at e; omega; done)
      | (have e := hinj (show q ^ (b+1) = q ^ (d+1) by simp at h; omega)
         simp at e; omega; done)
  | succ a ih =>
    intro b c d h
    rcases b with _ | b <;> rcases c with _ | c <;> rcases d with _ | d
    all_goals first
      | (have := congrArg (· % q) h
         simp [Nat.add_mod, Nat.pow_succ, h1, h2, h3] at this; done)
      | (have e := hinj (show q ^ (a+1) = q ^ (c+1) by simp at h; omega)
         simp at e; omega; done)
      | (have e := hinj (show q ^ (a+1) = q ^ (d+1) by simp at h; omega)
         simp at e; omega; done)
      | (have e : q * (q ^ a + q ^ b) = q * (q ^ c + q ^ d) := by
           simp only [pow_succ] at h; linarith
         have := ih b c d (Nat.eq_of_mul_eq_mul_left hq0 e)
         omega)

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_13571.main := by
  intro q hq a b c d
  refine ⟨⟨OMA.p1 q hq a b c d, ?_⟩, OMA.p2 q hq a b c d⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rfl
  · exact add_comm _ _
