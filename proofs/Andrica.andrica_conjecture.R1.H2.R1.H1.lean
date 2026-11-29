import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R1

-- Step Andrica.andrica_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Andrica.andrica_conjecture.R1.H2.R1
-- Credit: @circular-reference-101
-- H1 := ∀ x : ℕ, 2 ≤ x → x ≤ 1000 → ∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime

def OMA.allB (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | d + 1, a => OMA.allB f d a && OMA.allB f d (a + 2 ^ d)

theorem OMA.allB_spec (f : ℕ → Bool) (d a : ℕ) (h : OMA.allB f d a = true) :
    ∀ x, a ≤ x → x < a + 2 ^ d → f x = true := by
  induction d generalizing a with
  | zero =>
    intro x h1 h2
    have : x = a := by simp at h2; omega
    subst this
    exact h
  | succ d ih =>
    intro x h1 h2
    rw [OMA.allB, Bool.and_eq_true] at h
    have e : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hx : x < a + 2 ^ d
    · exact ih a h.1 x h1 hx
    · exact ih _ h.2 x (by omega) (by omega)

def OMA.test (p m : ℕ) : Bool := Nat.blt p (m * m) || !(Nat.beq (p % m) 0)

def OMA.checkL : ℕ → List ℕ → Bool
  | _, [] => true
  | x, w :: ws =>
    (Nat.blt 0 w && Nat.blt w x && OMA.allB (OMA.test (x * x + w)) 10 2) && OMA.checkL (x + 1) ws

theorem OMA.checkL_spec (l : List ℕ) (a : ℕ) (h : OMA.checkL a l = true) :
    ∀ x, a ≤ x → x < a + l.length →
      ∃ w, 0 < w ∧ w < x ∧ OMA.allB (OMA.test (x * x + w)) 10 2 = true := by
  induction l generalizing a with
  | nil => intro x h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro x h1 h2
    rw [OMA.checkL, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hw0, hw1⟩, hp⟩, hrest⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨w, by simpa [Nat.blt_eq] using hw0, by simpa [Nat.blt_eq] using hw1, hp⟩
    · exact ih (a + 1) hrest x hlt (by simp at h2; omega)

def OMA.wit : List ℕ := [
  1, 2, 1, 4, 1, 4, 3, 2, 1, 6, 5, 4, 1, 2, 1, 4, 7, 6, 1, 2, 3, 12, 1, 6, 1, 4, 3, 12, 7, 6, 7, 2, 7, 4, 1, 4, 3,
  2, 1, 12, 13, 12, 13, 2, 13, 4, 5, 10, 3, 8, 3, 10, 1, 12, 1, 2, 7, 10, 7, 6, 3, 20, 3, 4, 1, 4, 13, 22, 3, 10, 5, 4, 1, 14,
  3, 10, 5, 6, 21, 2, 9, 10, 1, 4, 15, 4, 9, 6, 1, 6, 3, 14, 1, 4, 5, 4, 9, 2, 7, 10, 23, 4, 15, 2, 3, 18, 13, 6, 1, 2, 3,
  12, 5, 4, 1, 2, 7, 12, 1, 12, 3, 2, 1, 4, 1, 10, 27, 8, 1, 6, 7, 18, 1, 4, 7, 4, 7, 12, 3, 8, 9, 28, 7, 6, 1, 2, 7, 28,
  1, 6, 13, 8, 3, 4, 1, 10, 3, 20, 1, 10, 5, 4, 7, 14, 25, 4, 5, 10, 1, 2, 3, 18, 17, 6, 1, 4, 3, 10, 1, 10, 25, 4, 1, 6, 7,
  12, 9, 8, 7, 12, 7, 4, 7, 14, 15, 12, 5, 6, 9, 22, 9, 4, 1, 18, 1, 4, 7, 10, 1, 10, 9, 8, 21, 4, 7, 4, 3, 2, 7, 6, 13, 10,
  1, 2, 33, 10, 7, 12, 1, 16, 7, 4, 11, 4, 1, 2, 15, 10, 1, 18, 3, 2, 3, 4, 5, 18, 3, 2, 1, 28, 17, 4, 37, 2, 1, 18, 5, 22, 1,
  20, 15, 22, 1, 4, 13, 4, 13, 6, 1, 12, 15, 2, 3, 4, 31, 4, 7, 8, 1, 16, 7, 18, 1, 8, 3, 4, 19, 16, 21, 10, 33, 4, 5, 12, 7, 2,
  3, 12, 1, 16, 25, 2, 3, 22, 1, 4, 9, 2, 37, 10, 23, 4, 1, 8, 3, 4, 17, 10, 7, 2, 3, 18, 11, 24, 1, 8, 15, 6, 7, 6, 9, 10, 21,
  12, 5, 22, 15, 20, 1, 12, 5, 10, 7, 2, 7, 4, 19, 42, 1, 2, 7, 24, 13, 6, 3, 4, 9, 22, 7, 16, 15, 2, 3, 16, 7, 10, 3, 2, 43, 12,
  5, 4, 7, 2, 21, 22, 13, 10, 7, 16, 7, 12, 1, 4, 1, 2, 7, 16, 11, 16, 25, 10, 15, 16, 1, 18, 3, 8, 1, 6, 7, 4, 7, 14, 1, 4, 7,
  28, 9, 16, 7, 10, 5, 18, 3, 2, 13, 12, 1, 16, 7, 2, 3, 4, 23, 4, 7, 2, 1, 6, 5, 18, 3, 4, 1, 10, 17, 16, 1, 2, 25, 22, 1, 6,
  13, 2, 9, 10, 19, 16, 7, 2, 7, 4, 5, 28, 3, 28, 19, 36, 5, 4, 1, 8, 1, 18, 7, 10, 1, 8, 3, 18, 1, 4, 25, 2, 25, 18, 31, 6, 9,
  4, 3, 6, 11, 4, 7, 16, 1, 12, 5, 24, 7, 4, 1, 22, 17, 16, 7, 2, 9, 4, 5, 18, 13, 4, 3, 18, 11, 6, 3, 2, 15, 6, 5, 10, 19, 16,
  7, 10, 23, 22, 3, 16, 31, 12, 17, 6, 9, 10, 3, 4, 5, 18, 1, 14, 9, 6, 19, 12, 3, 10, 1, 24, 37, 4, 13, 2, 7, 12, 5, 12, 3, 2, 1,
  24, 7, 28, 3, 2, 7, 22, 7, 12, 21, 20, 3, 6, 1, 16, 9, 2, 13, 16, 1, 4, 9, 8, 3, 22, 7, 18, 1, 8, 15, 18, 5, 12, 49, 10, 39, 4,
  1, 6, 45, 32, 7, 10, 7, 10, 3, 2, 13, 4, 7, 4, 9, 2, 7, 6, 13, 4, 15, 4, 3, 18, 13, 10, 3, 16, 3, 4, 5, 22, 3, 8, 9, 16, 19,
  10, 9, 14, 1, 16, 1, 12, 3, 16, 9, 18, 7, 12, 1, 46, 1, 22, 17, 6, 37, 2, 3, 12, 1, 18, 7, 8, 15, 12, 19, 36, 9, 4, 7, 4, 5, 4,
  3, 8, 7, 16, 17, 24, 1, 2, 3, 4, 7, 10, 1, 2, 9, 28, 11, 4, 1, 28, 7, 16, 1, 16, 7, 38, 3, 6, 1, 10, 7, 2, 1, 16, 35, 4, 1,
  16, 3, 4, 7, 6, 3, 2, 19, 4, 1, 12, 1, 4, 15, 12, 11, 22, 15, 8, 13, 16, 5, 30, 3, 16, 7, 6, 25, 18, 7, 8, 3, 18, 7, 16, 1, 8,
  13, 4, 7, 4, 3, 8, 7, 18, 1, 12, 3, 2, 7, 4, 5, 52, 33, 8, 1, 12, 19, 4, 1, 26, 13, 4, 5, 16, 3, 8, 25, 10, 11, 6, 3, 2, 25,
  6, 1, 18, 7, 8, 1, 4, 5, 4, 3, 8, 19, 16, 5, 12, 15, 4, 7, 40, 5, 22, 7, 22, 9, 28, 5, 4, 3, 2, 7, 10, 13, 22, 9, 4, 21, 18,
  1, 12, 3, 2, 39, 16, 29, 4, 13, 8, 1, 4, 7, 36, 7, 22, 15, 54, 5, 34, 3, 2, 13, 22, 13, 12, 15, 14, 3, 4, 11, 4, 15, 28, 9, 10, 5,
  4, 13, 8, 13, 22, 17, 6, 1, 16, 3, 22, 1, 24, 15, 2, 3, 10, 19, 30, 27, 58, 3, 24, 5, 18, 13, 8, 27, 12, 53, 4, 25, 2, 7, 34, 5, 6,
  1, 8, 3, 24, 23, 12, 13, 2, 43, 10, 13, 18, 9, 2, 21, 4, 1, 18, 13, 2, 1, 28, 7, 24, 3, 32, 15, 18, 5, 40, 1, 10, 9, 24, 17, 16, 37,
  32, 7, 6, 1, 16, 15, 2, 13, 4, 1, 28, 15, 8, 13, 6, 13, 12, 15, 4, 1, 28, 13, 6, 1, 40, 9, 4, 5, 6, 7, 2, 3, 10, 1, 18, 3, 4,
  7, 12, 1, 4, 7, 2, 3, 6, 19, 4, 31, 8, 7, 10, 19, 18, 19, 2, 9, 4, 7, 6, 1, 8, 3, 28, 7, 6, 19, 4, 15, 12, 5, 4, 7, 8, 3]

set_option maxRecDepth 100000 in
theorem OMA.wit_ok : OMA.checkL 2 OMA.wit = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.wit_len : OMA.wit.length = 999 := by
  decide +kernel

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R1.H1 := by
  intro x h2 hx
  obtain ⟨w, hw0, hw1, hp⟩ := OMA.checkL_spec _ _ OMA.wit_ok x h2 (by rw [OMA.wit_len]; omega)
  have h1 : x ^ 2 = x * x := pow_two x
  have h3 : x * (x + 1) = x * x + x := by ring
  refine ⟨x * x + w, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, ?_⟩
  have hbig : x * x + w ≤ 1001000 := by
    have : x * x ≤ 1000 * 1000 := Nat.mul_le_mul hx hx
    omega
  have h4 : 2 ≤ x * x := Nat.le_trans h2 (Nat.le_mul_self x)
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun m hm2 hms hdvd => ?_⟩
  rw [Nat.le_sqrt] at hms
  have hm : m < 1026 := by
    by_contra hc
    have : 1026 * 1026 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  have ht := OMA.allB_spec _ _ _ hp m hm2 (by omega)
  unfold OMA.test at ht
  rw [Nat.mod_eq_zero_of_dvd hdvd] at ht
  simp [Nat.blt_eq, Nat.beq] at ht
  omega
