import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1

-- Step Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R1
-- Credit: @psufka
-- H1 := ∀ n : ℕ, n % 4 = 2 → n ≤ 1000 →     ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l
--
-- Method: a Boolean squarefree test by trial division (sqfB), proved sound once, then a Boolean
-- search over l < 5 for every n ≤ 1000, evaluated by the kernel.

namespace OMAE11

/-- Trial division by squares: with fuel `f`, checks that no `m ≥ d` with `m * m ≤ n` has
`m * m ∣ n`. -/
def sqLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d =>
    if n < d * d then true else if n % (d * d) = 0 then false else sqLoop n f (d + 1)

theorem sqLoop_sound (n : ℕ) : ∀ f d : ℕ, sqLoop n f d = true →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m * m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d h
    simp [sqLoop] at h
  | succ f ih =>
    intro d h m hdm hmn hdvd
    rw [sqLoop] at h
    by_cases h1 : n < d * d
    · have h3 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : n % (d * d) = 0
      · rw [if_pos h2] at h
        exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with heq | hlt
        · subst heq
          exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hlt hmn hdvd

/-- Boolean squarefree test. -/
def sqfB (n : ℕ) : Bool := decide (0 < n) && sqLoop n n 2

theorem sqfB_sound {n : ℕ} (h : sqfB n = true) : Squarefree n := by
  simp only [sqfB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpos, hl⟩ := h
  intro x hx
  rw [Nat.isUnit_iff]
  by_contra hne
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    simp at hx
    omega
  have hx2 : 2 ≤ x := by omega
  exact sqLoop_sound n n 2 hl x hx2 (Nat.le_of_dvd hpos hx) hx

/-- Tries `l = L - 1, ..., 0`: is `n - 2 ^ l` positive and squarefree? -/
def findL (n : ℕ) : ℕ → Bool
  | 0 => false
  | l + 1 => (decide (2 ^ l < n) && sqfB (n - 2 ^ l)) || findL n l

theorem findL_sound (n : ℕ) : ∀ L : ℕ, findL n L = true →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  intro L
  induction L with
  | zero =>
    intro h
    simp [findL] at h
  | succ l ih =>
    intro h
    rw [findL, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨n - 2 ^ l, l, sqfB_sound h.2, (Nat.sub_add_cancel (Nat.le_of_lt h.1)).symm⟩
    · exact ih h

/-- All `n ≤ N` with `n % 4 = 2` have a witness `l < 5`. -/
def allOk : ℕ → Bool
  | 0 => true
  | n + 1 => (!(decide ((n + 1) % 4 = 2)) || findL (n + 1) 5) && allOk n

theorem allOk_sound : ∀ N : ℕ, allOk N = true → ∀ n : ℕ, n ≤ N → n % 4 = 2 →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  intro N
  induction N with
  | zero =>
    intro _ n hn h4
    omega
  | succ N ih =>
    intro h n hn h4
    rw [allOk, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases Nat.eq_or_lt_of_le hn with heq | hlt
    · subst heq
      rcases h.1 with h1 | h1
      · simp [h4] at h1
      · exact findL_sound _ _ h1
    · exact ih h.2 n (by omega) h4

theorem allOk_1000 : allOk 1000 = true := by decide +kernel

end OMAE11

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1.H1
  intro n h4 hn
  exact OMAE11.allOk_sound 1000 OMAE11.allOk_1000 n hn h4
