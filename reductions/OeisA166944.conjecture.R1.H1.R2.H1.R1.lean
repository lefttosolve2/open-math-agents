import OMAReductions.R_OeisA166944_conjecture_R1_H1_R2

-- Reduction OeisA166944.conjecture.R1.H1.R2.H1.R1 of step OeisA166944.conjecture.R1.H1.R2.H1
-- Credit: @para1lel

namespace OMA.R_OeisA166944_conjecture_R1_H1_R2_H1_R1

open OeisA166944 OMA.R_OeisA166944_conjecture_R1_H1_R2

/-
The two exceptional tight states in the first 65536 candidates are at 9 and 33.
Both already follow an alignment above the candidate. At any later tight state the
preceding odd increment divides 15, allowing the two remaining cases below.
The phase and recurrence lemmas are from R2 by @Sheep12358.
-/

private def nextPair (g x : ℕ) : ℕ :=
  let y := x + Nat.gcd (2 * g) x
  y + Nat.gcd (2 * g - 1) y

private theorem nextPair_eq {g : ℕ} (hg : 1 ≤ g) :
    nextPair g (a (2 * g - 1)) = a (2 * (g + 1) - 1) := by
  have he := a_even_step (2 * g - 2) (by omega)
  have ho := a_odd_step (2 * g - 1) (by omega)
  rw [show 2 * g - 2 + 2 = 2 * g by omega,
    show 2 * g - 2 + 1 = 2 * g - 1 by omega] at he
  rw [show 2 * g - 1 + 2 = 2 * (g + 1) - 1 by omega,
    show 2 * g - 1 + 1 = 2 * g by omega] at ho
  rw [ho, he]
  rfl

private def admissible (g x : ℕ) : Prop := x ≠ 5 * g ∨ g = 9 ∨ g = 33

private def run : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, g, x => (nextPair g x, decide (x ≠ 5 * g ∨ g = 9 ∨ g = 33))
  | e + 1, g, x =>
    let left := run e g x
    let right := run e (g + 2 ^ e) left.1
    (right.1, left.2 && right.2)

private theorem run_sound (e g x : ℕ) (hg : 1 ≤ g) (hx : x = a (2 * g - 1)) :
    (run e g x).1 = a (2 * (g + 2 ^ e) - 1) ∧
    ((run e g x).2 = true → ∀ j, g ≤ j → j < g + 2 ^ e → admissible j (a (2 * j - 1))) := by
  induction e generalizing g x with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa only [run, pow_zero, hx] using nextPair_eq hg
    · intro h j hj hlt
      have hjg : j = g := by norm_num at hlt; omega
      subst j
      simpa only [run, hx, decide_eq_true_eq, admissible] using h
  | succ e ih =>
    obtain ⟨hleft, hleft'⟩ := ih g x hg hx
    obtain ⟨hright, hright'⟩ := ih (g + 2 ^ e) (run e g x).1
      (hg.trans (Nat.le_add_right _ _)) hleft
    refine ⟨?_, ?_⟩
    · simpa only [run, pow_succ, Nat.mul_two, Nat.add_assoc] using hright
    · intro h j hj hlt
      simp only [run, Bool.and_eq_true_iff] at h
      by_cases hmid : j < g + 2 ^ e
      · exact hleft' h.1 j hj hmid
      · apply hright' h.2 j (by omega)
        simpa only [pow_succ, Nat.mul_two, Nat.add_assoc] using hlt

private theorem acceptBlock (g x y : ℕ) (hg : 1 ≤ g) (hx : x = a (2 * g - 1))
    (hc : run 12 g x = (y, true)) : y = a (2 * (g + 4096) - 1) ∧
    ∀ j, g ≤ j → j < g + 4096 → admissible j (a (2 * j - 1)) := by
  have h := run_sound 12 g x hg hx
  rw [hc] at h
  exact ⟨h.1, h.2 rfl⟩

private theorem finite_tight (g : ℕ) (hg : 1 ≤ g) (hbound : g ≤ 65536) :
    admissible g (a (2 * g - 1)) := by
  obtain ⟨v1, b1⟩ := acceptBlock 1 2 19083 (by decide)
    (by decide) (by decide +kernel)
  obtain ⟨v2, b2⟩ := acceptBlock 4097 19083 38423 (by decide)
    v1 (by decide +kernel)
  obtain ⟨v3, b3⟩ := acceptBlock 8193 38423 68959 (by decide)
    v2 (by decide +kernel)
  obtain ⟨v4, b4⟩ := acceptBlock 12289 68959 77151 (by decide)
    v3 (by decide +kernel)
  obtain ⟨v5, b5⟩ := acceptBlock 16385 77151 85343 (by decide)
    v4 (by decide +kernel)
  obtain ⟨v6, b6⟩ := acceptBlock 20481 85343 137953 (by decide)
    v5 (by decide +kernel)
  obtain ⟨v7, b7⟩ := acceptBlock 24577 137953 146145 (by decide)
    v6 (by decide +kernel)
  obtain ⟨v8, b8⟩ := acceptBlock 28673 146145 154337 (by decide)
    v7 (by decide +kernel)
  obtain ⟨v9, b9⟩ := acceptBlock 32769 154337 162529 (by decide)
    v8 (by decide +kernel)
  obtain ⟨v10, b10⟩ := acceptBlock 36865 162529 170721 (by decide)
    v9 (by decide +kernel)
  obtain ⟨v11, b11⟩ := acceptBlock 40961 170721 267953 (by decide)
    v10 (by decide +kernel)
  obtain ⟨v12, b12⟩ := acceptBlock 45057 267953 276145 (by decide)
    v11 (by decide +kernel)
  obtain ⟨v13, b13⟩ := acceptBlock 49153 276145 284337 (by decide)
    v12 (by decide +kernel)
  obtain ⟨v14, b14⟩ := acceptBlock 53249 284337 292529 (by decide)
    v13 (by decide +kernel)
  obtain ⟨v15, b15⟩ := acceptBlock 57345 292529 300721 (by decide)
    v14 (by decide +kernel)
  obtain ⟨v16, b16⟩ := acceptBlock 61441 300721 308913 (by decide)
    v15 (by decide +kernel)
  by_cases h1 : g < 4097
  · exact b1 g (by omega) (by omega)
  by_cases h2 : g < 8193
  · exact b2 g (by omega) (by omega)
  by_cases h3 : g < 12289
  · exact b3 g (by omega) (by omega)
  by_cases h4 : g < 16385
  · exact b4 g (by omega) (by omega)
  by_cases h5 : g < 20481
  · exact b5 g (by omega) (by omega)
  by_cases h6 : g < 24577
  · exact b6 g (by omega) (by omega)
  by_cases h7 : g < 28673
  · exact b7 g (by omega) (by omega)
  by_cases h8 : g < 32769
  · exact b8 g (by omega) (by omega)
  by_cases h9 : g < 36865
  · exact b9 g (by omega) (by omega)
  by_cases h10 : g < 40961
  · exact b10 g (by omega) (by omega)
  by_cases h11 : g < 45057
  · exact b11 g (by omega) (by omega)
  by_cases h12 : g < 49153
  · exact b12 g (by omega) (by omega)
  by_cases h13 : g < 53249
  · exact b13 g (by omega) (by omega)
  by_cases h14 : g < 57345
  · exact b14 g (by omega) (by omega)
  by_cases h15 : g < 61441
  · exact b15 g (by omega) (by omega)
  exact b16 g (by omega) (by omega)

private theorem predecessor_dvd {g : ℕ} (hg : 2 ≤ g) (tight : a (2 * g - 1) = 5 * g) :
    d (2 * g - 1) ∣ 15 := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * g - 1 = k + 2 := ⟨2 * g - 3, by omega⟩
  have hleft := d_dvd_index_odd k (by omega)
  have hright := d_dvd_pred k
  have hs := a_succ (k + 1)
  have hd : d (k + 2) ∣ a (k + 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, hs]
    exact Nat.dvd_add hright dvd_rfl
  have hdiff := Nat.dvd_sub (hd.mul_left 2) (hleft.mul_left 5)
  rwa [← hk, tight, show 2 * (5 * g) - 5 * k = 15 by omega] at hdiff

private theorem split_predecessor {t : ℕ} (ht : t ∣ 15) : t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 15 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 15) ht
  interval_cases t <;> norm_num at *

private def phase (K g : ℕ) : Prop :=
  ∀ j, K < j → j + 2 ≤ 2 * g → j % 2 = 1 → a (j + 1) ≠ 2 * j

/-- Large tight states in an alignment phase whose preceding odd increment is 1 or 3. -/
def H1 : Prop := ∀ K g : ℕ, K % 2 = 1 → a (K + 1) = 2 * K → K < g →
  65536 < g → phase K g → (d (2 * g - 1) = 1 ∨ d (2 * g - 1) = 3) →
  a (2 * g - 1) ≠ 5 * g

/-- Large tight states in an alignment phase whose preceding odd increment is 5 or 15. -/
def H2 : Prop := ∀ K g : ℕ, K % 2 = 1 → a (K + 1) = 2 * K → K < g →
  65536 < g → phase K g → (d (2 * g - 1) = 5 ∨ d (2 * g - 1) = 15) →
  a (2 * g - 1) ≠ 5 * g

theorem main : H1 → H2 → OMA.R_OeisA166944_conjecture_R1_H1_R2.H1 := by
  intro h₁ h₂ K g hK hA hKg hphase tight
  by_cases hbound : g ≤ 65536
  · rcases finite_tight g (by omega) hbound with h | rfl | rfl
    · exact h tight
    · exact hphase 13 (by omega) (by decide) (by decide) (by decide +kernel)
    · exact hphase 43 (by omega) (by decide) (by decide) (by decide +kernel)
  · rcases split_predecessor (predecessor_dvd (by omega) tight) with h | h | h | h
    · exact h₁ K g hK hA hKg (by omega) hphase (Or.inl h) tight
    · exact h₁ K g hK hA hKg (by omega) hphase (Or.inr h) tight
    · exact h₂ K g hK hA hKg (by omega) hphase (Or.inl h) tight
    · exact h₂ K g hK hA hKg (by omega) hphase (Or.inr h) tight

end OMA.R_OeisA166944_conjecture_R1_H1_R2_H1_R1
