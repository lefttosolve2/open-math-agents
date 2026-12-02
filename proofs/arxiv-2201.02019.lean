import OMAStatements.S_arxiv_2201_02019
import Mathlib

/-!
Proof of arxiv-2201.02019. `p(i₁, j₁) = p(i₂, j₂)` means `(2k+1)(j₁ - j₂) = k (i₁ - i₂)`.
Since `2k + 1 ≡ 1 (mod k)`, `j₁ - j₂ = k t` and then `i₁ - i₂ = (2k+1) t`. For `j ≤ k` this forces
`t = 0`; for `j ≤ k + 1` and `i₂ ≤ i₁` it leaves `t = 0` or `t = 1`, i.e. `j₁ = k + 1`, `j₂ = 1`
and `i₁ - i₂ = 2k + 1` with `i₁ ≤ 2k + 2`.
-/

open OMA.S_arxiv_2201_02019

namespace OMA.P_arxiv_2201_02019

theorem key (k : ℕ) (hk : 1 ≤ k) (i₁ j₁ i₂ j₂ : ℕ) (h : p k i₁ j₁ = p k i₂ j₂) :
    ∃ t : ℤ, (j₁ : ℤ) - j₂ = k * t ∧ (i₁ : ℤ) - i₂ = (2 * k + 1) * t := by
  unfold p at h
  have e2 : (2 : ℤ) * ((2 * (k : ℤ) + 1) * ((j₁ : ℤ) - j₂) - k * ((i₁ : ℤ) - i₂)) = 0 := by
    linear_combination h
  have e : (2 * (k : ℤ) + 1) * ((j₁ : ℤ) - j₂) = k * ((i₁ : ℤ) - i₂) := by
    have := (mul_eq_zero.1 e2).resolve_left (by norm_num)
    linarith
  have hdvd : (k : ℤ) ∣ (j₁ : ℤ) - j₂ := by
    have : (k : ℤ) ∣ (2 * (k : ℤ) + 1) * ((j₁ : ℤ) - j₂) := ⟨_, e⟩
    have h2 : (k : ℤ) ∣ 2 * (k : ℤ) * ((j₁ : ℤ) - j₂) := ⟨2 * ((j₁ : ℤ) - j₂), by ring⟩
    have := (Int.dvd_sub this h2)
    simpa [add_mul, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨t, ht, ?_⟩
  have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [ht] at e
  have : (k : ℤ) * ((2 * k + 1) * t - ((i₁ : ℤ) - i₂)) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hk0
  · linarith

end OMA.P_arxiv_2201_02019

open OMA.P_arxiv_2201_02019 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_02019.main := by
  intro k hk
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6
    constructor
    · intro h
      obtain ⟨t, ht1, ht2⟩ := key k hk i₁ j₁ i₂ j₂ h
      have ht0 : t = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with ht | ht
        · have : (k : ℤ) * t ≤ -k := by nlinarith
          omega
        · have : (k : ℤ) ≤ k * t := by nlinarith
          omega
      subst ht0
      constructor <;> omega
    · rintro ⟨rfl, rfl⟩; rfl
  · intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6 h7
    constructor
    · intro h
      obtain ⟨t, ht1, ht2⟩ := key k hk i₁ j₁ i₂ j₂ h
      have hlo : 0 ≤ t := by
        by_contra hne
        push_neg at hne
        have : (2 * (k : ℤ) + 1) * t < 0 := by nlinarith
        omega
      have hhi : t ≤ 1 := by
        by_contra hne
        push_neg at hne
        have : 2 * (k : ℤ) ≤ k * t := by nlinarith
        omega
      have ht : t = 0 ∨ t = 1 := by omega
      rcases ht with rfl | rfl
      · left; constructor <;> omega
      · right
        simp only [mul_one] at ht1 ht2
        omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · rfl
      · unfold p; push_cast; ring
      · unfold p; push_cast; ring
