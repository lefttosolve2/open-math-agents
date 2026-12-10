import FormalConjectures.ErdosProblems.«482»

/-! Closed forms for both parities of Stoll's recurrence in base g. -/

open Erdos482

theorem OMA.solution : type_of% @Erdos482.erdos_482.variants.stoll_explicit := by
  intro g hg t ht htg ε hlo hhi a b n
  have hg₂ : 2 ≤ (g : ℝ) := by exact_mod_cast hg
  have hg₀ : 0 < (g : ℝ) := by linarith
  have hgm : (g : ℝ) - 1 ≠ 0 := by linarith
  have hden : 0 < b := mul_pos (by linarith) (by linarith)
  have hlo' : -1 ≤ ε * g := (div_le_iff₀ hg₀).mp hlo
  have hhi' : ε * g < (g + 1) * (g - 2) := (lt_div_iff₀ hg₀).mp hhi
  have h3 := mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hg₂)
  have heven (n : ℕ) : generalRecurrence g a b ε (2 * n) = ⌊t * g ^ n / g⌋ + (g : ℤ) ^ n := by
    induction n with
    | zero => simp [generalRecurrence, le_div_iff₀ hg₀, div_lt_one hg₀, htg]; linarith
    | succ n ih =>
      obtain ⟨q, hq⟩ := sub_one_dvd_pow_sub_one (g : ℤ) n
      have hq' : (g : ℝ) ^ n = (g - 1) * q + 1 := by exact_mod_cast sub_eq_iff_eq_add.1 hq
      have h1 := (div_lt_iff₀ hg₀).1 (Int.lt_floor_add_one (t * g ^ n / g))
      have h2 := (le_div_iff₀ hg₀).1 (Int.floor_le (t * g ^ n / g))
      rw [mul_add_one, generalRecurrence, if_neg (by simp), generalRecurrence, if_pos (even_two_mul n),
        ih, (Int.floor_eq_iff.2 ?_ : ⌊a * _⌋ = q), ← Int.floor_add_intCast]
      · congr 1; push_cast; rw [pow_succ, hq']; dsimp [b]; field [hg₀.ne']
      rw [div_mul_eq_mul_div, le_div_iff₀ hden, div_lt_iff₀ hden]
      push_cast; rw [hq'] at h1 h2 ⊢; constructor <;> linarith
  rw [← mul_add_one, heven, heven, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hg₀.ne']; ring

