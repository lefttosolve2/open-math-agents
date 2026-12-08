import OMAStatements.S_mse_312385
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_312385.main := by
  constructor
  · obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ y, g y = if Odd ⌈y⌉ then y + 1 else 1 - y := ⟨_, fun _ => rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ x, f x = if 0 < x then g x else if x < 0 then -g (-x) else 0 :=
      ⟨_, fun _ => rfl⟩
    have fpos : ∀ x, 0 < x → f x = g x := fun x hx => by rw [hf, if_pos hx]
    have fneg : ∀ x, x < 0 → f x = -g (-x) := fun x hx => by rw [hf, if_neg (not_lt.mpr hx.le), if_pos hx]
    have f0 : f 0 = 0 := by rw [hf, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    have fodd : ∀ x, f (-x) = -f x := by
      intro x
      rcases lt_trichotomy x 0 with h | h | h
      · rw [fpos (-x) (by linarith), fneg x h, neg_neg]
      · subst h
        rw [neg_zero, f0, neg_zero]
      · rw [fneg (-x) (by linarith), fpos x h, neg_neg]
    have key : ∀ y, 0 < y → f (f y) = -y := by
      intro y hy
      by_cases ho : Odd ⌈y⌉
      · have h1 : f y = y + 1 := by rw [fpos y hy, hg, if_pos ho]
        have h2 : ¬ Odd ⌈y + 1⌉ := by
          rw [Int.ceil_add_one]
          exact Int.not_odd_iff_even.mpr ho.add_one
        rw [h1, fpos (y + 1) (by linarith), hg, if_neg h2]
        ring
      · have hc : 0 < ⌈y⌉ := Int.ceil_pos.mpr hy
        have hne : ⌈y⌉ ≠ 1 := fun h => ho (by rw [h]; exact odd_one)
        have hy1 : (1 : ℝ) < y := by exact_mod_cast Int.lt_ceil.mp (show (1 : ℤ) < ⌈y⌉ by omega)
        have h1 : f y = 1 - y := by rw [fpos y hy, hg, if_neg ho]
        have h2 : Odd ⌈y - 1⌉ := by
          rw [Int.ceil_sub_one]
          exact (Int.not_odd_iff_even.mp ho).sub_odd odd_one
        rw [h1, fneg (1 - y) (by linarith), show -(1 - y) = y - 1 by ring, hg, if_pos h2]
        ring
    refine ⟨f, fun x => ?_⟩
    rcases lt_trichotomy x 0 with h | h | h
    · have := key (-x) (by linarith)
      rw [fodd, fodd] at this
      linarith
    · subst h
      rw [f0, f0, neg_zero]
    · exact key x h
  · rintro ⟨f, hc, hf⟩
    have hinj : Function.Injective f := fun a b h => by
      have := congrArg f h
      rw [hf, hf] at this
      linarith
    rcases hc.strictMono_of_inj hinj with h | h
    · have h01 := (h.comp h) (show (0 : ℝ) < 1 by norm_num)
      simp only [Function.comp_apply, hf] at h01
      linarith
    · have h01 := (h.comp h) (show (0 : ℝ) < 1 by norm_num)
      simp only [Function.comp_apply, hf] at h01
      linarith
