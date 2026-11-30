import OMAReductions.R_oeis_a303543_R1
import Mathlib

-- Agent: ChatGPT
-- Model: GPT-6 Astra Pro
-- Exact finite leaf through 300; the unrestricted parent is not used.

private theorem a303543_catalan_4 : catalan 4 = 14 :=
  (catalan_eq_centralBinom_div 4).trans (by decide +kernel)

private theorem a303543_catalan_5 : catalan 5 = 42 :=
  (catalan_eq_centralBinom_div 5).trans (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a303543_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro h; omega
  · intro _; exact ⟨0, 0, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨0, 1, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 1, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 1, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨0, 2, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 2, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 2, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 2, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 2, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨0, 3, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 3, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 3, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 3, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 3, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 3, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 3, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨0, 4, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 4, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 3, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 3, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 4, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 4, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 4, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨3, 3, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨2, 4, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨0, 5, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 5, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 5, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 5, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 5, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 5, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 5, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨4, 4, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨4, 4, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 5, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 5, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨0, 6, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 6, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 6, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 6, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 6, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨4, 5, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨4, 5, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨4, 5, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 6, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨3, 6, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 6, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 6, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 6, 3, 3, by norm_num [catalan_three]⟩
  · intro _; exact ⟨0, 7, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 7, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 7, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨4, 6, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 7, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 7, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 7, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨4, 6, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨2, 7, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨3, 7, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 7, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 7, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨5, 6, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨5, 6, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨5, 6, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨0, 8, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 8, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 8, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 8, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 8, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 8, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 8, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨3, 7, 1, 4, by norm_num [catalan_one, a303543_catalan_4]⟩
  · intro _; exact ⟨6, 6, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 8, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨5, 7, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨5, 7, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨5, 7, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨3, 8, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨5, 7, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨5, 7, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨4, 8, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨0, 9, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 9, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 9, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 9, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 9, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 9, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 9, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨4, 8, 3, 3, by norm_num [catalan_three]⟩
  · intro _; exact ⟨5, 8, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 9, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 9, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 9, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨5, 8, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨3, 9, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨3, 9, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨1, 9, 2, 4, by norm_num [catalan_two, a303543_catalan_4]⟩
  · intro _; exact ⟨4, 9, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨7, 7, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨7, 7, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨0, 10, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 10, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 10, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 10, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 10, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 10, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨5, 9, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨5, 9, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨5, 9, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨3, 10, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 10, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 10, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 10, 3, 3, by norm_num [catalan_three]⟩
  · intro _; exact ⟨7, 8, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨7, 8, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨7, 8, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨4, 10, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨6, 9, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨6, 9, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨6, 9, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨4, 10, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨0, 11, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 11, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 11, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 11, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 11, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 11, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 11, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨8, 8, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨8, 8, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 11, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 11, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 11, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨8, 8, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨3, 11, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨3, 11, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨6, 10, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨4, 11, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨4, 11, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨4, 11, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨6, 10, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨4, 11, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨4, 11, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨3, 11, 1, 4, by norm_num [catalan_one, a303543_catalan_4]⟩
  · intro _; exact ⟨0, 12, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 12, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨5, 11, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨5, 11, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 12, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨7, 10, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨7, 10, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨7, 10, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 12, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨3, 12, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 12, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 12, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 12, 3, 3, by norm_num [catalan_three]⟩
  · intro _; exact ⟨6, 11, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨6, 11, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨6, 11, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨4, 12, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨4, 12, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨9, 9, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨9, 9, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨8, 10, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨8, 10, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨8, 10, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨9, 9, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨8, 10, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨0, 13, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 13, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 13, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 13, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 13, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 13, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 13, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨9, 9, 2, 4, by norm_num [catalan_two, a303543_catalan_4]⟩
  · intro _; exact ⟨2, 13, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨3, 13, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 13, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨6, 12, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨9, 10, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨9, 10, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨9, 10, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨6, 12, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨4, 13, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨4, 13, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨4, 13, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨6, 12, 3, 3, by norm_num [catalan_three]⟩
  · intro _; exact ⟨4, 13, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨4, 13, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨3, 13, 1, 4, by norm_num [catalan_one, a303543_catalan_4]⟩
  · intro _; exact ⟨3, 13, 2, 4, by norm_num [catalan_two, a303543_catalan_4]⟩
  · intro _; exact ⟨7, 12, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨5, 13, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨5, 13, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨0, 14, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 14, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 14, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 14, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 14, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 14, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨9, 11, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨9, 11, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨9, 11, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨3, 14, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 14, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 14, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨8, 12, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨8, 12, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨8, 12, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨1, 14, 2, 4, by norm_num [catalan_two, a303543_catalan_4]⟩
  · intro _; exact ⟨4, 14, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨4, 14, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨4, 14, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨9, 11, 1, 4, by norm_num [catalan_one, a303543_catalan_4]⟩
  · intro _; exact ⟨4, 14, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨4, 14, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨7, 13, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨7, 13, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨7, 13, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨5, 14, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨5, 14, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨5, 14, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨1, 13, 4, 5, by norm_num [a303543_catalan_4, a303543_catalan_5]⟩
  · intro _; exact ⟨0, 15, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 15, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 15, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 15, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 15, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 15, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 15, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨6, 14, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨8, 13, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 15, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 15, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 15, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨8, 13, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨3, 15, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨3, 15, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨6, 14, 3, 3, by norm_num [catalan_three]⟩
  · intro _; exact ⟨4, 15, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨11, 11, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨11, 11, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨10, 12, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨7, 14, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨7, 14, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨7, 14, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨10, 12, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨7, 14, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨5, 15, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨5, 15, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨5, 15, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨7, 14, 3, 3, by norm_num [catalan_three]⟩
  · intro _; exact ⟨5, 15, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨5, 15, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨0, 16, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 16, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 16, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨1, 16, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 16, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨6, 15, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨6, 15, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨6, 15, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 16, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨3, 16, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨3, 16, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 16, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨2, 16, 3, 3, by norm_num [catalan_three]⟩
  · intro _; exact ⟨10, 13, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨10, 13, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨10, 13, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨4, 16, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨4, 16, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨7, 15, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨7, 15, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨7, 15, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨9, 14, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨9, 14, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨9, 14, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨4, 16, 3, 3, by norm_num [catalan_three]⟩
  · intro _; exact ⟨5, 16, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨5, 16, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨5, 16, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨11, 11, 2, 5, by norm_num [catalan_two, a303543_catalan_5]⟩
  · intro _; exact ⟨5, 16, 1, 3, by norm_num [catalan_one, catalan_three]⟩
  · intro _; exact ⟨5, 16, 2, 3, by norm_num [catalan_two, catalan_three]⟩
  · intro _; exact ⟨7, 15, 1, 4, by norm_num [catalan_one, a303543_catalan_4]⟩
  · intro _; exact ⟨12, 12, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨0, 17, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 17, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨1, 17, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨6, 16, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 17, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨2, 17, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨2, 17, 2, 2, by norm_num [catalan_two]⟩
  · intro _; exact ⟨10, 14, 1, 1, by norm_num [catalan_one]⟩
  · intro _; exact ⟨10, 14, 1, 2, by norm_num [catalan_one, catalan_two]⟩
  · intro _; exact ⟨3, 17, 1, 1, by norm_num [catalan_one]⟩
