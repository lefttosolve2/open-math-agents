import OMAReductions.R_OeisA945_every_prime_occurs_R1_H2_R1
import Mathlib.Tactic
-- Step OeisA945.every_prime_occurs.R1.H2.R1.H1: hypothesis H1 of reduction OeisA945.every_prime_occurs.R1.H2.R1
-- Credit: @ehsanmok
-- 43, 13, 53 are a 4, a 5, a 6 (computed by norm_num). Every other prime p > 7 is at least 11 and is 1 or 5
-- mod 6, so the hypothesis gives m with minFac (b m + 1) = p, and a (m + 1) = minFac (b m + 1) by definition.

theorem OMA.solution : OMA.R_OeisA945_every_prime_occurs_R1_H2_R1.H1 := by
  intro h p hp h7
  by_cases h13 : p = 13
  · exact ⟨5, by norm_num, by subst h13; norm_num [OeisA945.a, OeisA945.b]⟩
  by_cases h43 : p = 43
  · exact ⟨4, by norm_num, by subst h43; norm_num [OeisA945.a, OeisA945.b]⟩
  by_cases h53 : p = 53
  · exact ⟨6, by norm_num, by subst h53; norm_num [OeisA945.a, OeisA945.b]⟩
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have h11 : 11 ≤ p := by
    by_contra hlt
    interval_cases p <;> omega
  obtain ⟨m, -, hm⟩ := h p hp h11 (by omega) h13 h43 h53
  exact ⟨m + 1, by omega, hm⟩
