import OMAReductions.R_oeis_a103783_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

open OMA.S_oeis_a103783

lemma nth_of_count {p idx : ℕ} (hp : Nat.Prime p) (hc : Nat.count Nat.Prime p = idx) :
    Nat.nth Nat.Prime idx = p := by
  simpa [hc] using Nat.nth_count (p := Nat.Prime) hp

lemma pr_two : pr 2 = 3 := by
  simp [pr]

lemma pr_three : pr 3 = 5 := by
  simp [pr]

lemma pr_four : pr 4 = 7 := by
  simp [pr]

lemma pr_five : pr 5 = 11 := by
  simp [pr]

lemma pr_six : pr 6 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  simpa [pr, hc] using Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 13)

lemma pr_seven : pr 7 = 17 := by
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  simpa [pr, hc] using Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 17)

lemma pr_eight : pr 8 = 19 := by
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  simpa [pr, hc] using Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 19)

lemma pr_nine : pr 9 = 23 := by
  have hc : Nat.count Nat.Prime 23 = 8 := by decide
  simpa [pr, hc] using Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 23)

lemma pr_ten : pr 10 = 29 := by
  have hc : Nat.count Nat.Prime 29 = 9 := by decide
  simpa [pr, hc] using Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 29)

lemma prime_1021019 : Nat.Prime 1021019 := by
  have h61 : Nat.Prime 61 := by norm_num
  have h8369 : Nat.Prime 8369 := by norm_num
  have hfac : 1021019 - 1 = 2 * 61 * 8369 := by decide
  refine lucas_primality 1021019 (2 : ZMod 1021019) ?_ ?_
  · reduce_mod_char
  · intro q hq hd
    rw [hfac] at hd
    have hmem : q = 2 ∨ q = 61 ∨ q = 8369 := by
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h61).mp h))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq h8369).mp h))
    rcases hmem with rfl | rfl | rfl
    · reduce_mod_char; decide
    · reduce_mod_char; decide
    · reduce_mod_char; decide

lemma prime_19399379 : Nat.Prime 19399379 := by
  have h53 : Nat.Prime 53 := by norm_num
  have h197 : Nat.Prime 197 := by norm_num
  have h929 : Nat.Prime 929 := by norm_num
  have hfac : 19399379 - 1 = 2 * 53 * 197 * 929 := by decide
  refine lucas_primality 19399379 (2 : ZMod 19399379) ?_ ?_
  · reduce_mod_char
  · intro q hq hd
    rw [hfac] at hd
    have hmem : q = 2 ∨ q = 53 ∨ q = 197 ∨ q = 929 := by
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h53).mp h))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h197).mp h)))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq h929).mp h)))
    rcases hmem with rfl | rfl | rfl | rfl
    · reduce_mod_char; decide
    · reduce_mod_char; decide
    · reduce_mod_char; decide
    · reduce_mod_char; decide

lemma prime_669278609 : Nat.Prime 669278609 := by
  have hbig : Nat.Prime 41829913 := by norm_num
  have hfac : 669278609 - 1 = 16 * 41829913 := by decide
  refine lucas_primality 669278609 (3 : ZMod 669278609) ?_ ?_
  · reduce_mod_char
  · intro q hq hd
    rw [hfac] at hd
    have hmem : q = 2 ∨ q = 41829913 := by
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · have hpow : q ∣ 2 ^ 4 := by
          simpa [show 16 = 2 ^ 4 from by decide] using h
        exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hpow))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hbig).mp h)
    rcases hmem with rfl | rfl
    · reduce_mod_char; decide
    · reduce_mod_char; decide

lemma prime_38818159379 : Nat.Prime 38818159379 := by
  have h2207 : Nat.Prime 2207 := by norm_num
  have h879 : Nat.Prime 8794327 := by norm_num
  have hfac : 38818159379 - 1 = 2 * 2207 * 8794327 := by decide
  refine lucas_primality 38818159379 (2 : ZMod 38818159379) ?_ ?_
  · reduce_mod_char
  · intro q hq hd
    rw [hfac] at hd
    have hmem : q = 2 ∨ q = 2207 ∨ q = 8794327 := by
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h2207).mp h))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq h879).mp h))
    rcases hmem with rfl | rfl | rfl
    · reduce_mod_char; decide
    · reduce_mod_char; decide
    · reduce_mod_char; decide

theorem OMA.solution : OMA.R_oeis_a103783_R1.H1 := by
  intro k hk hle
  interval_cases k
  · refine ⟨1, by decide, ?_, ?_⟩
    · rw [pr_two]; decide
    · rw [pr_two]; decide
  · refine ⟨1, by decide, ?_, ?_⟩
    · rw [pr_three]; decide
    · rw [pr_three]; decide
  · refine ⟨2, by decide, ?_, ?_⟩
    · rw [pr_four]; decide
    · rw [pr_four]
      have hnum : primorial 7 * 2 - 1 = 419 := by decide
      rw [hnum]; norm_num
  · refine ⟨1, by decide, ?_, ?_⟩
    · rw [pr_five]; decide
    · rw [pr_five]
      have hnum : primorial 11 * 1 - 1 = 2309 := by decide
      rw [hnum]; norm_num
  · refine ⟨1, by decide, ?_, ?_⟩
    · rw [pr_six]; decide
    · rw [pr_six]
      have hnum : primorial 13 * 1 - 1 = 30029 := by decide
      rw [hnum]; norm_num
  · refine ⟨2, by decide, ?_, ?_⟩
    · rw [pr_seven]; decide
    · rw [pr_seven]
      have hnum : primorial 17 * 2 - 1 = 1021019 := by decide
      rw [hnum]; exact prime_1021019
  · refine ⟨2, by decide, ?_, ?_⟩
    · rw [pr_eight]; decide
    · rw [pr_eight]
      have hnum : primorial 19 * 2 - 1 = 19399379 := by decide
      rw [hnum]; exact prime_19399379
  · refine ⟨3, by decide, ?_, ?_⟩
    · rw [pr_nine]; decide
    · rw [pr_nine]
      have hnum : primorial 23 * 3 - 1 = 669278609 := by decide
      rw [hnum]; exact prime_669278609
  · refine ⟨6, by decide, ?_, ?_⟩
    · rw [pr_ten]; decide
    · rw [pr_ten]
      have hnum : primorial 29 * 6 - 1 = 38818159379 := by decide
      rw [hnum]; exact prime_38818159379

-- Request the proof checker.
