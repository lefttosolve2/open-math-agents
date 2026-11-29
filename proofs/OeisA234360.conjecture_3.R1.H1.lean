import OMAReductions.R_OeisA234360_conjecture_3_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Proof of `OeisA234360.conjecture_3.R1.H1`

Exhibits an explicit witness `0 < k < n` such that `k * (k + 1) ^ φ(n - k) + 1`
is prime for every `2 ≤ n ≤ 60`.
-/

section

private lemma wit (n k e : ℕ) (hk0 : 0 < k) (hkn : k < n)
    (he : (n - k).totient = e) (hp : (k * (k + 1) ^ e + 1).Prime) :
    ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1) :=
  ⟨k, hk0, hkn, he ▸ hp⟩

theorem OMA.solution : OMA.R_OeisA234360_conjecture_3_R1.H1 := by
  intro n hn1 hn60
  interval_cases n
  · exact wit 2 1 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 3 1 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 4 1 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 5 1 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 6 1 4 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 7 1 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 8 2 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 9 1 4 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 10 8 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 11 1 4 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 12 2 4 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 13 1 4 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 14 12 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 15 14 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 16 14 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 17 15 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 18 17 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 19 17 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 20 2 6 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 21 20 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 22 20 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 23 21 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 24 20 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 25 24 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 26 24 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 27 23 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 28 27 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 29 27 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 30 27 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 31 25 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 32 28 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 33 27 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 34 33 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 35 33 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 36 32 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 37 33 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 38 32 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 39 38 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 40 38 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 41 35 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 42 41 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 43 41 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 44 32 4 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 45 39 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 46 42 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 47 44 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 48 42 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 49 39 4 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 50 44 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 51 50 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 52 50 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 53 47 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 54 48 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 55 54 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 56 54 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 57 54 2 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 58 57 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 59 57 1 (by omega) (by omega) (by decide) (by norm_num)
  · exact wit 60 59 1 (by omega) (by omega) (by decide) (by norm_num)

end
