import OMAStatements.S_arxiv_2311_17106
import Mathlib

/-!
Write `a = m * (a / m) + a % m`. The forward direction is this identity multiplied by `e`. Conversely
`e * (a - d) = m * (c - b)` with `e`, `m` coprime gives `m ∣ a - d`, hence `a % m = d` because `0 ≤ d < m`, and
dividing the equation by `m` gives the quotient.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106.main := by
  intro e m he hm a b c d hb0 hbe hd0 hdm
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hdiv := Int.emod_add_mul_ediv a m
  unfold OMA.S_arxiv_2311_17106.qme OMA.S_arxiv_2311_17106.rme
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h1, ← h2]
    linear_combination (-(e : ℤ)) * hdiv
  · intro hco h
    have hdvd : (m : ℤ) ∣ a - d := by
      have h1 : (m : ℤ) ∣ (e : ℤ) * (a - d) := ⟨c - b, by linear_combination h⟩
      exact (Nat.isCoprime_iff_coprime.2 hco).symm.dvd_of_dvd_mul_left h1
    have hmod : a % m = d := by
      rw [← Int.emod_eq_of_lt hd0 hdm]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hdvd)
    refine ⟨?_, hmod⟩
    rw [← hmod] at h
    have key : (m : ℤ) * ((e : ℤ) * (a / m) + b - c) = 0 := by
      linear_combination h + (e : ℤ) * hdiv
    have := (mul_eq_zero.1 key).resolve_left hm'.ne'
    linarith
