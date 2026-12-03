import OMAStatements.S_oeis_a108764
import Mathlib

namespace OMA.S_oeis_a108764
theorem enc_eval (r : ℕ × ℕ) (p : ℕ) (hp : validNumerator r p)
    (hmin : ∀ q : ℕ, q < p → ¬ validNumerator r q) :
    encode r = p * partner r p := by
  have hleast : IsLeast {q : ℕ | validNumerator r q} p := by
    refine ⟨hp, ?_⟩
    intro q hq
    by_contra h
    exact hmin q (by omega) hq
  have hp0 : p ≠ 0 := hp.1.ne_zero
  simp [encode, hleast.csInf_eq, hp0]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem disproof : ¬ (type_of% @OMA.S_oeis_a108764.main) := by
  have e0 : encode (1,1) = 4 := by
    rw [enc_eval (1,1) 2 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e1 : encode (2,1) = 10 := by
    rw [enc_eval (2,1) 5 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e2 : encode (3,2) = 15 := by
    rw [enc_eval (3,2) 5 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e3 : encode (3,1) = 33 := by
    rw [enc_eval (3,1) 11 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e4 : encode (4,3) = 6 := by
    rw [enc_eval (4,3) 3 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e5 : encode (5,2) = 133 := by
    rw [enc_eval (5,2) 19 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e6 : encode (5,3) = 209 := by
    rw [enc_eval (5,3) 19 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e7 : encode (4,1) = 22 := by
    rw [enc_eval (4,1) 11 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e8 : encode (5,4) = 667 := by
    rw [enc_eval (5,4) 29 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e9 : encode (7,3) = 65 := by
    rw [enc_eval (7,3) 13 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e10 : encode (8,5) = 589 := by
    rw [enc_eval (8,5) 31 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e11 : encode (7,2) = 39 := by
    rw [enc_eval (7,2) 13 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e12 : encode (7,5) = 1189 := by
    rw [enc_eval (7,5) 41 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e13 : encode (8,3) = 14 := by
    rw [enc_eval (8,3) 7 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e14 : encode (7,4) = 91 := by
    rw [enc_eval (7,4) 13 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have e15 : encode (5,1) = 57 := by
    rw [enc_eval (5,1) 19 (by norm_num [validNumerator, partner]) (by
      intro x hx
      interval_cases x <;> norm_num [validNumerator, partner])]
    norm_num [partner]
  have m0 : encode (1,1) ∈ semiprimes := by rw [e0]; decide
  have m1 : encode (2,1) ∈ semiprimes := by rw [e1]; decide
  have m2 : encode (3,2) ∈ semiprimes := by rw [e2]; decide
  have m3 : encode (3,1) ∈ semiprimes := by rw [e3]; decide
  have m4 : encode (4,3) ∈ semiprimes := by rw [e4]; decide
  have m5 : encode (5,2) ∈ semiprimes := by rw [e5]; decide
  have m6 : encode (5,3) ∈ semiprimes := by rw [e6]; decide
  have m7 : encode (4,1) ∈ semiprimes := by rw [e7]; decide
  have m8 : encode (5,4) ∈ semiprimes := by rw [e8]; decide
  have m9 : encode (7,3) ∈ semiprimes := by rw [e9]; decide
  have m10 : encode (8,5) ∈ semiprimes := by rw [e10]; decide
  have m11 : encode (7,2) ∈ semiprimes := by rw [e11]; decide
  have m12 : encode (7,5) ∈ semiprimes := by rw [e12]; decide
  have m13 : encode (8,3) ∈ semiprimes := by rw [e13]; decide
  have m14 : encode (7,4) ∈ semiprimes := by rw [e14]; decide
  have m15 : encode (5,1) ∈ semiprimes := by rw [e15]; decide
  have ht : positivePairs = [(1,1), (2,1), (3,2), (3,1), (4,3), (5,2), (5,3), (4,1), (5,4), (7,3), (8,5), (7,2), (7,5), (8,3), (7,4), (5,1)] := by decide
  intro h
  rw [ht] at h
  simp [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15] at h

end OMA.S_oeis_a108764

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108764.main) := by
  exact OMA.S_oeis_a108764.disproof
