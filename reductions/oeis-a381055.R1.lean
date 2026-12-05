import OMAStatements.S_oeis_a381055

-- Reduction oeis-a381055.R1 of A381055: a(n) = -n/2 if n is even, 3n + 1 if n is odd.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A381055: only the positive odd `x ≡ 3 (mod 8)` and `x ≡ 7 (mod 8)` cases remain

The map `a` sends `x > 0` even to a negative number in two or three steps and back to a
strictly smaller positive number (`x = 4s ↦ s`, `x = 4s+2 ↦ 3s+1`), and `x = 4s+1 ↦ 3s+1`.
So every positive `x` reduces by strong induction to the odd case `x ≡ 3 (mod 4)`, which is
split into `x = 8u+3` (H1) and `x = 8u+7` (H2).
Every negative `x` reaches a positive number in at most two steps (`x` even: `a x = -x/2 > 0`;
`x` odd: `a x = 3x+1 < 0` is even, then `a (a x) = -(3x+1)/2 > 0`).
-/

namespace OMA.R_oeis_a381055_R1

open OMA.S_oeis_a381055

/-- The positive odd case `x = 8u+3`, `u ≥ 0`. -/
def H1 : Prop := ∀ u : ℤ, 0 ≤ u → ∃ k : ℕ, a^[k] (8*u+3) = 1

/-- The positive odd case `x = 8u+7`, `u ≥ 0`. -/
def H2 : Prop := ∀ u : ℤ, 0 ≤ u → ∃ k : ℕ, a^[k] (8*u+7) = 1

lemma a_even {x : ℤ} (h : Even x) : a x = -x/2 := by
  simp [OMA.S_oeis_a381055.a, h]

lemma a_odd {x : ℤ} (h : Odd x) : a x = 3*x+1 := by
  have hn : ¬ Even x := by
    obtain ⟨c, hc⟩ := h
    rintro ⟨d, hd⟩
    omega
  simp [OMA.S_oeis_a381055.a, hn]

lemma it2_self (y : ℤ) : a^[2] y = a (a y) := rfl

lemma it3_self (y : ℤ) : a^[3] y = a (a (a y)) := rfl

lemma shift1 {y : ℤ} (h : ∃ k : ℕ, a^[k] (a y) = 1) : ∃ k : ℕ, a^[k] y = 1 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k+1, ?_⟩
  rw [show k+1 = k + 1 from rfl, Function.iterate_add_apply, Function.iterate_one]
  exact hk

lemma shift2 {y z : ℤ} (hz : a^[2] y = z) (h : ∃ k : ℕ, a^[k] z = 1) :
    ∃ k : ℕ, a^[k] y = 1 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k+2, ?_⟩
  rw [show k+2 = k + 2 from rfl, Function.iterate_add_apply, hz]
  exact hk

lemma shift3 {y z : ℤ} (hz : a^[3] y = z) (h : ∃ k : ℕ, a^[k] z = 1) :
    ∃ k : ℕ, a^[k] y = 1 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k+3, ?_⟩
  rw [show k+3 = k + 3 from rfl, Function.iterate_add_apply, hz]
  exact hk

lemma it2_4s (s : ℤ) : a^[2] (4*s) = s := by
  have h1 : a (4*s) = -(2*s) := by
    rw [a_even (x := 4*s) (show Even (4*s) from ⟨2*s, by ring⟩)]
    omega
  have h2 : a (-(2*s)) = s := by
    rw [a_even (x := -(2*s)) (show Even (-(2*s)) from ⟨-s, by ring⟩)]
    omega
  rw [it2_self, h1, h2]

lemma it3_4s2 (s : ℤ) : a^[3] (4*s+2) = 3*s+1 := by
  have h1 : a (4*s+2) = -(2*s+1) := by
    rw [a_even (x := 4*s+2) (show Even (4*s+2) from ⟨2*s+1, by ring⟩)]
    omega
  have h2 : a (-(2*s+1)) = -(6*s+2) := by
    rw [a_odd (x := -(2*s+1)) (show Odd (-(2*s+1)) from ⟨-s-1, by ring⟩)]
    omega
  have h3 : a (-(6*s+2)) = 3*s+1 := by
    rw [a_even (x := -(6*s+2)) (show Even (-(6*s+2)) from ⟨-(3*s+1), by ring⟩)]
    omega
  rw [it3_self, h1, h2, h3]

lemma it3_4s1 (s : ℤ) : a^[3] (4*s+1) = 3*s+1 := by
  have h1 : a (4*s+1) = 12*s+4 := by
    rw [a_odd (x := 4*s+1) (show Odd (4*s+1) from ⟨2*s, by ring⟩)]
    omega
  have h2 : a (12*s+4) = -(6*s+2) := by
    rw [a_even (x := 12*s+4) (show Even (12*s+4) from ⟨6*s+2, by ring⟩)]
    omega
  have h3 : a (-(6*s+2)) = 3*s+1 := by
    rw [a_even (x := -(6*s+2)) (show Even (-(6*s+2)) from ⟨-(3*s+1), by ring⟩)]
    omega
  rw [it3_self, h1, h2, h3]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381055.main := by
  intro h1 h2 x hx0
  have key : ∀ N : ℕ, ∀ y : ℤ, 0 < y → y ≤ (N : ℤ) → ∃ k : ℕ, a^[k] y = 1 := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro y hy hle
      have hpar : Even y ∨ Odd y := y.even_or_odd
      rcases hpar with ⟨t, ht⟩ | ⟨t, ht⟩
      · -- y = t + t
        have htpar : Even t ∨ Odd t := t.even_or_odd
        rcases htpar with ⟨s, hs⟩ | ⟨s, hs⟩
        · -- y = 4s
          have hy4 : y = 4*s := by omega
          have hle4 : 4*s ≤ (N : ℤ) := by omega
          have hpos : 0 < s := by omega
          have hb : s ≤ ((N-1 : ℕ) : ℤ) := by omega
          obtain ⟨k, hk⟩ := ih (N-1) (by omega) s hpos hb
          exact shift2 (by rw [hy4]; exact it2_4s s) ⟨k, hk⟩
        · -- y = 4s+2
          have hy42 : y = 4*s+2 := by omega
          have hle42 : 4*s+2 ≤ (N : ℤ) := by omega
          have hpos : 0 < 3*s+1 := by omega
          have hb : 3*s+1 ≤ ((N-1 : ℕ) : ℤ) := by omega
          obtain ⟨k, hk⟩ := ih (N-1) (by omega) (3*s+1) hpos hb
          exact shift3 (by rw [hy42]; exact it3_4s2 s) ⟨k, hk⟩
      · -- y = 2t+1
        have htpar : Even t ∨ Odd t := t.even_or_odd
        rcases htpar with ⟨s, hs⟩ | ⟨s, hs⟩
        · -- y = 4s+1
          have hy41 : y = 4*s+1 := by omega
          by_cases hs0 : s = 0
          · have hy1 : y = 1 := by omega
            exact ⟨0, by rw [hy1]; simp⟩
          · have hs1 : 1 ≤ s := by omega
            have hle41 : 4*s+1 ≤ (N : ℤ) := by omega
            have hpos : 0 < 3*s+1 := by omega
            have hb : 3*s+1 ≤ ((N-1 : ℕ) : ℤ) := by omega
            obtain ⟨k, hk⟩ := ih (N-1) (by omega) (3*s+1) hpos hb
            exact shift3 (by rw [hy41]; exact it3_4s1 s) ⟨k, hk⟩
        · -- y = 4s+3; split by the parity of s
          have hy43 : y = 4*s+3 := by omega
          have hspar : Even s ∨ Odd s := s.even_or_odd
          rcases hspar with ⟨u, hu⟩ | ⟨u, hu⟩
          · have hy83 : y = 8*u+3 := by omega
            obtain ⟨k, hk⟩ := h1 u (by omega)
            exact ⟨k, by rw [hy83]; exact hk⟩
          · have hy87 : y = 8*u+7 := by omega
            obtain ⟨k, hk⟩ := h2 u (by omega)
            exact ⟨k, by rw [hy87]; exact hk⟩
  rcases lt_trichotomy x 0 with hneg | hzero | hpos
  · -- x < 0
    have hpar : Even x ∨ Odd x := x.even_or_odd
    rcases hpar with ⟨t, ht⟩ | ⟨t, ht⟩
    · have he : Even x := ⟨t, ht⟩
      have hpos1 : 0 < a x := by rw [a_even he]; omega
      have hle1 : a x ≤ (((a x).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (le_of_lt hpos1)]
      obtain ⟨k, hk⟩ := key (a x).toNat (a x) hpos1 hle1
      exact shift1 ⟨k, hk⟩
    · have ho : Odd x := ⟨t, ht⟩
      have hyx : a x = 3*x+1 := a_odd ho
      have hye : Even (3*x+1) := by
        obtain ⟨c, hc⟩ := ho
        exact ⟨3*c+2, by omega⟩
      have hz : a (a x) = -(3*x+1)/2 := by rw [hyx, a_even hye]
      have hpos2 : 0 < a (a x) := by rw [hz]; omega
      have hle2 : a (a x) ≤ (((a (a x)).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (le_of_lt hpos2)]
      obtain ⟨k, hk⟩ := key (a (a x)).toNat (a (a x)) hpos2 hle2
      exact shift2 (it2_self x) ⟨k, hk⟩
  · exact absurd hzero hx0
  · have hle : x ≤ ((x.toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (le_of_lt hpos)]
    exact key x.toNat x hpos hle

end OMA.R_oeis_a381055_R1
