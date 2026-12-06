import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1

-- Proof of CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H2
-- Credit: @Twalways

open CollatzConjecture

private def q1 (x : ℕ) : ℕ :=
  if Nat.beq (x % 2) 0 then x / 2 else 3 * x + 1

private lemma q2 (x : ℕ) : q1 x = CollatzConjecture.collatzStep x := by
  unfold q1 CollatzConjecture.collatzStep
  cases h : Nat.beq (x % 2) 0
  · have hne : x % 2 ≠ 0 := by intro he; rw [he] at h; simp at h
    have ho : ¬ Even x := by rw [Nat.even_iff]; omega
    simp [ho]
  · have he : Even x := Nat.even_iff.mpr (Nat.beq_eq.mp h)
    simp [he]


private def q3 : ℕ → ℕ → Bool
  | 0, x => Nat.beq x 1
  | fuel + 1, x => if Nat.beq x 1 then true else q3 fuel (q1 x)

private lemma q4 : ∀ fuel x : ℕ,
    q3 fuel x = true → ∃ t : ℕ, collatzStep^[t] x = 1
  | 0, x, h => by
    simp only [q3, Nat.beq_eq] at h
    exact ⟨0, h⟩
  | fuel + 1, x, h => by
    simp only [q3] at h
    cases hx : Nat.beq x 1
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨t, ht⟩ := q4 fuel (q1 x) h
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← q2]
      exact ht
    · exact ⟨0, Nat.beq_eq.mp hx⟩

private def q5 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => q5 f lo d && q5 f (lo + 2 ^ d) d

private lemma q6 {f : ℕ → Bool} : ∀ d lo q : ℕ,
    q5 f lo d = true → lo ≤ q → q < lo + 2 ^ d → f q = true
  | 0, lo, q, h, h1, h2 => by
    have hq : q = lo := by omega
    simpa [q5, hq] using h
  | d + 1, lo, q, h, h1, h2 => by
    simp only [q5, Bool.and_eq_true] at h
    by_cases hlt : q < lo + 2 ^ d
    · exact q6 d lo q h.1 h1 hlt
    · exact q6 d (lo + 2 ^ d) q h.2 (by omega) (by rw [pow_succ'] at h2; omega)


private def q7 (q : ℕ) : Bool :=
  ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ).all fun r =>
    let n := 1024 * q + r
    if Nat.blt n 10000 || Nat.ble 50000 n || Nat.beq (n % 3) 2 then true
    else q3 328 n

private lemma q8 : q5 q7 9 6 = true := by decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1.H2 := by
  intro n hlo hhi h1024 _ hmod3
  have hq : q7 (n / 1024) = true :=
    q6 6 9 (n / 1024) q8 (by omega) (by omega)
  have hr := List.all_eq_true.mp hq (n % 1024) h1024
  have hdiv : 1024 * (n / 1024) + n % 1024 = n := Nat.div_add_mod n 1024
  dsimp only at hr
  rw [hdiv] at hr
  have h1 : Nat.blt n 10000 = false := by
    cases hc : Nat.blt n 10000
    · rfl
    · have := Nat.blt_eq.mp hc; omega
  have h2 : Nat.ble 50000 n = false := by
    cases hc : Nat.ble 50000 n
    · rfl
    · have := Nat.ble_eq.mp hc; omega
  have h3 : Nat.beq (n % 3) 2 = false := by
    cases hc : Nat.beq (n % 3) 2
    · rfl
    · exact absurd (Nat.beq_eq.mp hc) hmod3
  rw [h1, h2, h3] at hr
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hr
  exact q4 328 n hr
