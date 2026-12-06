import OMAStatements.S_mo_324135

open OMA.S_mo_324135

theorem OMA.solution : type_of% @OMA.S_mo_324135.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [omega, a, f]
  · simp [omega, b, g]
  · intro x hA hB
    funext i
    fin_cases i <;> simp_all [A, B]
  · intro x
    refine ⟨x 0 - x 2, x 1, x 2, x 3, ?_⟩
    funext i
    fin_cases i <;> simp [a, f, b, g] <;> ring
  · simp [volume, omega, a, f, b, g]
  · rintro ⟨J, hJ, hJA, hJB⟩
    have haA : A a := by simp [A, a]
    have hbB : B b := by simp [B, b]
    have hJaA : A (J a) := hJA a haA
    have hJbB : B (J b) := hJB b hbB
    rcases hJaA with ⟨hJa2, hJa3⟩
    rcases hJbB with ⟨hJb0, hJb1⟩
    let p : ℝ := J a 0
    let r : ℝ := J a 1
    have hJa : J a = p • a + r • f := by
      funext i
      fin_cases i
      · simp [a, f, p]
      · simp [a, f, r]
      · simp [a, f, p, r]
        exact hJa2
      · simp [a, f, p, r]
        exact hJa3
    let P : ℝ := J b 0
    let R : ℝ := J b 3
    have hJb : J b = P • b + R • g := by
      funext i
      fin_cases i
      · simp [b, g, P, R]
      · simp [b, g, P, R]
        exact hJb1
      · simp [b, g, P, R]
        exact hJb0.symm
      · simp [b, g, P, R]
    have ha_ne : a ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      simp [a] at h0
    have hr : 0 < r := by
      have hpos := hJ.2.2 a ha_ne
      rw [hJa] at hpos
      simpa [omega, a, f, p, r] using hpos
    have hcross1 := hJ.2.1 a b
    rw [hJa, hJb] at hcross1
    have hcross1' : r * P = 0 := by
      have : - (r * P) = 0 := by
        simpa [omega, a, f, b, g, p, r, P, R] using hcross1
      linarith
    have hP : P = 0 := by
      exact (mul_eq_zero.mp hcross1').resolve_left (ne_of_gt hr)
    have hJb' : J b = R • g := by
      rw [hJb, hP]
      simp
    have hfA : A f := by simp [A, f]
    have hJfA : A (J f) := hJA f hfA
    rcases hJfA with ⟨hJf2, _⟩
    have hcross2 := hJ.2.1 f b
    rw [hJb'] at hcross2
    have hleft : omega (J f) (R • g) = 0 := by
      simp [omega, g, hJf2]
    rw [hleft] at hcross2
    have hfb : omega f b = -1 := by simp [omega, f, b]
    rw [hfb] at hcross2
    have hfalse : (0 : ℝ) = -1 := hcross2
    linarith
