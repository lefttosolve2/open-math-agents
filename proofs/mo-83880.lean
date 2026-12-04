import OMAStatements.S_mo_83880

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  intro a b c
  unfold OMA.S_mo_83880.latticeTest OMA.S_mo_83880.det
  split_ifs with hdet hab1 hab2
  · -- Case 1: det a b ≠ 0
    constructor
    · rintro ⟨x, y, hxy⟩
      have h1 : x * a.1 + y * b.1 = c.1 := by
        simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.fst hxy
      have h2 : x * a.2 + y * b.2 = c.2 := by
        simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.snd hxy
      constructor
      · refine ⟨x, ?_⟩
        rw [← h1, ← h2]; ring
      · refine ⟨y, ?_⟩
        rw [← h1, ← h2]; ring
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨x, y, Prod.ext ?_ ?_⟩
      · change x * a.1 + y * b.1 = c.1
        apply mul_right_cancel₀ hdet
        have hcalc : (x * a.1 + y * b.1) * (a.1 * b.2 - a.2 * b.1) =
            (a.1 * b.2 - a.2 * b.1) * x * a.1 + (a.1 * b.2 - a.2 * b.1) * y * b.1 := by ring
        rw [hcalc, ← hx, ← hy]
        ring
      · change x * a.2 + y * b.2 = c.2
        apply mul_right_cancel₀ hdet
        have hcalc : (x * a.2 + y * b.2) * (a.1 * b.2 - a.2 * b.1) =
            (a.1 * b.2 - a.2 * b.1) * x * a.2 + (a.1 * b.2 - a.2 * b.1) * y * b.2 := by ring
        rw [hcalc, ← hx, ← hy]
        ring
  · -- Case 2: det a b = 0 and (a.1 ≠ 0 ∨ b.1 ≠ 0)
    push Not at hdet
    constructor
    · rintro ⟨x, y, hxy⟩
      have h1 : x * a.1 + y * b.1 = c.1 := by
        simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.fst hxy
      have h2 : x * a.2 + y * b.2 = c.2 := by
        simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.snd hxy
      refine ⟨?_, ?_, ?_⟩
      · rw [← h1, ← h2]
        linear_combination y * hdet
      · rw [← h1, ← h2]
        linear_combination -x * hdet
      · rw [← h1]
        exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a.1 b.1) x)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right a.1 b.1) y)
    · rintro ⟨hac, hbc, ⟨k, hk⟩⟩
      let x := k * Int.gcdA a.1 b.1
      let y := k * Int.gcdB a.1 b.1
      have h1 : x * a.1 + y * b.1 = c.1 := by
        have hbez : (Int.gcd a.1 b.1 : ℤ) = a.1 * Int.gcdA a.1 b.1 + b.1 * Int.gcdB a.1 b.1 :=
          Int.gcd_eq_gcd_ab a.1 b.1
        dsimp [x, y]
        rw [hk, hbez]
        ring
      have h2 : x * a.2 + y * b.2 = c.2 := by
        rcases hab1 with ha1 | hb1
        · apply mul_left_cancel₀ ha1
          linear_combination a.2 * h1 + y * hdet - hac
        · apply mul_left_cancel₀ hb1
          linear_combination b.2 * h1 - x * hdet - hbc
      refine ⟨x, y, Prod.ext ?_ ?_⟩
      · simpa [Prod.smul_mk, smul_eq_mul] using h1
      · simpa [Prod.smul_mk, smul_eq_mul] using h2
  · -- Case 3: det a b = 0, a.1 = 0, b.1 = 0, and (a.2 ≠ 0 ∨ b.2 ≠ 0)
    push Not at hab1
    rcases hab1 with ⟨ha1, hb1⟩
    constructor
    · rintro ⟨x, y, hxy⟩
      have h1 : x * a.1 + y * b.1 = c.1 := by
        simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.fst hxy
      have h2 : x * a.2 + y * b.2 = c.2 := by
        simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.snd hxy
      refine ⟨?_, ?_⟩
      · rw [← h1, ha1, hb1]; ring
      · rw [← h2]
        exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a.2 b.2) x)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right a.2 b.2) y)
    · rintro ⟨hc1, ⟨k, hk⟩⟩
      let x := k * Int.gcdA a.2 b.2
      let y := k * Int.gcdB a.2 b.2
      have h2 : x * a.2 + y * b.2 = c.2 := by
        have hbez : (Int.gcd a.2 b.2 : ℤ) = a.2 * Int.gcdA a.2 b.2 + b.2 * Int.gcdB a.2 b.2 :=
          Int.gcd_eq_gcd_ab a.2 b.2
        dsimp [x, y]
        rw [hk, hbez]
        ring
      refine ⟨x, y, Prod.ext ?_ ?_⟩
      · change x * a.1 + y * b.1 = c.1
        rw [ha1, hb1, hc1]; ring
      · simpa [Prod.smul_mk, smul_eq_mul] using h2
  · -- Case 4: a = (0, 0) and b = (0, 0)
    push Not at hab1 hab2
    rcases hab1 with ⟨ha1, hb1⟩
    rcases hab2 with ⟨ha2, hb2⟩
    have ha0 : a = (0, 0) := Prod.ext ha1 ha2
    have hb0 : b = (0, 0) := Prod.ext hb1 hb2
    rw [ha0, hb0]
    simp [eq_comm]
