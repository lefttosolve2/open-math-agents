import OMAStatements.S_mo_402282
import Mathlib.NumberTheory.FLT.Four

private theorem zero_coordinate {n : ℕ} (hn : 4 ∣ n) {x y : ℚ}
    (h : x ^ n + y ^ n = 1) : x = 0 ∨ y = 0 := by
  classical
  by_contra! hxy
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  let a : ℤ := x.num * y.den
  let b : ℤ := y.num * x.den
  let c : ℤ := (x.den : ℤ) * y.den
  have hc : (c : ℚ) ≠ 0 := by
    dsimp [c]
    push_cast
    exact mul_ne_zero hxd hyd
  have scaled (q : ℚ) (hd : (q.den : ℚ) ≠ 0) :
      (q.num : ℚ) = q * (q.den : ℚ) :=
    (div_eq_iff hd).mp (Rat.num_div_den q)
  have ha : (a : ℚ) = x * (c : ℚ) := by
    dsimp [a, c]
    push_cast
    calc
      (x.num : ℚ) * (y.den : ℚ) = (x * (x.den : ℚ)) * (y.den : ℚ) :=
        congrArg (fun z : ℚ => z * (y.den : ℚ)) (scaled x hxd)
      _ = _ := mul_assoc _ _ _
  have hb : (b : ℚ) = y * (c : ℚ) := by
    dsimp [b, c]
    push_cast
    calc
      (y.num : ℚ) * (x.den : ℚ) = (y * (y.den : ℚ)) * (x.den : ℚ) :=
        congrArg (fun z : ℚ => z * (x.den : ℚ)) (scaled y hyd)
      _ = _ := by rw [mul_assoc, mul_comm (y.den : ℚ)]
  have hInt : a ^ n + b ^ n = c ^ n := by
    have hRat : (a : ℚ) ^ n + (b : ℚ) ^ n = (c : ℚ) ^ n := by
      rw [ha, hb, mul_pow, mul_pow, ← add_mul, h, one_mul]
    exact_mod_cast hRat
  have hac : a ≠ 0 := by
    intro hz
    have he : (0 : ℚ) = x * (c : ℚ) := by simpa [hz] using ha
    exact mul_ne_zero hxy.1 hc he.symm
  have hbc : b ≠ 0 := by
    intro hz
    have he : (0 : ℚ) = y * (c : ℚ) := by simpa [hz] using hb
    exact mul_ne_zero hxy.2 hc he.symm
  have hcc : c ≠ 0 := by
    intro hz
    exact hc (by simp [hz])
  have hF : FermatLastTheoremWith ℤ n :=
    fermatLastTheoremFor_iff_int.mp (fermatLastTheoremFour.mono hn)
  exact hF a b c hac hbc hcc hInt

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn hd x y
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have he : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) hd)
  have hp (z : ℚ) : z ^ n = 1 ↔ z = 1 ∨ z = -1 := by
    simp [pow_eq_one_iff_of_ne_zero hn0, he]
  constructor
  · intro h
    rcases zero_coordinate hd h with hx | hy
    · exact Or.inl ⟨hx, (hp y).mp (by simpa [hx, zero_pow hn0] using h)⟩
    · exact Or.inr ⟨hy, (hp x).mp (by simpa [hy, zero_pow hn0] using h)⟩
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · simp [hx, zero_pow hn0, (hp y).mpr hy]
    · simp [hy, zero_pow hn0, (hp x).mpr hx]
