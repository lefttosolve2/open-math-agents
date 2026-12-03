import OMAStatements.S_mo_304817

namespace OMA.X_mo_304817

open OMA.S_mo_304817

noncomputable def xv : Fin 3 → ℝ := ![5 / Real.sqrt 38, 3 / Real.sqrt 38, 2 / Real.sqrt 38]

def y0 : Fin 3 → ℤ := ![2, 1, 0]

theorem s38 : Real.sqrt 38 ^ 2 = 38 := Real.sq_sqrt (by norm_num)

theorem s38pos : 0 < Real.sqrt 38 := Real.sqrt_pos.mpr (by norm_num)

theorem normSq3 (z : Fin 3 → ℤ) : normSq z = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  unfold normSq; rw [Fin.sum_univ_three]

theorem score_eq (z : Fin 3 → ℤ) :
    score xv z = ((5 * z 0 + 3 * z 1 + 2 * z 2 : ℤ) : ℝ) /
      (Real.sqrt 38 * Real.sqrt (normSq z : ℝ)) := by
  unfold score
  rw [Fin.sum_univ_three]
  simp only [xv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  rw [← div_div]
  congr 1
  ring

theorem finite_check (a b c : ℤ) (h0 : 0 < a ^ 2 + b ^ 2 + c ^ 2)
    (h5 : a ^ 2 + b ^ 2 + c ^ 2 ≤ 5) (hd : 0 < 5 * a + 3 * b + 2 * c)
    (hq : 169 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 5 * (5 * a + 3 * b + 2 * c) ^ 2) :
    a = 2 ∧ b = 1 ∧ c = 0 := by
  have ha1 : -2 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg c]
  have ha2 : a ≤ 2 := by nlinarith [sq_nonneg b, sq_nonneg c]
  have hb1 : -2 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg c]
  have hb2 : b ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg c]
  have hc1 : -2 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hc2 : c ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

theorem X_main : ¬ (∀ (n : ℕ) (x : Fin n → ℝ) (r : ℝ),
    (∑ i, x i ^ 2) = 1 → 0 < r →
    (∃ z : Fin n → ℤ, admissible r z) →
    ∃ y : Fin n → ℤ, admissible r y ∧
      (∀ z : Fin n → ℤ, admissible r z → score x z ≤ score x y) ∧
      ∃ t : ℝ, 0 ≤ t ∧ ∀ i, |t * x i - (y i : ℝ)| ≤ 1 / 2) := by
  intro h
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum : (∑ i, xv i ^ 2) = 1 := by
    rw [Fin.sum_univ_three]
    simp only [xv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, div_pow, s38]
    norm_num
  have hy0 : admissible (Real.sqrt 5) y0 := by
    unfold admissible
    rw [normSq3, hs5]
    simp [y0]
  obtain ⟨y, hy, hmax, t, ht, hround⟩ :=
    h 3 xv (Real.sqrt 5) hsum (Real.sqrt_pos.mpr (by norm_num)) ⟨y0, hy0⟩
  have hle := hmax y0 hy0
  obtain ⟨hm0, hm5⟩ := hy
  rw [hs5] at hm5
  have hm5' : normSq y ≤ 5 := by exact_mod_cast hm5
  rw [score_eq, score_eq] at hle
  have hn0 : normSq y0 = 5 := by rw [normSq3]; simp [y0]
  rw [hn0] at hle
  have hd0 : (5 * y0 0 + 3 * y0 1 + 2 * y0 2 : ℤ) = 13 := by simp [y0]
  rw [hd0] at hle
  set d : ℤ := 5 * y 0 + 3 * y 1 + 2 * y 2 with hd
  set m : ℤ := normSq y with hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hC : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hB : 0 < Real.sqrt ((5 : ℤ) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_div_iff₀ (mul_pos s38pos hB) (mul_pos s38pos hC)] at hle
  have h1 : (13 : ℝ) * Real.sqrt (m : ℝ) ≤ (d : ℝ) * Real.sqrt ((5 : ℤ) : ℝ) := by
    have : Real.sqrt 38 * ((13 : ℝ) * Real.sqrt (m : ℝ)) ≤
        Real.sqrt 38 * ((d : ℝ) * Real.sqrt ((5 : ℤ) : ℝ)) := by
      push_cast at hle ⊢
      nlinarith
    exact le_of_mul_le_mul_left this s38pos
  have hdpos : (0 : ℝ) < d := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  have h2 : ((13 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤ ((d : ℝ) * Real.sqrt ((5 : ℤ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hmpos.le, Real.sq_sqrt (by norm_num)] at h2
  have h3 : 169 * m ≤ 5 * d ^ 2 := by
    have : ((169 * m : ℤ) : ℝ) ≤ ((5 * d ^ 2 : ℤ) : ℝ) := by push_cast at h2 ⊢; linarith
    exact_mod_cast this
  have hdpos' : 0 < d := by exact_mod_cast hdpos
  rw [hm, normSq3] at h3 hm0 hm5'
  obtain ⟨e0, -, e2⟩ := finite_check (y 0) (y 1) (y 2) hm0 hm5' hdpos' h3
  have r0 := hround 0
  have r2 := hround 2
  rw [e0] at r0
  rw [e2] at r2
  simp only [xv, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at r0 r2
  rw [abs_le] at r0 r2
  set s := t / Real.sqrt 38 with hsdef
  have q0 : t * (5 / Real.sqrt 38) = 5 * s := by rw [hsdef]; ring
  have q2 : t * (2 / Real.sqrt 38) = 2 * s := by rw [hsdef]; ring
  rw [q0] at r0
  rw [q2] at r2
  push_cast at r0 r2
  linarith [r0.1, r2.2]

end OMA.X_mo_304817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := OMA.X_mo_304817.X_main
