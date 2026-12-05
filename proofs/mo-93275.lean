import OMAStatements.S_mo_93275

/-!
# CM points and orbits (mo-93275)

`root n (x, y, w)` is the root `tau` of the form `(6x, y, w)`, which has level 6 and the
same discriminant, so `root` maps `Sol` into the union of orbits (identity matrix), and it
is injective since the imaginary part fixes `x`, the real part fixes `y`, and the
discriminant equation fixes `w`.

For surjectivity, let `γ = (a b; c d)` with `ad - bc = 1`, `6 ∣ c`, and `q = (A, B, C)`.
Then `γ tau(q) = tau(q')` for `q'(x,y) = q(dx - by, -cx + ay)`, i.e.
`A' = A d^2 - B c d + C c^2`, `B' = -2Abd + B(ad+bc) - 2Cac`, `C' = A b^2 - Bab + C a^2`
(checked by clearing denominators; the identity reduces to `ad - bc = 1`,
`s^2 = 4AC - B^2` and `I^2 = -1`).  The form `q'` has the same discriminant, `6 ∣ A'`,
`B' ≡ B (mod 12)`, `A' > 0` (positive definiteness), and the same content since `q` is
recovered from `q'` by `γ`.  Hence `(A'/6, B', C') ∈ Sol` and its root is `γ tau(q)`.
-/

namespace OMA.S_mo_93275.Pf
open Complex

lemma tau_mul (n : ℕ) (A B C : ℤ) (hA : A ≠ 0) :
    tau n (A, B, C) * (2 * (A : ℂ)) =
      -(B : ℂ) + ((Real.sqrt (24 * (n : ℝ) - 1) : ℝ) : ℂ) * I := by
  have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  apply Complex.ext <;> simp [tau, Complex.mul_re, Complex.mul_im] <;> field_simp

lemma root_mul (n : ℕ) (x y w : ℤ) (hx : x ≠ 0) :
    root n (x, y, w) * (12 * (x : ℂ)) =
      -(y : ℂ) + ((Real.sqrt (24 * (n : ℝ) - 1) : ℝ) : ℂ) * I := by
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  apply Complex.ext <;> simp [root, Complex.mul_re, Complex.mul_im] <;> field_simp

lemma sqrt_pos' (n : ℕ) (hn : 0 < n) : 0 < Real.sqrt (24 * (n : ℝ) - 1) := by
  apply Real.sqrt_pos.mpr
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma sq_sqrt' (n : ℕ) (hn : 0 < n) :
    Real.sqrt (24 * (n : ℝ) - 1) ^ 2 = 24 * (n : ℝ) - 1 := by
  apply Real.sq_sqrt
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma surj_core (n : ℕ) (hn : 0 < n) (R : Set ℤ) (P : Prop) (A B C a b c d : ℤ)
    (hA : 0 < A) (hdisc : B^2 - 4*A*C = 1 - 24*(n : ℤ)) (h6A : 6 ∣ A) (hR : B % 12 ∈ R)
    (hP : P → ∀ m : ℤ, m ∣ A → m ∣ B → m ∣ C → IsUnit m)
    (hdet : a*d - b*c = 1) (h6c : 6 ∣ c) :
    ∃ t ∈ Sol n R P, root n t =
      ((a : ℂ) * tau n (A, B, C) + (b : ℂ)) / ((c : ℂ) * tau n (A, B, C) + (d : ℂ)) := by
  obtain ⟨A', hA'd⟩ : ∃ A' : ℤ, A' = A*d^2 - B*d*c + C*c^2 := ⟨_, rfl⟩
  obtain ⟨B', hB'd⟩ : ∃ B' : ℤ, B' = -2*A*d*b + B*(a*d+b*c) - 2*C*c*a := ⟨_, rfl⟩
  obtain ⟨C', hC'd⟩ : ∃ C' : ℤ, C' = A*b^2 - B*a*b + C*a^2 := ⟨_, rfl⟩
  have hD : 0 < 4*A*C - B^2 := by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    linarith
  have hdisc' : B'^2 - 4*A'*C' = B^2 - 4*A*C := by
    rw [hA'd, hB'd, hC'd]
    linear_combination (B^2 - 4*A*C) * (a*d - b*c + 1) * hdet
  have hA'pos : 0 < A' := by
    have key : 4*A*A' = (2*A*d - B*c)^2 + (4*A*C - B^2)*c^2 := by rw [hA'd]; ring
    by_cases hc : c = 0
    · have hd : d ≠ 0 := by rintro rfl; simp [hc] at hdet
      have : 0 < (2*A*d - B*c)^2 := by
        rw [hc, mul_zero, sub_zero]; positivity
      nlinarith [sq_nonneg c]
    · have : 0 < c^2 := by positivity
      nlinarith [sq_nonneg (2*A*d - B*c), mul_pos hD this]
  have hC'pos : 0 < C' := by
    nlinarith [sq_nonneg B']
  obtain ⟨A1, hA1⟩ := h6A
  obtain ⟨c1, hc1⟩ := h6c
  obtain ⟨k, hk⟩ : ∃ k : ℤ, A' = 6 * k :=
    ⟨A1*d^2 - B*d*c1 + 6*C*c1^2, by
      rw [hA'd]; linear_combination d^2 * hA1 + (-B*d + C*(c + 6*c1)) * hc1⟩
  have hkpos : 0 < k := by linarith
  have eA : A = A'*a^2 + B'*a*c + C'*c^2 := by
    rw [hA'd, hB'd, hC'd]
    linear_combination (-A) * (a*d - b*c + 1) * hdet
  have eB : B = 2*A'*a*b + B'*(a*d+b*c) + 2*C'*c*d := by
    rw [hA'd, hB'd, hC'd]
    linear_combination (-B) * (a*d - b*c + 1) * hdet
  have eC : C = A'*b^2 + B'*b*d + C'*d^2 := by
    rw [hA'd, hB'd, hC'd]
    linear_combination (-C) * (a*d - b*c + 1) * hdet
  have hmod : B' % 12 = B % 12 := by
    apply Int.ModEq.eq
    apply Int.modEq_of_dvd
    refine ⟨-B*b*c1 + A1*d*b + C*c1*a, ?_⟩
    rw [hB'd]
    linear_combination (-B) * hdet + (-2*B*b + 2*C*a) * hc1 + (2*d*b) * hA1
  refine ⟨(k, B', C'), ⟨hkpos, hC'pos, ?_, ?_, ?_⟩, ?_⟩
  · show B'^2 - 24*k*C' = 1 - 24*(n:ℤ)
    linear_combination hdisc' + hdisc + 4*C'*hk
  · show B' % 12 ∈ R
    rw [hmod]; exact hR
  · intro hp m h1 h2 h3
    have hmA' : m ∣ A' := hk ▸ h1
    apply hP hp m
    · have := dvd_add (dvd_add (Dvd.dvd.mul_right hmA' (a^2))
        (Dvd.dvd.mul_right (Dvd.dvd.mul_right h2 a) c)) (Dvd.dvd.mul_right h3 (c^2))
      rwa [← eA] at this
    · have := dvd_add (dvd_add
        (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left hmA' 2) a) b)
        (Dvd.dvd.mul_right h2 (a*d+b*c)))
        (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h3 2) c) d)
      rwa [← eB] at this
    · have := dvd_add (dvd_add (Dvd.dvd.mul_right hmA' (b^2))
        (Dvd.dvd.mul_right (Dvd.dvd.mul_right h2 b) d)) (Dvd.dvd.mul_right h3 (d^2))
      rwa [← eC] at this
  · obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = Real.sqrt (24 * (n : ℝ) - 1) := ⟨_, rfl⟩
    have hs := sq_sqrt' n hn
    have hspos := sqrt_pos' n hn
    have hτ := tau_mul n A B C hA.ne'
    have hX := root_mul n k B' C' hkpos.ne'
    rw [← hsd] at hs hspos hτ hX
    have hB'C : (B' : ℂ) = -2*A*d*b + B*(a*d+b*c) - 2*C*c*a := by rw [hB'd]; push_cast; ring
    have hsC : (s : ℂ)^2 = 4*(A:ℂ)*C - (B:ℂ)^2 := by
      have h1 := congrArg (fun z : ℤ => (z : ℝ)) hdisc
      push_cast at h1
      have h2 : s^2 = 4*(A:ℝ)*C - (B:ℝ)^2 := by rw [hs]; linarith
      have h3 := congrArg (fun r : ℝ => (r : ℂ)) h2
      push_cast at h3
      exact h3
    have hkC : (6 : ℂ) * k = (A:ℂ)*d^2 - B*d*c + C*c^2 := by
      have := congrArg (fun z : ℤ => (z : ℂ)) (hk.symm.trans hA'd)
      push_cast at this
      exact this
    have hdetC : (a : ℂ)*d - b*c = 1 := by exact_mod_cast hdet
    have hden : (c : ℂ) * tau n (A, B, C) + d ≠ 0 := by
      intro h0
      have h2 : (c : ℂ) * (-(B : ℂ) + s * I) + 2*A*d = 0 := by
        rw [← hτ]; linear_combination (2*(A:ℂ)) * h0
      have hre := congrArg Complex.re h2
      have him := congrArg Complex.im h2
      simp at hre him
      rcases him with hc0 | hs0
      · subst hc0
        rw [Int.cast_zero, zero_mul, neg_zero, zero_add] at hre
        have h3 : ((2*A*d : ℤ) : ℝ) = 0 := by push_cast; exact hre
        have h4 : 2*A*d = 0 := by exact_mod_cast h3
        rcases mul_eq_zero.mp h4 with h5 | h5
        · omega
        · subst h5; simp at hdet
      · exact hspos.ne' hs0
    rw [eq_div_iff hden]
    have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (12:ℂ) ≠ 0) hk0)
      (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hA0))
    linear_combination ((c:ℂ) * (tau n (A, B, C) * (2 * A)) + 2*A*d) * hX
      + ((-(B' : ℂ) + s*I) * c - 12*k*a) * hτ
      - ((c:ℂ)*(-(B:ℂ) + s*I) + 2*A*d) * hB'C
      - 2*(a*(-(B:ℂ) + s*I) + 2*A*b) * hkC
      + ((4*A*C - B^2)*c + I*s*(B*c - 2*A*d)) * hdetC
      + (c*s^2) * Complex.I_sq + (-c) * hsC

end OMA.S_mo_93275.Pf

open OMA.S_mo_93275.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_93275.main := by
  intro n hn R P
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, w⟩ ⟨hx, hw, heq, hR, hP⟩
    refine ⟨⟨(6*x, y, w), by simp only; omega, ?_, dvd_mul_right 6 x, hR, hP⟩,
      1, 0, 0, 1, by norm_num, dvd_zero 6, ?_⟩
    · simp only
      linear_combination heq
    · simp only [Int.cast_one, Int.cast_zero, one_mul, add_zero, zero_mul, zero_add, div_one]
      apply Complex.ext <;> simp [OMA.S_mo_93275.root, OMA.S_mo_93275.tau] <;> ring
  · rintro ⟨x1, y1, w1⟩ ⟨hx1, hw1, he1, -, -⟩ ⟨x2, y2, w2⟩ ⟨hx2, hw2, he2, -, -⟩ h
    have hx1' : (0:ℝ) < x1 := by exact_mod_cast hx1
    have hx2' : (0:ℝ) < x2 := by exact_mod_cast hx2
    have hs0 := (sqrt_pos' n hn).ne'
    have him : Real.sqrt (24 * (n:ℝ) - 1) / (12 * (x1:ℝ)) =
        Real.sqrt (24 * (n:ℝ) - 1) / (12 * (x2:ℝ)) := congrArg Complex.im h
    have hre : -(y1:ℝ) / (12 * (x1:ℝ)) = -(y2:ℝ) / (12 * (x2:ℝ)) := congrArg Complex.re h
    rw [div_eq_div_iff (by positivity) (by positivity)] at him hre
    have hxx : (x1:ℝ) = x2 := by
      have := mul_left_cancel₀ hs0 him
      linarith
    have hxx' : x1 = x2 := by exact_mod_cast hxx
    subst hxx'
    have hyy : (y1:ℝ) = y2 := by
      have := mul_right_cancel₀ (by positivity : (12 * (x1:ℝ)) ≠ 0) hre
      linarith
    have hyy' : y1 = y2 := by exact_mod_cast hyy
    subst hyy'
    have hww : (24 * x1) * w1 = (24 * x1) * w2 := by
      simp only at he1 he2
      linarith
    have := mul_left_cancel₀ (by positivity : (24 * x1) ≠ 0) hww
    subst this
    rfl
  · rintro z ⟨⟨⟨A, B, C⟩, hA, hdisc, h6A, hR, hP⟩, a, b, c, d, hdet, h6c, rfl⟩
    obtain ⟨t, ht, e⟩ := surj_core n hn R P A B C a b c d hA hdisc h6A hR hP hdet h6c
    exact ⟨t, ht, e⟩
