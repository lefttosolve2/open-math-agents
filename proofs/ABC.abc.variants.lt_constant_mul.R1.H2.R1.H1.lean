import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1

namespace Split

lemma pick (a b : ℤ) (h : a * b * (a + b) ≠ 0) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ^ 2 + x * y + y ^ 2 = a ^ 2 + a * b + b ^ 2 ∧
      x * y * (x + y) = |a * b * (a + b)| := by
  have ha : a ≠ 0 := fun e => h (by simp [e])
  have hb : b ≠ 0 := fun e => h (by simp [e])
  have hc : a + b ≠ 0 := fun e => h (by simp [e])
  have key : ∀ x y : ℤ, 0 < x → 0 < y → x ^ 2 + x * y + y ^ 2 = a ^ 2 + a * b + b ^ 2 →
      (x * y * (x + y) = a * b * (a + b) ∨ x * y * (x + y) = -(a * b * (a + b))) →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ^ 2 + x * y + y ^ 2 = a ^ 2 + a * b + b ^ 2 ∧
        x * y * (x + y) = |a * b * (a + b)| := by
    intro x y hx hy e1 e2
    have hp : 0 < x * y * (x + y) := mul_pos (mul_pos hx hy) (by omega)
    refine ⟨x, y, hx, hy, e1, ?_⟩
    rcases e2 with e | e
    · rw [← e, abs_of_pos hp]
    · have : a * b * (a + b) = -(x * y * (x + y)) := by omega
      rw [this, abs_neg, abs_of_pos hp]
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · exact key (-a) (-b) (by omega) (by omega) (by ring) (Or.inr (by ring))
  · rcases lt_or_gt_of_ne hc with hc | hc
    · exact key b (-(a + b)) hb (by omega) (by ring) (Or.inl (by ring))
    · exact key (-a) (a + b) (by omega) hc (by ring) (Or.inr (by ring))
  · rcases lt_or_gt_of_ne hc with hc | hc
    · exact key a (-(a + b)) ha (by omega) (by ring) (Or.inl (by ring))
    · exact key (-b) (a + b) (by omega) hc (by ring) (Or.inr (by ring))
  · exact key a b ha hb rfl (Or.inl rfl)

lemma three (u v X : ℤ) (z : ℤ) (h1 : u ^ 2 + u * v + v ^ 2 = 9 * X)
    (h2 : (u * v * (u + v)) ^ 2 = (27 * z) ^ 2) : (3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v := by
  have h3 : (3 : ℤ) ∣ u * v * (u + v) := by
    have : (3 : ℤ) ∣ (u * v * (u + v)) ^ 2 := by
      rw [h2]
      exact ⟨243 * z ^ 2, by ring⟩
    exact Int.prime_three.dvd_of_dvd_pow this
  have h4 : (3 : ℤ) ∣ u - v := by
    have : (3 : ℤ) ∣ (u - v) ^ 2 := by
      refine ⟨3 * X - u * v, ?_⟩
      linear_combination h1
    exact Int.prime_three.dvd_of_dvd_pow this
  have hu : (3 : ℤ) ∣ u := by
    rcases Int.prime_three.dvd_or_dvd h3 with h | h
    · rcases Int.prime_three.dvd_or_dvd h with h | h
      · exact h
      · omega
    · omega
  exact ⟨hu, by omega⟩

end Split

theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1.H1 := by
  intro X z Y hz hcop heq hr
  obtain ⟨r, s, t, h1, h2, h3⟩ := hr
  have ht : t = -r - s := by omega
  subst ht
  obtain ⟨u, hu⟩ : ∃ u, u = r - s := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s - (-r - s) := ⟨_, rfl⟩
  have e1 : u ^ 2 + u * v + v ^ 2 = 9 * (X : ℤ) := by
    rw [hu, hv]
    linear_combination (-3 : ℤ) * h2
  have e2 : (u * v * (u + v)) ^ 2 = (27 * (z : ℤ)) ^ 2 := by
    have hX : (X : ℤ) = -(r * s + s * (-r - s) + (-r - s) * r) / 3 := by omega
    have h2' : 3 * (X : ℤ) = r ^ 2 + r * s + s ^ 2 := by linear_combination h2
    have disc : (u * v * (u + v)) ^ 2 = 4 * (r ^ 2 + r * s + s ^ 2) ^ 3
        - 27 * (r * s * (-r - s)) ^ 2 := by
      rw [hu, hv]
      ring
    rw [disc, ← h2', h3]
    linear_combination (-27 : ℤ) * heq
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := Split.three u v X z e1 e2
  have f1 : a ^ 2 + a * b + b ^ 2 = (X : ℤ) := by
    rw [ha, hb] at e1
    have : 9 * (a ^ 2 + a * b + b ^ 2) = 9 * (X : ℤ) := by linear_combination e1
    omega
  have f2 : (a * b * (a + b)) ^ 2 = (z : ℤ) ^ 2 := by
    rw [ha, hb] at e2
    have : 729 * (a * b * (a + b)) ^ 2 = 729 * (z : ℤ) ^ 2 := by linear_combination e2
    omega
  have f3 : |a * b * (a + b)| = (z : ℤ) := by
    have := (sq_eq_sq_iff_abs_eq_abs _ _).mp f2
    rwa [Nat.abs_cast] at this
  have hne : a * b * (a + b) ≠ 0 := by
    intro e
    rw [e, abs_zero] at f3
    omega
  obtain ⟨x, y, hx, hy, g1, g2⟩ := Split.pick a b hne
  lift x to ℕ using hx.le with p
  lift y to ℕ using hy.le with q
  have k1 : X = p ^ 2 + p * q + q ^ 2 := by
    have : (X : ℤ) = ((p ^ 2 + p * q + q ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [g1, f1]
    exact_mod_cast this
  have k2 : z = p * q * (p + q) := by
    have : (z : ℤ) = ((p * q * (p + q) : ℕ) : ℤ) := by
      push_cast
      rw [g2, f3]
    exact_mod_cast this
  refine ⟨p, q, by exact_mod_cast hx, by exact_mod_cast hy, ?_, k1, k2⟩
  refine Nat.coprime_of_dvd (fun l hl hlp hlq => ?_)
  have hlX : l ∣ X := by
    rw [k1, sq]
    exact dvd_add (dvd_add (hlp.mul_right _) (hlp.mul_right _)) (dvd_pow hlq two_ne_zero)
  have hlz : l ∣ z := by
    rw [k2]
    exact (hlp.mul_right _).mul_right _
  exact hl.not_dvd_one (hcop ▸ Nat.dvd_gcd hlX hlz)
