import OMAReductions.R_Catalan_pillais_conjecture_R3

-- Credit: @MacChan1203
-- Keep the radical of the normalized shift until the final scaling step.
open UniqueFactorizationMonoid

theorem shift_radical_dvd {a b x y m n u v : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hm : 0 < m) (hn : 0 < n)
    (hu : u ∣ b * y ^ m) (hw : u + v ∣ a * x ^ n) :
    radical (u * v * (u + v)) ∣ b * y * radical v * (a * x) := by
  have strip : ∀ {d A z e : ℕ}, 0 < A → 0 < z → 0 < e →
      d ∣ A * z ^ e → radical d ∣ A * z := by
    intro d A z e hA hz he hd
    have hprod : A * z ^ e ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hA (Nat.pow_pos hz))
    have hstep : radical d ∣ radical A * radical (z ^ e) :=
      Nat.dvd_trans (radical_dvd_radical hd hprod) radical_mul_dvd
    rw [radical_pow z (Nat.ne_of_gt he)] at hstep
    exact Nat.dvd_trans hstep (Nat.mul_dvd_mul radical_dvd_self radical_dvd_self)
  exact Nat.dvd_trans radical_mul_dvd
    (Nat.mul_dvd_mul
      (Nat.dvd_trans radical_mul_dvd
        (Nat.mul_dvd_mul (strip hb hy hm hu) (Nat.dvd_refl _)))
      (strip ha hx hn hw))

/-- A square and a cube below the same height control the sixth power
of the product of their bases. -/
theorem square_cube_height {x y T : ℕ} (hx : x ^ 2 ≤ T) (hy : y ^ 3 ≤ T) :
    (x * y) ^ 6 ≤ T ^ 5 := by
  calc
    (x * y) ^ 6 = (x ^ 2) ^ 3 * (y ^ 3) ^ 2 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ T ^ 3 * T ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hx 3) (Nat.pow_le_pow_left hy 2)
    _ = T ^ 5 := (Nat.pow_add T 3 2).symm

theorem OMA.solution : OMA.R_Catalan_pillais_conjecture_R3.H2 := by
  intro a b c x y m n ha hb hc hx hy hm hn hpair heq
  let g := Nat.gcd (b * y ^ m) c
  let u := b * y ^ m / g
  let v := c / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hc
  have hu : g * u = b * y ^ m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : g * v = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hw : g * (u + v) = a * x ^ n := by rw [Nat.mul_add, hu, hv, heq]
  have xp : 0 < x := by omega
  have yp : 0 < y := by omega
  have bz : 0 < b * y ^ m := Nat.mul_pos hb (Nat.pow_pos yp)
  have up : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [show u = 0 by omega, Nat.mul_zero] at hu
    omega
  have vp : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [show v = 0 by omega, Nat.mul_zero] at hv
    omega
  refine ⟨g, u, v, hg, up, vp, Nat.coprime_div_gcd_div_gcd hg, hu, hv, hw, ?_⟩
  have hs := shift_radical_dvd (u := u) (v := v) (m := m) (n := n)
    ha hb xp yp (by omega) (by omega)
    (by rw [← hu]; exact Nat.dvd_mul_left u g)
    (by rw [← hw]; exact Nat.dvd_mul_left (u + v) g)
  have hd : radical (u * v * (u + v)) ∣ b * y * v * (a * x) :=
    Nat.dvd_trans hs (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.dvd_refl _) radical_dvd_self)
      (Nat.dvd_refl _))
  have scale : g * radical (u * v * (u + v)) ≤ a * b * c * (x * y) := by
    apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) (Nat.mul_pos xp yp))
    have key : g * (b * y * v * (a * x)) = a * b * c * (x * y) := by
      rw [← hv]
      ac_rfl
    rw [← key]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) hd
  have xl : x ^ n ≤ a * x ^ n := Nat.le_mul_of_pos_left _ ha
  have yl : y ^ m ≤ a * x ^ n := by
    rw [heq]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hb) (Nat.le_add_right _ _)
  have top : (x * y) ^ 6 ≤ (a * x ^ n) ^ 5 := by
    by_cases h : 3 ≤ m
    · exact square_cube_height (Nat.le_trans (Nat.pow_le_pow_right xp hn) xl)
        (Nat.le_trans (Nat.pow_le_pow_right yp h) yl)
    · have hn3 : 3 ≤ n := by
        apply Nat.le_of_not_lt
        intro e
        exact hpair (Prod.ext (show m = 2 by omega) (show n = 2 by omega))
      rw [Nat.mul_comm x y]
      exact square_cube_height (Nat.le_trans (Nat.pow_le_pow_right yp hm) yl)
        (Nat.le_trans (Nat.pow_le_pow_right xp hn3) xl)
  have H := Nat.pow_le_pow_left scale 6
  rw [Nat.mul_pow (a * b * c)] at H
  exact Nat.le_trans H (Nat.mul_le_mul_left _ top)
