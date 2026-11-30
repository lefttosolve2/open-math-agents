import OMAReductions.R_oeis_a192993_R1

namespace OMA.Aux_oeis_a192993_R1_H1

lemma sqdiff (N a b x y Lx Ly m : ℕ) (hx : a^2*10^Lx + x^2 = N) (hy : b^2*10^Ly + y^2 = N)
    (hmx : m ≤ Lx) (hmy : m ≤ Ly) : ((10:ℤ)^m) ∣ ((y:ℤ) - x) * (y + x) := by
  have e : ((y:ℤ) - x) * (y + x) = (a:ℤ)^2 * 10^Lx - (b:ℤ)^2*10^Ly := by
    have h1 : ((a^2*10^Lx + x^2 : ℕ) : ℤ) = ((b^2*10^Ly+y^2 : ℕ):ℤ) := by rw [hx, hy]
    push_cast at h1
    linear_combination (-1:ℤ) * h1
  rw [e]
  exact dvd_sub (Dvd.dvd.mul_left (pow_dvd_pow _ hmx) _) (Dvd.dvd.mul_left (pow_dvd_pow _ hmy) _)

lemma two_part (x y : ℤ) (n : ℕ) (hx : ¬ (2:ℤ) ∣ x) (h : (2:ℤ)^(n+2) ∣ (y - x)*(y + x)) :
    (2:ℤ)^(n+1) ∣ y - x ∨ (2:ℤ)^(n+1) ∣ y + x := by
  have h2 : (2:ℤ) ∣ (y - x)*(y + x) := dvd_trans (dvd_pow_self 2 (by omega)) h
  have hs : (2:ℤ) ∣ y - x := by
    rcases Int.prime_two.dvd_or_dvd h2 with h3 | h3 <;> omega
  have ht : (2:ℤ) ∣ y + x := by omega
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := ht
  have hst : (2:ℤ)^n ∣ s * t := by
    rw [hs, ht, pow_add] at h
    have e4 : (2:ℤ)^2 = 4 := by norm_num
    rw [e4] at h
    have h' : (2:ℤ)^n * 4 ∣ (s*t) * 4 := by
      have e : (2*s)*(2*t) = (s*t)*4 := by ring
      rw [← e]; exact h
    exact (mul_dvd_mul_iff_right (by norm_num : (4:ℤ) ≠ 0)).mp h'
  by_cases hs2 : (2:ℤ) ∣ s
  · have ht2 : ¬ (2:ℤ) ∣ t := by omega
    left
    rw [hs, pow_succ, mul_comm]
    exact mul_dvd_mul_left 2 (Int.prime_two.pow_dvd_of_dvd_mul_right n ht2 hst)
  · right
    rw [ht, pow_succ, mul_comm]
    exact mul_dvd_mul_left 2 (Int.prime_two.pow_dvd_of_dvd_mul_left n hs2 hst)

lemma half_pow (p a b : ℤ) (hp : Prime p) (n : ℕ) (h : p^(2*n) ∣ a*b) : p^n ∣ a ∨ p^n ∣ b := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have e1 := emultiplicity_lt_iff_not_dvd.mpr h1
  have e2 := emultiplicity_lt_iff_not_dvd.mpr h2
  have e3 := pow_dvd_iff_le_emultiplicity.mp h
  rw [emultiplicity_mul hp] at e3
  obtain ⟨m1, hm1⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt e1)
  obtain ⟨m2, hm2⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt e2)
  rw [← hm1] at e1 e3
  rw [← hm2] at e2 e3
  norm_cast at e1 e2 e3
  omega

end OMA.Aux_oeis_a192993_R1_H1

theorem OMA.solution : OMA.R_oeis_a192993_R1.H1 := by
  intro N x y z sx sy sz hxy hyz hx k hk
  obtain ⟨hx0, a, ha0, ha⟩ := sx
  obtain ⟨hy0, b, hb0, hb⟩ := sy
  obtain ⟨hz0, c, hc0, hc⟩ := sz
  have hLy : (Nat.digits 10 (x^2)).length ≤ (Nat.digits 10 (y^2)).length :=
    Nat.le_length_digits_le _ _ _ (Nat.pow_le_pow_left hxy.le _)
  have hLz : (Nat.digits 10 (x^2)).length ≤ (Nat.digits 10 (z^2)).length :=
    Nat.le_length_digits_le _ _ _ (Nat.pow_le_pow_left (hxy.trans hyz).le _)
  have dy := OMA.Aux_oeis_a192993_R1_H1.sqdiff N a b x y _ _ (2*k+2) ha hb hk (hk.trans hLy)
  have dz := OMA.Aux_oeis_a192993_R1_H1.sqdiff N a c x z _ _ (2*k+2) ha hc hk (hk.trans hLz)
  have h5 : ((5:ℤ)^(2*k+2)) ∣ (10:ℤ)^(2*k+2) := pow_dvd_pow_of_dvd (by norm_num) _
  have h2 : ((2:ℤ)^(2*k+2)) ∣ (10:ℤ)^(2*k+2) := pow_dvd_pow_of_dvd (by norm_num) _
  have p5 : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five
  have hxy' : (x:ℤ) < y := by exact_mod_cast hxy
  have hyz' : (y:ℤ) < z := by exact_mod_cast hyz
  have hx0' : (0:ℤ) < x := by exact_mod_cast hx0
  split_ifs with h5x
  · have hx2 : ¬ (2:ℤ) ∣ (x:ℤ) := by
      intro h
      have h' : 2 ∣ x := by exact_mod_cast h
      omega
    have y5 := OMA.Aux_oeis_a192993_R1_H1.half_pow 5 _ _ p5 (k+1)
      (by rw [show 2*(k+1) = 2*k+2 by ring]; exact h5.trans dy)
    have z5 := OMA.Aux_oeis_a192993_R1_H1.half_pow 5 _ _ p5 (k+1)
      (by rw [show 2*(k+1) = 2*k+2 by ring]; exact h5.trans dz)
    have y2 := OMA.Aux_oeis_a192993_R1_H1.two_part (x:ℤ) (y:ℤ) (2*k) hx2 (h2.trans dy)
    have z2 := OMA.Aux_oeis_a192993_R1_H1.two_part (x:ℤ) (z:ℤ) (2*k) hx2 (h2.trans dz)
    have key : ∃ t : ℤ, 0 < t ∧ t ≤ 2*z ∧ (5:ℤ)^(k+1) ∣ t ∧ (2:ℤ)^(2*k+1) ∣ t := by
      have s1 : ∀ A : ℤ, A ∣ (z:ℤ) - x → A ∣ (y:ℤ) - x → A ∣ (z:ℤ) - y := fun A p q => by
        have e : (z:ℤ) - y = ((z:ℤ) - x) - ((y:ℤ) - x) := by ring
        rw [e]; exact dvd_sub p q
      have s2 : ∀ A : ℤ, A ∣ (z:ℤ) + x → A ∣ (y:ℤ) + x → A ∣ (z:ℤ) - y := fun A p q => by
        have e : (z:ℤ) - y = ((z:ℤ) + x) - ((y:ℤ) + x) := by ring
        rw [e]; exact dvd_sub p q
      have a1 : ∀ A : ℤ, A ∣ (z:ℤ) - x → A ∣ (y:ℤ) + x → A ∣ (z:ℤ) + y := fun A p q => by
        have e : (z:ℤ) + y = ((z:ℤ) - x) + ((y:ℤ) + x) := by ring
        rw [e]; exact dvd_add p q
      have a2 : ∀ A : ℤ, A ∣ (z:ℤ) + x → A ∣ (y:ℤ) - x → A ∣ (z:ℤ) + y := fun A p q => by
        have e : (z:ℤ) + y = ((z:ℤ) + x) + ((y:ℤ) - x) := by ring
        rw [e]; exact dvd_add p q
      rcases y5 with h1 | h1 <;> rcases y2 with h2' | h2' <;> rcases z5 with h3 | h3 <;>
        rcases z2 with h4 | h4 <;>
      first
        | exact ⟨_, by omega, by omega, h1, h2'⟩
        | exact ⟨_, by omega, by omega, h3, h4⟩
        | exact ⟨_, by omega, by omega, s1 _ h3 h1, s2 _ h4 h2'⟩
        | exact ⟨_, by omega, by omega, s2 _ h3 h1, s1 _ h4 h2'⟩
        | exact ⟨_, by omega, by omega, a1 _ h3 h1, a2 _ h4 h2'⟩
        | exact ⟨_, by omega, by omega, a2 _ h3 h1, a1 _ h4 h2'⟩
    obtain ⟨t, ht0, htz, ht5, ht2⟩ := key
    have cop : IsCoprime ((2:ℤ)^(2*k+1)) ((5:ℤ)^(k+1)) := IsCoprime.pow (by norm_num)
    have hd := cop.mul_dvd ht2 ht5
    have hle := Int.le_of_dvd ht0 hd
    have fin : ((2:ℤ)^(2*k+1)) * (5:ℤ)^(k+1) ≤ 2 * z := hle.trans htz
    exact_mod_cast fin
  · have hx5 : ¬ (5:ℤ) ∣ (x:ℤ) := by
      intro h
      exact h5x (by exact_mod_cast h)
    have hC : (5:ℤ)^(2*k+2) ∣ (y:ℤ) - x ∨ (5:ℤ)^(2*k+2) ∣ (y:ℤ) + x := by
      have hd := h5.trans dy
      by_cases h : (5:ℤ) ∣ (y:ℤ) - x
      · have h' : ¬ (5:ℤ) ∣ (y:ℤ) + x := by omega
        exact Or.inl (p5.pow_dvd_of_dvd_mul_right _ h' hd)
      · exact Or.inr (p5.pow_dvd_of_dvd_mul_left _ h hd)
    have fin : (5:ℤ)^(2*k+2) ≤ 2 * z := by
      rcases hC with h | h
      · have hle := Int.le_of_dvd (by omega) h
        omega
      · have hle := Int.le_of_dvd (by omega) h
        omega
    exact_mod_cast fin
