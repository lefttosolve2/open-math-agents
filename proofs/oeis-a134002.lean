import OMAStatements.S_oeis_a134002
import Mathlib

namespace A134

theorem core (n : ℕ) (hn : 0 < n) (x y : ℕ) (hyx : y ≤ x)
    (h : x ^ 2 + y ^ 2 = n ^ 2 + (n + 5) ^ 2) (hne : ¬(x = n + 5 ∧ y = n)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n * (n + 5) = a * (a + 5) + b * (b + 5) := by
  have hodd : Odd (x ^ 2 + y ^ 2) := by
    rw [h]
    exact ⟨n ^ 2 + 5 * n + 12, by ring⟩
  have hne2 : ¬Even (x ^ 2 + y ^ 2) := Nat.not_even_iff_odd.mpr hodd
  rw [Nat.even_add, Nat.even_pow' two_ne_zero, Nat.even_pow' two_ne_zero] at hne2
  have hsub : ¬Even (x - y) := by
    rw [Nat.even_sub hyx]
    exact hne2
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hsub
  have hx : x = y + (2 * k + 1) := by omega
  subst hx
  by_cases hk3 : 3 ≤ k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk3
    refine ⟨y + j + 1, j + 1, by omega, by omega, ?_⟩
    nlinarith [h]
  · exfalso
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · rcases le_or_gt y (n + 2) with h1 | h1
      · nlinarith [Nat.mul_le_mul h1 h1]
      · have h2 : n + 3 ≤ y := h1
        nlinarith [Nat.mul_le_mul h2 h2]
    · rcases le_or_gt y (n + 1) with h1 | h1
      · nlinarith [Nat.mul_le_mul h1 h1]
      · have h2 : n + 2 ≤ y := h1
        nlinarith [Nat.mul_le_mul h2 h2]
    · rcases lt_trichotomy y n with h1 | h1 | h1
      · have h2 : y + 1 ≤ n := h1
        nlinarith [Nat.mul_le_mul h2 h2]
      · exact hne ⟨by omega, h1⟩
      · have h2 : n + 1 ≤ y := h1
        nlinarith [Nat.mul_le_mul h2 h2]

theorem key_nat (n : ℕ) (hn : 0 < n) (x y : ℕ)
    (h : x ^ 2 + y ^ 2 = n ^ 2 + (n + 5) ^ 2) (h1 : ¬(x = n + 5 ∧ y = n))
    (h2 : ¬(x = n ∧ y = n + 5)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n * (n + 5) = a * (a + 5) + b * (b + 5) := by
  rcases le_total y x with hyx | hxy
  · exact core n hn x y hyx h h1
  · exact core n hn y x hxy (by rw [← h]; ring) (fun hh => h2 ⟨hh.2, hh.1⟩)

theorem nat_abs_sq (X : ℤ) : ((X.natAbs : ℕ) : ℤ) ^ 2 = X ^ 2 := by
  rw [Int.natCast_natAbs, sq_abs]

theorem key_int (n : ℕ) (hn : 0 < n) (X Y : ℤ)
    (h : X ^ 2 + Y ^ 2 = (n : ℤ) ^ 2 + ((n : ℤ) + 5) ^ 2)
    (hb : ¬((X ^ 2 = (n : ℤ) ^ 2 ∧ Y ^ 2 = ((n : ℤ) + 5) ^ 2) ∨
      (X ^ 2 = ((n : ℤ) + 5) ^ 2 ∧ Y ^ 2 = (n : ℤ) ^ 2))) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n * (n + 5) = a * (a + 5) + b * (b + 5) := by
  have e1 := nat_abs_sq X
  have e2 := nat_abs_sq Y
  refine key_nat n hn X.natAbs Y.natAbs ?_ ?_ ?_
  · have h3 : (((X.natAbs : ℕ) : ℤ)) ^ 2 + ((Y.natAbs : ℕ) : ℤ) ^ 2
        = (n : ℤ) ^ 2 + ((n : ℤ) + 5) ^ 2 := by rw [e1, e2]; exact h
    exact_mod_cast h3
  · rintro ⟨h1, h2⟩
    apply hb
    right
    rw [h1] at e1
    rw [h2] at e2
    constructor
    · rw [← e1]; push_cast; ring
    · rw [← e2]
  · rintro ⟨h1, h2⟩
    apply hb
    left
    rw [h1] at e1
    rw [h2] at e2
    constructor
    · rw [← e1]
    · rw [← e2]; push_cast; ring

theorem sq_inj (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have h1 : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · have : a = 0 := by linarith
    have : b = 0 := by linarith
    linarith

theorem zero_case (n g u v : ℕ) (hcop : Nat.gcd n (n + 5) = 1)
    (h : (((g : ℤ) * u) ^ 2 = (n : ℤ) ^ 2 ∧ ((g : ℤ) * v) ^ 2 = ((n : ℤ) + 5) ^ 2) ∨
      (((g : ℤ) * u) ^ 2 = ((n : ℤ) + 5) ^ 2 ∧ ((g : ℤ) * v) ^ 2 = (n : ℤ) ^ 2)) : g = 1 := by
  have hd : g ∣ Nat.gcd n (n + 5) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a1 : ((g : ℤ) * u) = (n : ℤ) := sq_inj _ _ (by positivity) (by positivity) h1
      have a2 : ((g : ℤ) * v) = (n : ℤ) + 5 := sq_inj _ _ (by positivity) (by positivity) h2
      have b1 : g * u = n := by exact_mod_cast a1
      have b2 : g * v = n + 5 := by exact_mod_cast a2
      exact Nat.dvd_gcd ⟨u, b1.symm⟩ ⟨v, b2.symm⟩
    · have a1 : ((g : ℤ) * u) = (n : ℤ) + 5 := sq_inj _ _ (by positivity) (by positivity) h1
      have a2 : ((g : ℤ) * v) = (n : ℤ) := sq_inj _ _ (by positivity) (by positivity) h2
      have b1 : g * u = n + 5 := by exact_mod_cast a1
      have b2 : g * v = n := by exact_mod_cast a2
      exact Nat.dvd_gcd ⟨v, b2.symm⟩ ⟨u, b1.symm⟩
  rw [hcop] at hd
  exact Nat.dvd_one.mp hd

theorem main' : ∀ n : ℕ, 0 < n →
    (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n * (n + 5) = a * (a + 5) + b * (b + 5)) →
    Nat.Prime (n^2 + (n+5)^2) := by
  intro n hn hno
  by_contra hp
  -- the case 5 ∣ n has an explicit solution
  by_cases h5 : 5 ∣ n
  · obtain ⟨m, rfl⟩ := h5
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    exact hno ⟨3 * t + 4, 4 * t + 2, by omega, by omega, by ring⟩
  have hcop : Nat.gcd n (n + 5) = 1 := by
    have hg1 : Nat.gcd n (n + 5) ∣ n := Nat.gcd_dvd_left _ _
    have hg2 : Nat.gcd n (n + 5) ∣ n + 5 := Nat.gcd_dvd_right _ _
    have hg3 : Nat.gcd n (n + 5) ∣ 5 := (Nat.dvd_add_right hg1).mp hg2
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hg3 with h | h
    · exact h
    · rw [h] at hg1
      exact absurd hg1 h5
  have hN2 : 2 ≤ n ^ 2 + (n + 5) ^ 2 := by nlinarith
  obtain ⟨r, hrd, hr1, hrN⟩ := Nat.exists_dvd_of_not_prime hN2 hp
  obtain ⟨s, hN⟩ := hrd
  have hs1 : s ≠ 1 := by
    rintro rfl
    exact hrN (by rw [hN, Nat.mul_one])
  have hsq : IsSquare (-1 : ZMod (n ^ 2 + (n + 5) ^ 2)) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hcop
  have hsqr : IsSquare (-1 : ZMod r) := ZMod.isSquare_neg_one_of_dvd ⟨s, hN⟩ hsq
  have hsqs : IsSquare (-1 : ZMod s) :=
    ZMod.isSquare_neg_one_of_dvd ⟨r, by rw [hN, Nat.mul_comm]⟩ hsq
  obtain ⟨c, d, hr⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hsqr
  obtain ⟨e, f, hs⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hsqs
  have hNz : (n : ℤ) ^ 2 + ((n : ℤ) + 5) ^ 2
      = ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) * ((e : ℤ) ^ 2 + (f : ℤ) ^ 2) := by
    have h0 := hN
    rw [hr, hs] at h0
    exact_mod_cast h0
  have hNodd : ¬Even (n ^ 2 + (n + 5) ^ 2) :=
    Nat.not_even_iff_odd.mpr ⟨n ^ 2 + 5 * n + 12, by ring⟩
  have hb1 : ((((c : ℤ) * e - d * f) ^ 2 = (n : ℤ) ^ 2 ∧
        ((c : ℤ) * f + d * e) ^ 2 = ((n : ℤ) + 5) ^ 2) ∨
      (((c : ℤ) * e - d * f) ^ 2 = ((n : ℤ) + 5) ^ 2 ∧
        ((c : ℤ) * f + d * e) ^ 2 = (n : ℤ) ^ 2)) := by
    by_contra hb
    exact hno (key_int n hn _ _ (by rw [hNz]; ring) hb)
  have hb2 : ((((c : ℤ) * e + d * f) ^ 2 = (n : ℤ) ^ 2 ∧
        ((c : ℤ) * f - d * e) ^ 2 = ((n : ℤ) + 5) ^ 2) ∨
      (((c : ℤ) * e + d * f) ^ 2 = ((n : ℤ) + 5) ^ 2 ∧
        ((c : ℤ) * f - d * e) ^ 2 = (n : ℤ) ^ 2)) := by
    by_contra hb
    exact hno (key_int n hn _ _ (by rw [hNz]; ring) hb)
  -- none of c, d, e, f is zero
  have hc : c ≠ 0 := by
    rintro rfl
    have e1 : (((0 : ℕ) : ℤ) * e - d * f) ^ 2 = ((d : ℤ) * f) ^ 2 := by push_cast; ring
    have e2 : (((0 : ℕ) : ℤ) * f + d * e) ^ 2 = ((d : ℤ) * e) ^ 2 := by push_cast; ring
    rw [e1, e2] at hb1
    have hd1 : d = 1 := zero_case n d f e hcop hb1
    subst hd1
    exact hr1 (by rw [hr]; norm_num)
  have hd : d ≠ 0 := by
    rintro rfl
    have e1 : ((c : ℤ) * e - ((0 : ℕ) : ℤ) * f) ^ 2 = ((c : ℤ) * e) ^ 2 := by push_cast; ring
    have e2 : ((c : ℤ) * f + ((0 : ℕ) : ℤ) * e) ^ 2 = ((c : ℤ) * f) ^ 2 := by push_cast; ring
    rw [e1, e2] at hb1
    have hc1 : c = 1 := zero_case n c e f hcop hb1
    subst hc1
    exact hr1 (by rw [hr]; norm_num)
  have he : e ≠ 0 := by
    rintro rfl
    have e1 : ((c : ℤ) * ((0 : ℕ) : ℤ) - d * f) ^ 2 = ((f : ℤ) * d) ^ 2 := by push_cast; ring
    have e2 : ((c : ℤ) * f + d * ((0 : ℕ) : ℤ)) ^ 2 = ((f : ℤ) * c) ^ 2 := by push_cast; ring
    rw [e1, e2] at hb1
    have hf1 : f = 1 := zero_case n f d c hcop hb1
    subst hf1
    exact hs1 (by rw [hs]; norm_num)
  have hf : f ≠ 0 := by
    rintro rfl
    have e1 : ((c : ℤ) * e - d * ((0 : ℕ) : ℤ)) ^ 2 = ((e : ℤ) * c) ^ 2 := by push_cast; ring
    have e2 : ((c : ℤ) * ((0 : ℕ) : ℤ) + d * e) ^ 2 = ((e : ℤ) * d) ^ 2 := by push_cast; ring
    rw [e1, e2] at hb1
    have he1 : e = 1 := zero_case n e c d hcop hb1
    subst he1
    exact hs1 (by rw [hs]; norm_num)
  have hc' : (0 : ℤ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hd' : (0 : ℤ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have he' : (0 : ℤ) < e := by exact_mod_cast Nat.pos_of_ne_zero he
  have hf' : (0 : ℤ) < f := by exact_mod_cast Nat.pos_of_ne_zero hf
  have hor : ((c : ℤ) * e - d * f) ^ 2 = ((c : ℤ) * e + d * f) ^ 2 ∨
      ((c : ℤ) * f + d * e) ^ 2 = ((c : ℤ) * e + d * f) ^ 2 := by
    rcases hb1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hb2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Or.inl (a1.trans b1.symm)
    · exact Or.inr (a2.trans b1.symm)
    · exact Or.inr (a2.trans b1.symm)
    · exact Or.inl (a1.trans b1.symm)
  rcases hor with h1 | h1
  · have h2 : 4 * ((c : ℤ) * e * (d * f)) = 0 := by linear_combination (-1 : ℤ) * h1
    have h3 : 0 < (c : ℤ) * e * (d * f) := mul_pos (mul_pos hc' he') (mul_pos hd' hf')
    linarith
  · have h2 : (c : ℤ) * f + d * e = (c : ℤ) * e + d * f :=
      sq_inj _ _ (by positivity) (by positivity) h1
    have h3 : ((c : ℤ) - d) * ((f : ℤ) - e) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · have h5 : c = d := by
        have : (c : ℤ) = d := by linarith
        exact_mod_cast this
      subst h5
      exact hNodd ⟨c ^ 2 * s, by rw [hN, hr]; ring⟩
    · have h5 : f = e := by
        have : (f : ℤ) = e := by linarith
        exact_mod_cast this
      subst h5
      exact hNodd ⟨r * f ^ 2, by rw [hN, hs]; ring⟩

end A134

theorem OMA.solution : type_of% @OMA.S_oeis_a134002.main := A134.main'
