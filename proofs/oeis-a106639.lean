import OMAStatements.S_oeis_a106639

open OMA.S_oeis_a106639 ArithmeticFunction

private theorem count_pos {n : ℕ} (h : 1 < n) : 1 ≤ cardFactors n := by
  rw [cardFactors_apply]
  cases he : n.primeFactorsList with
  | nil =>
    have hx := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    rw [he] at hx
    simp at hx
    omega
  | cons => simp

private theorem count_pair (x y : ℕ) (hx : 3 < x) (hy : 3 < y)
    (hd : 3 ∣ x ∨ 3 ∣ y) : 3 ≤ cardFactors x + cardFactors y := by
  have h3 : cardFactors 3 = 1 := by decide +kernel
  rcases hd with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hk' : 1 < k := by omega
    have hg := count_pos hk'
    have hy' := count_pos (n := y) (by omega)
    rw [hk, cardFactors_mul (by decide : (3:ℕ) ≠ 0) (by omega), h3]
    omega
  · have hk' : 1 < k := by omega
    have hg := count_pos hk'
    have hx' := count_pos (n := x) (by omega)
    rw [hk, cardFactors_mul (by decide : (3:ℕ) ≠ 0) (by omega), h3]
    omega

private theorem large (p : ℕ) (hp : p.Prime) (h : 16 < p) :
    7 ≤ cardFactors ((p-1)*p*(p+1)) := by
  have h2 : cardFactors 2 = 1 := by decide +kernel
  have h4 : cardFactors 4 = 2 := by decide +kernel
  have hh := count_pos (n := p) (by omega)
  have hnot (d : ℕ) (hd : d.Prime) (hlt : d < p) : ¬ d ∣ p := by
    intro hm
    have he := (Nat.prime_dvd_prime_iff_eq hd hp).mp hm
    omega
  have hn2 := hnot 2 (by decide) (by omega)
  have hn3 := hnot 3 (by decide) (by omega)
  have hp3 : p % 3 ≠ 0 := fun he => hn3 (Nat.dvd_of_mod_eq_zero he)
  rw [cardFactors_mul (Nat.mul_ne_zero (by omega : p-1 ≠ 0) (by omega : p ≠ 0)) (by omega),
    cardFactors_mul (by omega : p-1 ≠ 0) (by omega : p ≠ 0)]
  by_cases hm : p % 4 = 1
  · let x := (p-1)/4
    let y := (p+1)/2
    have hx : p-1 = 4*x := by dsimp [x]; omega
    have hy : p+1 = 2*y := by dsimp [y]; omega
    have hxy : x % 3 = 0 ∨ y % 3 = 0 := by
      have hxp := Nat.mod_lt x (by decide : 0 < 3)
      have hyp := Nat.mod_lt y (by decide : 0 < 3)
      have hpp := Nat.mod_lt p (by decide : 0 < 3)
      interval_cases e : p % 3 <;> interval_cases f : x % 3 <;> interval_cases g : y % 3 <;> omega
    have hc := count_pair x y (by omega) (by omega)
      (hxy.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero)
    rw [hx, hy, cardFactors_mul (by decide : (4:ℕ) ≠ 0) (by omega),
      cardFactors_mul (by decide : (2:ℕ) ≠ 0) (by omega), h4, h2]
    omega
  · let x := (p+1)/4
    let y := (p-1)/2
    have hx : p+1 = 4*x := by dsimp [x]; omega
    have hy : p-1 = 2*y := by dsimp [y]; omega
    have hxy : x % 3 = 0 ∨ y % 3 = 0 := by
      have hxp := Nat.mod_lt x (by decide : 0 < 3)
      have hyp := Nat.mod_lt y (by decide : 0 < 3)
      have hpp := Nat.mod_lt p (by decide : 0 < 3)
      interval_cases e : p % 3 <;> interval_cases f : x % 3 <;> interval_cases g : y % 3 <;> omega
    have hc := count_pair x y (by omega) (by omega)
      (hxy.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero)
    rw [hx, hy, cardFactors_mul (by decide : (4:ℕ) ≠ 0) (by omega),
      cardFactors_mul (by decide : (2:ℕ) ≠ 0) (by omega), h4, h2]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a106639.main := by
  intro p
  by_cases hp : p ≤ 16
  · interval_cases p <;> unfold distinguished <;> decide +kernel
  · constructor
    · intro h
      have := large p h.1.1 (by omega)
      omega
    · intro h
      simp at h
      omega