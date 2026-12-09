import OMAReductions.R_oeis_a351327_R1

open OMA.S_oeis_a351327

theorem OMA.solution : OMA.R_oeis_a351327_R1.H1 := by
  let trapped : List ℕ := [2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 36, 49, 64, 81, 256, 324, 576, 1296, 3600, 11664,
    20736, 44100, 63504, 129600]
  have closed : trapped.all (fun z => decide (f z ∈ trapped)) = true := by decide +kernel
  have avoids : 1 ∉ trapped := by decide +kernel
  have small : ∀ z : Fin 26, z.val = 0 ∨ f^[3] z.val = 1 ∨ z.val ∈ trapped := by decide +kernel
  intro k limit term
  rcases small ⟨k,by omega⟩ with zero | reached | start
  · exact (term.1.ne' zero).elim
  · exact reached
  · obtain ⟨i,hit⟩ := term.2
    have stays (j : ℕ) : f^[j] k ∈ trapped := by
      induction j with
      | zero => exact start
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        simpa using List.all_eq_true.mp closed _ ih
    exact (avoids (hit ▸ stays i)).elim

/-- A prime dividing a squared digit product divides one nonzero decimal digit. -/
theorem OMA.prime_divisor_of_digit_image {p : ℕ} (hp : p.Prime) (k : ℕ) (h : p ∣ f k) :
    p < 10 := by
  have factor (l : List ℕ) (hall : ∀ d ∈ l, 0 < d ∧ d < 10) (hd : p ∣ l.prod) : p < 10 := by
    induction l with
    | nil => simp [hp.not_dvd_one] at hd
    | cons d l ih =>
      rcases hp.dvd_mul.mp (by simpa using hd) with h | h
      · exact (Nat.le_of_dvd (hall d (by simp)).1 h).trans_lt (hall d (by simp)).2
      · exact ih (fun x hx => hall x (by simp [hx])) h
  apply factor ((Nat.digits 10 k).filter (· ≠ 0)) _ (hp.dvd_of_dvd_pow h)
  intro d hd
  obtain ⟨mem, nz⟩ := List.mem_filter.mp hd
  exact ⟨by simpa using Nat.pos_of_ne_zero (of_decide_eq_true nz), Nat.digits_lt_base (by decide) mem⟩

private theorem three_step_hit {x y : ℕ} (hx : 1 < x) (first : f x = y)
    (hy : y ≠ 1) (second : f y = 100) :
    f^[3] x = 1 ∧ ∀ j : ℕ, j < 3 → f^[j] x ≠ 1 := by
  have third : f 100 = 1 := by decide +kernel
  constructor
  · change f (f (f x)) = 1
    rw [first, second, third]
  · intro j hj
    interval_cases j
    · exact hx.ne'
    · change f x ≠ 1
      rwa [first]
    · change f (f x) ≠ 1
      rw [first, second]
      decide

private theorem decimal_zero_padding (n t : ℕ) (hn : 0 < n) : f (10^t*n) = f n := by
  simp [f, Nat.digits_base_pow_mul (by decide : 1 < 10) hn]

/-- The 55225 witness in the Omega Institute formalization of Onnis's
Section 3 conjecture extends to arbitrary even decimal zero padding.
https://www.trureturing.org/research/onnis-2022-square-three-step-refutation/ -/
theorem OMA.onnis_padded_squares (t : ℕ) :
    let x := 55225 * 100^t
    x = (235 * 10^t)^2 ∧ f x = 250000 ∧ (f^[3] x = 1 ∧ ∀ j : ℕ, j < 3 → f^[j] x ≠ 1) ∧
      x ∉ Set.range f := by
  intro x
  have place : (100:ℕ)^t = 10^(2*t) := by rw [pow_mul]; rfl
  have sq : x = (235 * 10^t)^2 := by
    simp only [x,place,mul_pow, ← pow_mul]
    rw [Nat.mul_comm t 2]
    rfl
  have first : f x = 250000 := by
    dsimp [x]
    rw [place, Nat.mul_comm, decimal_zero_padding _ _ (by decide)]
    decide +kernel
  have hx : 1 < x := by
    dsimp [x]
    have := Nat.pow_pos (by decide : 0 < 100) (n := t)
    omega
  refine ⟨sq,first,three_step_hit hx first (by decide) (by decide +kernel),?_⟩
  rintro ⟨k, hk⟩
  have dvd : 47 ∣ x := dvd_mul_of_dvd_left (by decide : 47 ∣ 55225) _
  rw [← hk] at dvd
  have := OMA.prime_divisor_of_digit_image (by decide : Nat.Prime 47) k dvd
  omega

private def nonzeroDigitProduct (n : ℕ) : ℕ := ((Nat.digits 10 n).filter (· ≠ 0)).prod

/-- Splitting decimal digits into disjoint blocks preserves their nonzero product. -/
private theorem product_blocks {x y m : ℕ} (hx : (Nat.digits 10 x).length ≤ m)
    (hy : 0 < y) : nonzeroDigitProduct (x + 10^m * y) = nonzeroDigitProduct x * nonzeroDigitProduct y := by
  have h := Nat.digits_append_zeroes_append_digits
    (b := 10) (n := x) (m := y) (k := m - (Nat.digits 10 x).length) (by decide) hy
  rw [Nat.add_sub_of_le hx] at h
  unfold nonzeroDigitProduct
  rw [← h]
  simp

private theorem first_family (m : ℕ) (hm : 2 ≤ m) : f ((5 * (10^m + 1)) ^ 2) = 250000 := by
  have h := product_blocks (x := 25) (y := 50 + 10^m * 25) (m := m)
    (by exact (show (Nat.digits 10 25).length = 2 by decide) ▸ hm) (by positivity)
  have h' := product_blocks (x := 50) (y := 25) (m := m)
    (by exact (show (Nat.digits 10 50).length = 2 by decide) ▸ hm) (by decide)
  change (nonzeroDigitProduct _) ^ 2 = _
  rw [show (5 * (10^m + 1)) ^ 2 = 25 + 10^m * (50 + 10^m * 25) by ring, h, h']
  decide

private theorem second_family (m : ℕ) (hm : 4 ≤ m) : f ((5 * 10^m + 75) ^ 2) = 11025000000 := by
  have h := product_blocks (x := 5625) (y := 750 + 10^m * 25) (m := m)
    (by exact (show (Nat.digits 10 5625).length = 4 by decide) ▸ hm) (by positivity)
  have h' := product_blocks (x := 750) (y := 25) (m := m)
    (by have he : (Nat.digits 10 750).length = 3 := by decide
        omega) (by decide)
  change (nonzeroDigitProduct _) ^ 2 = _
  rw [show (5 * 10^m + 75) ^ 2 = 5625 + 10^m * (750 + 10^m * 25) by ring, h, h']
  decide


private theorem large_prime_of_residues {v : ℕ} (h2 : v % 2 = 1)
    (h3 : v % 3 = 2) (h5 : v % 5 ≠ 0) : ∃ p, p.Prime ∧ p ∣ v ∧ 10 ≤ p := by
  by_contra! no
  have hp : ∀ {p : ℕ}, p.Prime → p ∣ v → p = 7 := by
    intro p prime divides
    have bound := no p prime divides
    have cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      interval_cases p <;> first | decide | norm_num at prime
    have hz := Nat.mod_eq_zero_of_dvd divides
    rcases cases with rfl | rfl | rfl | rfl <;> omega
  have eqn := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : v ≠ 0) hp
  have h7 : 7^v.primeFactorsList.length % 3 = 1 := by rw [Nat.pow_mod]; simp
  omega

private theorem no_square_preimage {v r : ℕ} (h2 : v % 2 = 1) (h3 : v % 3 = 2)
    (h5 : v % 5 ≠ 0) (hv : v ∣ r) : r^2 ∉ Set.range f := by
  rintro ⟨k,hk⟩
  obtain ⟨p,prime,divides,bound⟩ := large_prime_of_residues h2 h3 h5
  have hd : p ∣ r^2 := dvd_pow (dvd_trans divides hv) (by decide)
  rw [← hk] at hd
  exact (not_lt_of_ge bound) (OMA.prime_divisor_of_digit_image prime k hd)

/-- For each m ≥ 2, a square ending in 25 first reaches 1 on step three
and has no predecessor. Compare Luca Onnis, arXiv:2203.03381v1, Section 3. -/
theorem OMA.onnis_square_family (m : ℕ) (hm : 2 ≤ m) :
    let x := (5*(10^m+1))^2
    x % 100 = 25 ∧ f x = 250000 ∧ (f^[3] x = 1 ∧ ∀ j : ℕ, j < 3 → f^[j] x ≠ 1) ∧
      x ∉ Set.range f := by
  intro x
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hm
  have hmod : x % 100 = 25 := by
    dsimp [x]
    rw [hr, pow_add]
    have e (a : ℕ) : (5*(10^2*a+1))^2 = 25 + 100*(2500*a^2+50*a) := by ring
    rw [e]
    omega
  have first := first_family m hm
  refine ⟨hmod,first,three_step_hit (by omega) first (by decide) (by decide +kernel),?_⟩
  apply no_square_preimage (v := 10^m+1)
  · rw [hr,pow_add]; omega
  · simp [Nat.add_mod,Nat.pow_mod]
  · rw [hr,pow_add]; omega
  · exact dvd_mul_left _ _

/-- A second family ends in 5625 and reaches 1 via a different first image.
It also has no predecessor for the squared digit-product map. -/
theorem OMA.onnis_second_square_family (m : ℕ) (hm : 4 ≤ m) :
    let x := (5*10^m+75)^2
    x % 10000 = 5625 ∧ f x = 11025000000 ∧ (f^[3] x = 1 ∧ ∀ j : ℕ, j < 3 → f^[j] x ≠ 1) ∧
      x ∉ Set.range f := by
  intro x
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hm
  have hmod : x % 10000 = 5625 := by
    dsimp [x]
    rw [hr,pow_add]
    have e (z : ℕ) : (5*(10^4*z)+75)^2 = 5625 + 10000*(250000*z^2+750*z) := by ring
    rw [e]
    omega
  have first := second_family m hm
  refine ⟨hmod,first,three_step_hit (by omega) first (by decide) (by decide +kernel),?_⟩
  let v := 2 * 10^(m-1) + 3
  have hm' : m-1 = 3+r := by omega
  apply no_square_preimage (v := v)
  · dsimp [v]; omega
  · dsimp [v]; simp [Nat.mul_mod,Nat.pow_mod]
  · dsimp [v]; rw [hm',pow_add]; omega
  · have root : 5*10^m + 75 = 25*v := by
      dsimp [v]
      rw [hr, show 4+r-1 = 3+r by omega,pow_add,pow_add]
      ring
    rw [root]
    exact dvd_mul_left _ _

/-- Each formula gives infinitely many distinct squares. -/
theorem OMA.onnis_families_strictMono :
    StrictMono (fun m : ℕ => (5*(10^m+1))^2) ∧
      StrictMono (fun m : ℕ => (5*10^m+75)^2) := by
  constructor <;> intro i j hij <;> dsimp <;> gcongr <;> decide
