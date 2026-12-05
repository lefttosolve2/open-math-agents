import OMAReductions.R_oeis_a080262_R1_H1_R1_H2_R1
import Mathlib

/-!
# Euler: `a ^ 3 + 1 = c ^ 2` with `a` even forces `a = 2`

Proof by 2-descent, entirely in `ℤ` (no cube roots, no Eisenstein integers).

`c ^ 2 = (a + 1) (a ^ 2 - a + 1)`.

* If `3 ∤ a + 1` the two factors are coprime, so `a ^ 2 - a + 1` is a square, which is impossible
  for `a ≥ 2` because it lies strictly between `(a - 1) ^ 2` and `a ^ 2`.
* If `a + 1 = 3 u` then `c = 3 c'` and `u (3 u ^ 2 - 3 u + 1) = c' ^ 2` with coprime factors, so
  `u = A ^ 2` and `B ^ 2 = 3 A ^ 4 - 3 A ^ 2 + 1` with `A` odd.

The quartic is handled in homogeneous form (`a080262eu_descent`):
`B ^ 2 = 3 A ^ 4 - 3 A ^ 2 C ^ 2 + C ^ 4` with `A`, `C` odd and coprime forces `A ^ 2 = 1`.
Infinite descent on `|A|`: from `(2B - C²)(2B + C²) = 3 (2A² - C²)²` one gets
`2B - C² = q²`, `2B + C² = 3p²`, `2A² - C² = pq`; then `(3p - q)/2 = r²`, `(p + q)/2 = s²`,
`A² = r² s²`, and `4C² = (r² + 3s²)² - 12 s⁴`, whence `(r² + 3s²)/2 ∓ C` are `3e⁴` and `f⁴` with
`s² = e² f²` and `r² = 3e⁴ - 3e²f² + f⁴`: a new solution `(e, r, f)` with `|e| ≤ |A|`.
-/

/-- No square lies strictly between two consecutive squares. -/
theorem a080262eu_no_sq_between (x B : ℤ) (hx : 0 ≤ x) (h1 : x ^ 2 < B ^ 2)
    (h2 : B ^ 2 < (x + 1) ^ 2) : False := by
  rw [sq_lt_sq] at h1 h2
  rw [abs_of_nonneg hx] at h1
  rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ x + 1)] at h2
  omega

/-- An odd integer is nonzero. -/
theorem a080262eu_ne_zero (x : ℤ) (h : Odd x) : x ≠ 0 := by
  rintro rfl
  simp at h

/-- Coprime positive integers whose product is a `k`-th power are `k`-th powers. -/
theorem a080262eu_pow_of_mul (k : ℕ) (u v y : ℤ) (hu : 0 < u) (hv : 0 < v)
    (hc : IsCoprime u v) (h : u * v = y ^ k) : ∃ p q : ℤ, u = p ^ k ∧ v = q ^ k := by
  lift u to ℕ using hu.le
  lift v to ℕ using hv.le
  have hc' : Nat.Coprime u v := Nat.isCoprime_iff_coprime.mp hc
  have h' : u * v = y.natAbs ^ k := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc') h'
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc'.symm)
    (by rw [mul_comm]; exact h')
  exact ⟨s, t, by exact_mod_cast hs, by exact_mod_cast ht⟩

/-- Coprime positive integers whose product is `3 y ^ k`: one is `3 p ^ k`, the other `q ^ k`. -/
theorem a080262eu_three_pow_of_mul (k : ℕ) (u v y : ℤ) (hu : 0 < u) (hv : 0 < v)
    (hc : IsCoprime u v) (h : u * v = 3 * y ^ k) :
    (∃ p q : ℤ, u = 3 * p ^ k ∧ v = q ^ k) ∨ (∃ p q : ℤ, u = p ^ k ∧ v = 3 * q ^ k) := by
  have h3 : (3 : ℤ) ∣ u * v := ⟨y ^ k, h⟩
  rcases Int.prime_three.dvd_or_dvd h3 with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · left
    have hw : 0 < w := by linarith
    obtain ⟨p, q, hp, hq⟩ := a080262eu_pow_of_mul k w v y hw hv hc.of_mul_left_right
      (by linarith)
    exact ⟨p, q, by rw [hp], hq⟩
  · right
    have hw : 0 < w := by linarith
    obtain ⟨p, q, hp, hq⟩ := a080262eu_pow_of_mul k u w y hu hw hc.of_mul_right_right
      (by linarith)
    exact ⟨p, q, hp, by rw [hq]⟩

/-- Two integers with no common prime divisor are coprime. -/
theorem a080262eu_cop_of_prime (u v : ℤ)
    (h : ∀ l : ℤ, Prime l → l ∣ u → l ∣ v → False) : IsCoprime u v := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd hne
  exact h l (Nat.prime_iff_prime_int.mp hl)
    ((Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_left u v))
    ((Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_right u v))

/-- A prime dividing an odd integer does not divide `2`. -/
theorem a080262eu_odd_prime (l X : ℤ) (hl : Prime l) (hX : Odd X) (h : l ∣ X) (h2 : l ∣ 2) :
    False := by
  have h2l : (2 : ℤ) ∣ l := hl.irreducible.dvd_symm Int.prime_two.irreducible h2
  have h2X : (2 : ℤ) ∣ X := h2l.trans h
  rw [← even_iff_two_dvd] at h2X
  exact (Int.not_even_iff_odd.mpr hX) h2X

/-- The quartic descent: `B² = 3A⁴ - 3A²C² + C⁴` with `A`, `C` odd coprime forces `A² = 1`. -/
theorem a080262eu_descent : ∀ n : ℕ, ∀ A B C : ℤ, A.natAbs = n → Odd A → Odd C →
    IsCoprime A C → B ^ 2 = 3 * A ^ 4 - 3 * A ^ 2 * C ^ 2 + C ^ 4 → A ^ 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B0 C hn hA hC hAC h0
  obtain ⟨B, hB0, h⟩ : ∃ B : ℤ, 0 ≤ B ∧ B ^ 2 = 3 * A ^ 4 - 3 * A ^ 2 * C ^ 2 + C ^ 4 :=
    ⟨|B0|, abs_nonneg _, by rw [sq_abs]; exact h0⟩
  clear h0 B0
  have hA2 : Odd (A ^ 2) := hA.pow
  have hC2 : Odd (C ^ 2) := hC.pow
  have hA0 : A ≠ 0 := a080262eu_ne_zero A hA
  have hC0 : C ≠ 0 := a080262eu_ne_zero C hC
  have hC2pos : 0 < C ^ 2 := by positivity
  have hA2pos : 0 < A ^ 2 := by positivity
  have hY : Odd (2 * A ^ 2 - C ^ 2) := (even_two_mul _).sub_odd hC2
  have hYne : 2 * A ^ 2 - C ^ 2 ≠ 0 := a080262eu_ne_zero _ hY
  have hprod : (2 * B - C ^ 2) * (2 * B + C ^ 2) = 3 * (2 * A ^ 2 - C ^ 2) ^ 2 := by
    linear_combination 4 * h
  have hV : 0 < 2 * B + C ^ 2 := by linarith
  have hU : 0 < 2 * B - C ^ 2 := by
    have : 0 < (2 * B - C ^ 2) * (2 * B + C ^ 2) := by rw [hprod]; positivity
    exact (pos_iff_pos_of_mul_pos this).mpr hV
  have hUodd : Odd (2 * B - C ^ 2) := (even_two_mul _).sub_odd hC2
  have hcop : IsCoprime (2 * B - C ^ 2) (2 * B + C ^ 2) := by
    apply a080262eu_cop_of_prime
    intro l hl h1 h2
    have hl2 : ¬ l ∣ 2 := fun h => a080262eu_odd_prime l _ hl hUodd h1 h
    have hlC : l ∣ C := by
      have h2C : l ∣ 2 * C ^ 2 := by
        have := dvd_sub h2 h1
        have e : (2 * B + C ^ 2) - (2 * B - C ^ 2) = 2 * C ^ 2 := by ring
        rwa [e] at this
      exact hl.dvd_of_dvd_pow ((hl.dvd_or_dvd h2C).resolve_left hl2)
    have hlB : l ∣ B := by
      have h4B : l ∣ 2 * (2 * B) := by
        have := dvd_add h2 h1
        have e : (2 * B + C ^ 2) + (2 * B - C ^ 2) = 2 * (2 * B) := by ring
        rwa [e] at this
      exact (hl.dvd_or_dvd ((hl.dvd_or_dvd h4B).resolve_left hl2)).resolve_left hl2
    obtain ⟨c, hc⟩ := hlC
    obtain ⟨b, hb⟩ := hlB
    have hlA : ¬ l ∣ A := fun hA' => hl.not_isUnit (hAC.isUnit_of_dvd' hA' ⟨c, hc⟩)
    have hd : l ^ 2 ∣ 3 * A ^ 4 :=
      ⟨b ^ 2 + 3 * A ^ 2 * c ^ 2 - l ^ 2 * c ^ 4, by rw [hc, hb] at h; linear_combination -h⟩
    have hcopl : IsCoprime (l ^ 2) (A ^ 4) := ((hl.coprime_iff_not_dvd).mpr hlA).pow
    have h3 : l ^ 2 ∣ 3 := hcopl.dvd_of_dvd_mul_right hd
    have hl3 : l ∣ 3 := (dvd_pow_self l two_ne_zero).trans h3
    have h3l : (3 : ℤ) ∣ l := hl.irreducible.dvd_symm Int.prime_three.irreducible hl3
    have h93 : (3 : ℤ) ^ 2 ∣ 3 := (pow_dvd_pow_of_dvd h3l 2).trans h3
    exact absurd h93 (by decide)
  rcases a080262eu_three_pow_of_mul 2 _ _ _ hU hV hcop hprod with
    ⟨p, q, hp, hq⟩ | ⟨q, p, hq, hp⟩
  · -- `2B - C² = 3p²`, `2B + C² = q²` is impossible modulo 3
    exfalso
    have e : q ^ 2 - 2 * C ^ 2 = 3 * p ^ 2 := by linear_combination hp - hq
    have hz : ((q : ZMod 3)) ^ 2 - 2 * (C : ZMod 3) ^ 2 = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod 3) e
      push_cast at this
      rw [this]
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_mul]
    have hq0 : (q : ZMod 3) = 0 := by
      revert hz
      generalize (q : ZMod 3) = x
      generalize (C : ZMod 3) = y
      revert x y
      decide
    have h3q : (3 : ℤ) ∣ q := (ZMod.intCast_zmod_eq_zero_iff_dvd q 3).mp hq0
    have h3V : (3 : ℤ) ∣ 2 * B + C ^ 2 := by rw [hq]; exact dvd_pow h3q two_ne_zero
    have h3U : (3 : ℤ) ∣ 2 * B - C ^ 2 := ⟨p ^ 2, hp⟩
    exact Int.prime_three.not_isUnit (hcop.isUnit_of_dvd' h3U h3V)
  · -- `2B - C² = q²`, `2B + C² = 3p²`
    have e1 : 2 * C ^ 2 = 3 * p ^ 2 - q ^ 2 := by linear_combination hp - hq
    have hqodd : Odd q := by
      rw [hq] at hUodd
      exact (Int.odd_pow' two_ne_zero).mp hUodd
    have hpodd : Odd p := by
      have h3p : Odd (3 * p ^ 2) := by rw [← hp]; exact (even_two_mul _).add_odd hC2
      exact (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp h3p).2
    have hYsq : (2 * A ^ 2 - C ^ 2) ^ 2 = (p * q) ^ 2 := by
      rw [hq, hp] at hprod
      linarith
    have hp0 : p ≠ 0 := a080262eu_ne_zero p hpodd
    obtain ⟨p', q', hp'pos, e1', eY, hp'odd, hq'odd⟩ : ∃ p' q' : ℤ, 0 < p' ∧
        2 * C ^ 2 = 3 * p' ^ 2 - q' ^ 2 ∧ 2 * A ^ 2 - C ^ 2 = p' * q' ∧ Odd p' ∧ Odd q' := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hYsq with hY' | hY' <;>
        rcases lt_or_gt_of_ne hp0 with hpn | hpp
      · exact ⟨-p, -q, by linarith, by linear_combination e1, by linear_combination hY',
          hpodd.neg, hqodd.neg⟩
      · exact ⟨p, q, hpp, e1, hY', hpodd, hqodd⟩
      · exact ⟨-p, q, by linarith, by linear_combination e1, by linear_combination hY',
          hpodd.neg, hqodd⟩
      · exact ⟨p, -q, hpp, by linear_combination e1, by linear_combination hY',
          hpodd, hqodd.neg⟩
    clear e1 hYsq hp hq hpodd hqodd hp0
    obtain ⟨i, hi⟩ := hp'odd
    obtain ⟨j, hj⟩ := hq'odd
    subst hi hj
    have hRS : (3 * i - j + 1) * (i + j + 1) = A ^ 2 := by linarith
    have hRSodd : Odd ((3 * i - j + 1) * (i + j + 1)) := by rw [hRS]; exact hA2
    obtain ⟨hRodd, hSodd⟩ := Int.odd_mul.mp hRSodd
    have hRSpos : 0 < (3 * i - j + 1) * (i + j + 1) := by rw [hRS]; exact hA2pos
    have hRpos : 0 < 3 * i - j + 1 ∧ 0 < i + j + 1 := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hRSpos with h | h
      · exact h
      · exfalso; linarith [h.1, h.2]
    have hC4 : 2 * (2 * C ^ 2) = (3 * i - j + 1) * ((3 * i - j + 1) + 6 * (i + j + 1))
        + (i + j + 1) * (-3 * (i + j + 1)) := by linarith
    have hcopRS : IsCoprime (3 * i - j + 1) (i + j + 1) := by
      apply a080262eu_cop_of_prime
      intro l hl h1 h2
      have hl2 : ¬ l ∣ 2 := fun h => a080262eu_odd_prime l _ hl hRodd h1 h
      have hlA : l ∣ A := by
        have : l ∣ A ^ 2 := by rw [← hRS]; exact dvd_mul_of_dvd_left h1 _
        exact hl.dvd_of_dvd_pow this
      have hlC : l ∣ C := by
        have h4 : l ∣ 2 * (2 * C ^ 2) := by
          rw [hC4]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
        exact hl.dvd_of_dvd_pow
          ((hl.dvd_or_dvd ((hl.dvd_or_dvd h4).resolve_left hl2)).resolve_left hl2)
      exact hl.not_isUnit (hAC.isUnit_of_dvd' hlA hlC)
    obtain ⟨r, s, hr, hs⟩ := a080262eu_pow_of_mul 2 _ _ A hRpos.1 hRpos.2 hcopRS hRS
    have hrodd : Odd r := by
      rw [hr] at hRodd; exact (Int.odd_pow' two_ne_zero).mp hRodd
    have hsodd : Odd s := by
      rw [hs] at hSodd; exact (Int.odd_pow' two_ne_zero).mp hSodd
    have hr0 : r ≠ 0 := a080262eu_ne_zero r hrodd
    have hs0 : s ≠ 0 := a080262eu_ne_zero s hsodd
    have hArs : A ^ 2 = r ^ 2 * s ^ 2 := by rw [← hRS, hr, hs]
    have e4 : 4 * C ^ 2 = (r ^ 2 + 3 * s ^ 2) ^ 2 - 12 * s ^ 4 := by
      rw [hr, hs] at hC4; linarith
    obtain ⟨w, hw⟩ : ∃ w : ℤ, r ^ 2 + 3 * s ^ 2 = 4 * w := by
      obtain ⟨i', hi'⟩ := hrodd
      obtain ⟨j', hj'⟩ := hsodd
      exact ⟨i' ^ 2 + i' + 3 * j' ^ 2 + 3 * j' + 1, by rw [hi', hj']; ring⟩
    have hMN : (2 * w - C) * (2 * w + C) = 3 * s ^ 4 := by
      have hT : (r ^ 2 + 3 * s ^ 2) ^ 2 = (4 * w) ^ 2 := by rw [hw]
      linarith
    have hModd : Odd (2 * w - C) := (even_two_mul _).sub_odd hC
    have hs4pos : 0 < s ^ 4 := by positivity
    have hr2pos : 0 < r ^ 2 := by positivity
    have hs2pos : 0 < s ^ 2 := by positivity
    have hMNpos : 0 < 2 * w - C ∧ 0 < 2 * w + C := by
      have hpos : 0 < (2 * w - C) * (2 * w + C) := by rw [hMN]; linarith
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with h | h
      · exact h
      · exfalso; linarith [h.1, h.2]
    have hcopMN : IsCoprime (2 * w - C) (2 * w + C) := by
      apply a080262eu_cop_of_prime
      intro l hl h1 h2
      have hl2 : ¬ l ∣ 2 := fun h => a080262eu_odd_prime l _ hl hModd h1 h
      have hlC : l ∣ C := by
        have h2C : l ∣ 2 * C := by
          have := dvd_sub h2 h1
          have e : (2 * w + C) - (2 * w - C) = 2 * C := by ring
          rwa [e] at this
        exact (hl.dvd_or_dvd h2C).resolve_left hl2
      have hlA2 : l ∣ A ^ 2 * s ^ 2 := by
        have e : A ^ 2 * s ^ 2 = (2 * w - C) * (s ^ 4 - (2 * w + C) * s ^ 2)
            + (2 * w + C) * s ^ 4 := by
          linear_combination s ^ 2 * hArs + s ^ 4 * hw + s ^ 2 * hMN
        rw [e]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
      have hlA : l ∣ A := by
        rcases hl.dvd_or_dvd hlA2 with h | h
        · exact hl.dvd_of_dvd_pow h
        · have hls : l ∣ s := hl.dvd_of_dvd_pow h
          have : l ∣ A ^ 2 := by
            rw [hArs]; exact dvd_mul_of_dvd_right (dvd_pow hls two_ne_zero) _
          exact hl.dvd_of_dvd_pow this
      exact hl.not_isUnit (hAC.isUnit_of_dvd' hlA hlC)
    obtain ⟨e, f, hsum, hs4, hef⟩ : ∃ e f : ℤ, (2 * w - C) + (2 * w + C) = 3 * e ^ 4 + f ^ 4 ∧
        s ^ 4 = e ^ 4 * f ^ 4 ∧ IsCoprime e f := by
      rcases a080262eu_three_pow_of_mul 4 _ _ s hMNpos.1 hMNpos.2 hcopMN hMN with
        ⟨e, f, he, hf⟩ | ⟨f, e, hf, he⟩
      · refine ⟨e, f, by rw [he, hf], ?_, ?_⟩
        · have := hMN; rw [he, hf] at this; linarith
        · rw [he, hf] at hcopMN
          exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp hcopMN.of_mul_left_right
      · refine ⟨e, f, by rw [he, hf]; ring, ?_, ?_⟩
        · have := hMN; rw [hf, he] at this; linarith
        · rw [hf, he] at hcopMN
          exact ((IsCoprime.pow_iff (by norm_num) (by norm_num)).mp
            hcopMN.of_mul_right_right).symm
    have hs2 : s ^ 2 = e ^ 2 * f ^ 2 := by
      have hsq : (s ^ 2) ^ 2 = (e ^ 2 * f ^ 2) ^ 2 := by linear_combination hs4
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
      · exact h
      · exfalso; nlinarith [sq_nonneg (e * f)]
    have hr2 : r ^ 2 = 3 * e ^ 4 - 3 * e ^ 2 * f ^ 2 + f ^ 4 := by linarith
    have hefodd : Odd (e ^ 2 * f ^ 2) := by rw [← hs2]; exact hsodd.pow
    have heodd : Odd e := (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp hefodd).1
    have hfodd : Odd f := (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp hefodd).2
    have he0 : e ≠ 0 := a080262eu_ne_zero e heodd
    have hf0 : f ≠ 0 := a080262eu_ne_zero f hfodd
    have he2pos : 0 < e ^ 2 := by positivity
    have hf2pos : 0 < f ^ 2 := by positivity
    have hA' : A ^ 2 = r ^ 2 * f ^ 2 * e ^ 2 := by rw [hArs, hs2]; ring
    have he2 : e ^ 2 = 1 := by
      rcases lt_or_ge (e ^ 2) (A ^ 2) with hlt | hge
      · have hlt' : e.natAbs < n := by rw [← hn]; exact Int.natAbs_lt_iff_sq_lt.mpr hlt
        exact ih e.natAbs hlt' e r f rfl heodd hfodd hef hr2
      · have hle : r ^ 2 * f ^ 2 * e ^ 2 ≤ 1 * e ^ 2 := by linarith
        have hrf : r ^ 2 * f ^ 2 ≤ 1 := le_of_mul_le_mul_right hle he2pos
        have h1 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ f ^ 2 by linarith) (sq_nonneg r)
        have h2 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ r ^ 2 by linarith) (sq_nonneg f)
        have hr1 : r ^ 2 = 1 := by linarith
        have hf1 : f ^ 2 = 1 := by linarith
        have hf4 : f ^ 4 = 1 := by rw [show f ^ 4 = (f ^ 2) ^ 2 by ring, hf1]; norm_num
        have hz : e ^ 2 * (e ^ 2 - 1) = 0 := by
          rw [hr1, hf4, hf1] at hr2; linarith
        rcases mul_eq_zero.mp hz with h | h
        · linarith
        · linarith
    have he4 : e ^ 4 = 1 := by rw [show e ^ 4 = (e ^ 2) ^ 2 by ring, he2]; norm_num
    have hr2' : r ^ 2 = (f ^ 2) ^ 2 - 3 * f ^ 2 + 3 := by
      rw [he4, he2] at hr2; linarith
    have hf2 : f ^ 2 = 1 := by
      obtain ⟨m, hm⟩ : Odd (f ^ 2) := hfodd.pow
      by_contra hne
      have hg : 3 ≤ f ^ 2 := by omega
      exact a080262eu_no_sq_between (f ^ 2 - 2) r (by linarith)
        (by rw [hr2']; linarith) (by rw [hr2']; linarith)
    have hr1 : r ^ 2 = 1 := by rw [hr2', hf2]; norm_num
    rw [hA', hr1, he2, hf2]; norm_num

theorem OMA.solution : OMA.R_oeis_a080262_R1_H1_R1_H2_R1.H2 := by
  intro a c ha hev hnp h
  have hz : ((c : ℤ)) ^ 2 = ((a : ℤ) + 1) * ((a : ℤ) ^ 2 - a + 1) := by
    have : ((a : ℤ)) ^ 3 + 1 = (c : ℤ) ^ 2 := by exact_mod_cast h
    linear_combination -this
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  by_cases h3 : (3 : ℤ) ∣ (a : ℤ) + 1
  · obtain ⟨u, hu⟩ := h3
    have hx : (a : ℤ) = 3 * u - 1 := by linarith
    have h9 : (c : ℤ) ^ 2 = 9 * (u * (3 * u ^ 2 - 3 * u + 1)) := by rw [hz, hx]; ring
    have h3c : (3 : ℤ) ∣ c := Int.prime_three.dvd_of_dvd_pow
      (⟨3 * (u * (3 * u ^ 2 - 3 * u + 1)), by rw [h9]; ring⟩ : (3 : ℤ) ∣ (c : ℤ) ^ 2)
    obtain ⟨c', hc'⟩ := h3c
    have hc2 : u * (3 * u ^ 2 - 3 * u + 1) = c' ^ 2 := by rw [hc'] at h9; linarith
    have hupos : 0 < u := by linarith
    have hvpos : 0 < 3 * u ^ 2 - 3 * u + 1 := by nlinarith
    have hcop : IsCoprime u (3 * u ^ 2 - 3 * u + 1) := ⟨-(3 * u - 3), 1, by ring⟩
    obtain ⟨A, B, hA, hB⟩ := a080262eu_pow_of_mul 2 _ _ c' hupos hvpos hcop hc2
    have huodd : Odd u := by
      obtain ⟨k, hk⟩ := hev
      have hak : (a : ℤ) = 2 * k := by rw [hk]; push_cast; ring
      rw [Int.odd_iff]; omega
    have hAodd : Odd A := by
      rw [hA] at huodd; exact (Int.odd_pow' two_ne_zero).mp huodd
    have hdesc := a080262eu_descent A.natAbs A B 1 rfl hAodd odd_one isCoprime_one_right
      (by rw [← hB, hA]; ring)
    have ha2' : (a : ℤ) = 2 := by rw [hx, hA, hdesc]; norm_num
    have ha2 : a = 2 := by exact_mod_cast ha2'
    exact hnp ⟨3, by rw [ha2]⟩
  · have hcop3 : IsCoprime (3 : ℤ) ((a : ℤ) + 1) := Int.prime_three.coprime_iff_not_dvd.mpr h3
    have hcop : IsCoprime ((a : ℤ) + 1) ((a : ℤ) ^ 2 - a + 1) := by
      have := hcop3.symm.add_mul_left_right ((a : ℤ) - 2)
      have e : (3 : ℤ) + ((a : ℤ) + 1) * ((a : ℤ) - 2) = (a : ℤ) ^ 2 - a + 1 := by ring
      rwa [e] at this
    obtain ⟨p, q, hp, hq⟩ := a080262eu_pow_of_mul 2 _ _ (c : ℤ) (by linarith) (by nlinarith)
      hcop hz.symm
    exact a080262eu_no_sq_between ((a : ℤ) - 1) q (by linarith)
      (by rw [← hq]; linarith) (by rw [← hq]; linarith)
