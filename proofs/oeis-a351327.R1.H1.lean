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

namespace OMA.DecimalTerminal

private theorem padic_value {p n e : ℕ} [Fact p.Prime] (hn : n ≠ 0)
    (lo : p^e ∣ n) (hi : ¬ p^(e+1) ∣ n) : padicValNat p n = e := by
  rw [padicValNat_dvd_iff_le hn] at lo hi
  omega

private theorem even_of_nine_pow_mod_five {d : ℕ} (h : 9^d ≡ 1 [MOD 5]) : Even d := by
  rcases Nat.even_or_odd d with he | ⟨t, rfl⟩
  · exact he
  · have hs : 9 ^ (2 * t + 1) ≡ 4 [MOD 5] := by
      rw [pow_succ, pow_mul]
      simpa using ((show (9 : ℕ)^2 ≡ 1 [MOD 5] by decide).pow t).mul
        (show 9 ≡ 4 [MOD 5] by decide)
    exact False.elim ((by decide : ¬ (4 ≡ 1 [MOD 5])) (hs.symm.trans h))

/-- Repeating the last `k+4` decimal digits forces the exponents of nine to
differ by a multiple of `250 * 10^k`, independently of the fixed factor. -/
theorem decimal_period_dvd {k a b d : ℕ}
    (h : 9^(a+d) * 49^b ≡ 9^a * 49^b [MOD 10^(k+4)]) : 250 * 10^k ∣ d := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases hd : d = 0
  · simp [hd]
  have cop : (10^(k+4)).Coprime (9^a * 49^b) :=
    (((show Nat.Coprime 10 9 by decide).pow_right a).mul_right
      ((show Nat.Coprime 10 49 by decide).pow_right b)).pow_left _
  have h9 : 9^d ≡ 1 [MOD 10^(k+4)] := by
    apply Nat.ModEq.cancel_right_of_coprime cop
    simpa [pow_add, mul_left_comm, mul_assoc] using h
  have five : 5^(k+4) ∣ 10^(k+4) := pow_dvd_pow_of_dvd (by decide) _
  have two : 2^(k+4) ∣ 10^(k+4) := pow_dvd_pow_of_dvd (by decide) _
  have heven := even_of_nine_pow_mod_five
    (h9.of_dvd ((dvd_pow_self 5 (by omega : k+4 ≠ 0)).trans five))
  have positive : 1 < (9 : ℕ)^d := one_lt_pow₀ (by decide) hd
  have v2 := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt positive)).mp
    (h9.of_dvd two).symm.dvd'
  have lte2 := padicValNat.pow_two_sub_one (x := 9) (by decide) (by decide) hd heven
  have ord2plus : padicValNat 2 (9+1) = 1 := padic_value (by decide) (by decide) (by decide)
  have ord2minus : padicValNat 2 (9-1) = 3 := padic_value (by decide) (by decide) (by decide)
  have div2 : 2^(k+1) ∣ d := (padicValNat_dvd_iff_le hd).mpr (by omega)
  have h81 : 81^d ≡ 1 [MOD 5^(k+4)] := by
    have hs := (h9.of_dvd five).pow 2
    rw [← pow_mul, Nat.mul_comm d 2, pow_mul] at hs
    simpa using hs
  have v5 := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt
    (one_lt_pow₀ (by decide : 1 < (81 : ℕ)) hd))).mp h81.symm.dvd'
  have lte5 := padicValNat.pow_sub_pow (p := 5) (x := 81) (y := 1)
    (by decide) (by decide) (by decide) (by decide) hd
  simp only [one_pow] at lte5
  have ord5 : padicValNat 5 (81-1) = 1 := padic_value (by decide) (by decide) (by decide)
  have div5 : 5^(k+3) ∣ d := (padicValNat_dvd_iff_le hd).mpr (by omega)
  have prod := (((show Nat.Coprime 2 5 by decide).pow_left (k+1)).pow_right
    (k+3)).mul_dvd_of_dvd_of_dvd div2 div5
  have factor : 250 * 10^k = 2^(k+1) * 5^(k+3) := by
    rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow, pow_add, pow_add]
    ring
  rwa [factor]

/-- In any consecutive interval of one period, the final decimal blocks are distinct. -/
theorem decimal_injOn {k : ℕ} (hk : 4 ≤ k) (start b : ℕ) :
    Set.InjOn (fun a : ℕ => 9^a * 49^b % 10^k)
      (Set.Ico start (start + 10^k / 40)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 4 k]
  have width : 10^(k+4) / 40 = 250 * 10^k := by
    rw [pow_add, show (10 : ℕ)^4 = 250 * 40 by decide, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
    exact Nat.mul_comm _ _
  rw [width]
  intro x hx y hy eqv
  change start ≤ x ∧ x < start + 250 * 10 ^ k at hx
  change start ≤ y ∧ y < start + 250 * 10 ^ k at hy
  have gap {x y : ℕ} (lt : x < y)
      (eqv : 9^y * 49^b ≡ 9^x * 49^b [MOD 10^(k+4)]) : 250 * 10^k ≤ y-x := by
    apply Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
    apply decimal_period_dvd (k := k) (a := x) (b := b) (d := y-x)
    rwa [Nat.add_sub_of_le lt.le]
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have := gap hlt eqv.symm
    omega
  · exact heq
  · have := gap hgt eqv
    omega


end OMA.DecimalTerminal

namespace OMA.DecimalTerminal

open Filter
open scoped Topology

/-- Interpolate bounds on the decimal scales to arbitrary real window widths. -/
theorem decimal_scale_rpow_real {M : ℝ} {C : ℕ} (hM : 1 ≤ M)
    (h : ∀ k : ℕ, M ≤ 250 * (10 : ℝ)^k → C ≤ 2^k) :
    (C : ℝ) ≤ M ^ (Real.log 2 / Real.log 10) := by
  obtain ⟨k, hlow, hupp⟩ := exists_nat_pow_near hM (by norm_num : 1 < (10 : ℝ))
  rw [pow_succ] at hupp
  have pow_nonneg : 0 ≤ (10 : ℝ)^k := by positivity
  have bound := h k (by linarith)
  have base : (10 : ℝ) ^ (Real.log 2 / Real.log 10) = 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  calc
    (C : ℝ) ≤ (2 : ℝ)^k := by exact_mod_cast bound
    _ = ((10 : ℝ)^k) ^ (Real.log 2 / Real.log 10) := by
      rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (10 : ℝ)), mul_comm,
        Real.rpow_mul_natCast (by norm_num : 0 ≤ (10 : ℝ)), base]
    _ ≤ _ := Real.rpow_le_rpow pow_nonneg hlow
      (div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num)))

theorem decimal_scale_rpow {M C : ℕ} (hM : 1 ≤ M)
    (h : ∀ k : ℕ, M ≤ 250 * 10^k → C ≤ 2^k) :
    (C : ℝ) ≤ (M : ℝ) ^ (Real.log 2 / Real.log 10) := by
  apply decimal_scale_rpow_real (by exact_mod_cast hM)
  intro k hk
  exact h k (by exact_mod_cast hk)

/-- The same cutoff works for every count satisfying the decimal-scale bound. -/
theorem decimal_scale_density_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ C : ℕ, (∀ k : ℕ, M ≤ 250 * 10^k → C ≤ 2^k) →
      (C : ℝ) / M < ε := by
  let α := Real.log 2 / Real.log 10
  have hα : α < 1 := by
    apply (div_lt_one (Real.log_pos (by norm_num))).mpr
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have lim : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(1 - α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with M small hM C h
  have pos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  calc
    (C : ℝ) / M ≤ (M : ℝ) ^ α / M := div_le_div_of_nonneg_right
      (decimal_scale_rpow hM h) pos.le
    _ = (M : ℝ)^(-(1-α)) := by rw [neg_sub, Real.rpow_sub_one pos.ne']
    _ < ε := small


end OMA.DecimalTerminal

namespace OMA.DecimalTerminal

open OMA.S_oeis_a351327

private def suffixes : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => ((suffixes k).image (10 * ·)) ∪ ((suffixes k).image (1 + 10 * ·))

private theorem zero_mem (k : ℕ) : 0 ∈ suffixes k := by
  induction k with
  | zero => simp [suffixes]
  | succ k ih => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, ih, by simp⟩)

private theorem suffix_count (k : ℕ) : (suffixes k).card ≤ 2 ^ k := by
  induction k with
  | zero => simp [suffixes]
  | succ k ih =>
    change (_ ∪ _ : Finset ℕ).card ≤ _
    exact (Finset.card_union_le _ _).trans (by
      have h₁ := Finset.card_image_le (s := suffixes k) (f := (10 * ·))
      have h₂ := Finset.card_image_le (s := suffixes k) (f := (1 + 10 * ·))
      rw [pow_succ]
      omega)

private theorem ofDigits_mem (k : ℕ) (ds : List ℕ) (hd : ∀ d ∈ ds, d ≤ 1)
    (len : ds.length ≤ k) : Nat.ofDigits 10 ds ∈ suffixes k := by
  induction k generalizing ds with
  | zero =>
    have : ds = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, suffixes]
  | succ k ih =>
    cases ds with
    | nil => exact zero_mem _
    | cons d tail =>
      have ht := ih tail (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (by simpa only [List.length_cons, Nat.succ_le_succ_iff] using len)
      have hd' := hd d List.mem_cons_self
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, ht, by simp [Nat.ofDigits_cons]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, ht, by simp [Nat.ofDigits_cons]⟩)

private theorem digits_le_one {n : ℕ} (hn : f n = 1) :
    ∀ d ∈ Nat.digits 10 n, d ≤ 1 := by
  let ds := (Nat.digits 10 n).filter (· ≠ 0)
  have hp : ds.prod ^ 2 = 1 := hn
  have hp' : ds.prod = 1 := (pow_eq_one_iff_left (by decide : 2 ≠ 0)).mp hp
  intro d hd
  by_cases hz : d = 0
  · omega
  · have hm : d ∈ ds := List.mem_filter.mpr ⟨hd, by simpa⟩
    have hx : d ∣ ds.prod := List.dvd_prod hm
    rw [hp'] at hx
    exact (Nat.dvd_one.mp hx).le

private theorem remainder_mem {n : ℕ} (hn : f n = 1) (k : ℕ) :
    n % 10 ^ k ∈ suffixes k := by
  rw [Nat.self_mod_pow_eq_ofDigits_take k n (by decide)]
  exact ofDigits_mem _ _ (fun d hd => digits_le_one hn d (List.mem_of_mem_take hd))
    (List.length_take_le ..)

private theorem upper_suffix {n : ℕ} (hn : f n = 1) (k : ℕ) :
    n / 10000 % 10 ^ k ∈ suffixes k := by
  rw [show n / 10000 = Nat.ofDigits 10 ((Nat.digits 10 n).drop 4) from
    Nat.self_div_pow_eq_ofDigits_drop (p := 10) 4 n (by decide)]
  rw [Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by decide) _
    (fun d hd => Nat.digits_lt_base (by decide : 2 ≤ 10) (List.mem_of_mem_drop hd))]
  exact ofDigits_mem _ _ (fun d hd => digits_le_one hn d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
    (List.length_take_le ..)

private theorem parity_mod (x e : ℕ) (hx : x^2 ≡ 1 [MOD 80]) :
    x^e ≡ x^(e % 2) [MOD 80] := by
  calc x^e = x^(e % 2) * (x^2)^(e / 2) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
       _ ≡ _ [MOD 80] := by simpa using (Nat.ModEq.refl (x^(e % 2))).mul (hx.pow (e/2))

private theorem last_four {a b : ℕ} (hn : f (9^a * 49^b) = 1) :
    (9^a * 49^b) % 10000 = if b % 2 = 0 then 1 else 1001 := by
  let i : Fin 2 := ⟨a % 2, Nat.mod_lt _ (by decide)⟩
  let j : Fin 2 := ⟨b % 2, Nat.mod_lt _ (by decide)⟩
  have classify : ∀ r ∈ suffixes 4, ∀ e q : Fin 2,
      r % 80 = (9^e.val * 49^q.val) % 80 → r = if q.val = 0 then 1 else 1001 := by
    decide +kernel
  apply classify _ (remainder_mem hn 4) i j
  change (9^a * 49^b) % 10000 % 80 = _
  rw [Nat.mod_mod_of_dvd _ (by decide : 80 ∣ 10000)]
  exact (parity_mod 9 a (by decide)).mul (parity_mod 49 b (by decide))

/-- In any interval of at most 250·10^k exponents a, at most 2^k of the
squares 9^a·49^b reach 1 in one step. The bound is uniform in b and the interval start. -/
theorem terminal_interval (b start m k : ℕ) (len : m ≤ 250 * 10^k) :
    ((Finset.Ico start (start + m)).filter (fun a => f (9^a * 49^b) = 1)).card ≤ 2^k := by
  apply le_trans _ (suffix_count k)
  apply Finset.card_le_card_of_injOn (fun a => (9^a * 49^b) / 10000 % 10^k)
  · intro a ha
    exact upper_suffix (Finset.mem_filter.mp ha).2 k
  · intro a ha c hc h
    obtain ⟨ha, fa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hc, fc⟩ := Finset.mem_filter.mp hc
    have len' : m ≤ 10^(k+4) / 40 := by
      rw [pow_add]
      change m ≤ 10^k * 10000 / 40
      omega
    have subset : ∀ i ∈ Finset.Ico start (start + m),
        i ∈ Set.Ico start (start + 10^(k+4) / 40) := by
      intro i hi
      obtain ⟨lo, hi'⟩ := Finset.mem_Ico.mp hi
      exact ⟨lo, by omega⟩
    apply OMA.DecimalTerminal.decimal_injOn (k := k+4) (by omega) start b (subset _ ha) (subset _ hc)
    change (9^a * 49^b) % 10^(k+4) = (9^c * 49^b) % 10^(k+4)
    rw [Nat.add_comm k 4, pow_add]
    change (9^a * 49^b) % (10000*10^k) = (9^c * 49^b) % (10000*10^k)
    dsimp only at h
    rw [Nat.mod_mul, Nat.mod_mul, last_four fa, last_four fc, h]

/-- A terminal square uses a vanishing fraction of exponents in every long row. -/
theorem terminal_interval_bound (b start m : ℕ) (hm : 1 ≤ m) :
    (((Finset.Ico start (start + m)).filter (fun a => f (9^a * 49^b) = 1)).card : ℝ)
      ≤ (m : ℝ) ^ (Real.log 2 / Real.log 10) :=
  OMA.DecimalTerminal.decimal_scale_rpow hm (terminal_interval b start m)

/-- Number of exponent pairs whose normalized square goes directly to one in an arbitrary
square box of exponent pairs. -/
theorem terminal_box_bound (u v m : ℕ) (hm : 1 ≤ m) :
    (∑ b ∈ Finset.Ico v (v+m),
      (((Finset.Ico u (u+m)).filter (fun a => f (9^a * 49^b) = 1)).card : ℝ))
      ≤ (m : ℝ) ^ (1 + Real.log 2 / Real.log 10) := by
  calc
    _ ≤ ∑ _b ∈ Finset.Ico v (v+m), (m : ℝ) ^ (Real.log 2 / Real.log 10) :=
      Finset.sum_le_sum (fun b _ => terminal_interval_bound b u m hm)
    _ = _ := by
      rw [Real.rpow_add (by exact_mod_cast (show 0 < m by omega)), Real.rpow_one]
      simp [nsmul_eq_mul]

open Filter in
theorem terminal_density_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ b start : ℕ,
      (((Finset.Ico start (start + m)).filter (fun a => f (9^a * 49^b) = 1)).card : ℝ) / m < ε := by
  filter_upwards [OMA.DecimalTerminal.decimal_scale_density_uniform hε] with m h b start
  exact h _ (terminal_interval b start m)

end OMA.DecimalTerminal

namespace OMA.DecimalTerminal

open OMA.S_oeis_a351327

private theorem append_digit {d y : ℕ} (hd : 0 < d) (hle : d < 10)
    (hy : y ∈ Set.range f) : d^2 * y ∈ Set.range f := by
  obtain ⟨x, rfl⟩ := hy
  refine ⟨d + 10*x, ?_⟩
  unfold f
  rw [Nat.digits_add 10 (by decide) d x hle (Or.inl hd.ne')]
  simp [hd.ne', mul_pow]

private theorem power_preserves {q y : ℕ} (e : ℕ)
    (step : ∀ z ∈ Set.range f, q*z ∈ Set.range f)
    (hy : y ∈ Set.range f) : q^e * y ∈ Set.range f := by
  induction e with
  | zero => simpa using hy
  | succ k ih => simpa [pow_succ', mul_assoc] using step _ ih

/-- Construct a preimage by appending copies of the digits 2, 5, 3 and 7. -/
theorem normal_form_in_range (t a b : ℕ) : 100^t * 9^a * 49^b ∈ Set.range f := by
  have init : 1 ∈ Set.range f := ⟨1, by decide⟩
  have seven := power_preserves (q := 49) b (fun z hz => append_digit
    (d := 7) (by decide) (by decide) hz) init
  rw [mul_one] at seven
  have three := power_preserves (q := 9) a (fun z hz => append_digit
    (d := 3) (by decide) (by decide) hz) seven
  rw [mul_assoc]
  apply power_preserves t _ three
  intro z hz
  have h := append_digit (d := 5) (by decide) (by decide)
    (append_digit (d := 2) (by decide) (by decide) hz)
  simpa [← mul_assoc] using h

end OMA.DecimalTerminal

private theorem terminal_units {z : ℕ} (hit : f z = 1) : z%10 ≤ 1 := by
  by_cases nz : z = 0
  · simp [nz]
  by_cases hd : z%10 = 0
  · omega
  have mem : z%10 ∈ Nat.digits 10 z := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) nz]
    exact List.mem_cons_self
  have filtered : z%10 ∈ (Nat.digits 10 z).filter (· ≠ 0) := List.mem_filter.mpr ⟨mem,by simpa⟩
  have h := List.dvd_prod filtered
  have hprod : ((Nat.digits 10 z).filter (· ≠ 0)).prod = 1 :=
    (pow_eq_one_iff_left (by decide : 2 ≠ 0)).mp hit
  rw [hprod] at h
  exact (Nat.dvd_one.mp h).le

/-- After removing factors of 100 from a terminal image square, the remaining
square ends in 1 and has no prime factor other than 3 and 7. -/
theorem OMA.terminal_image_normal_form {s : ℕ} (hs : 0 < s) (image : s ∈ Set.range f)
    (hit : f s = 1) : ∃ t a b : ℕ,
      s = 100^t * 9^a * 49^b ∧ f (9^a * 49^b) = 1 ∧ (9^a * 49^b)%10 = 1 := by
  obtain ⟨x,hx⟩ := image
  let d := ((Nat.digits 10 x).filter (· ≠ 0)).prod
  have sq : d^2 = s := hx
  have nd : d ≠ 0 := by intro h; rw [h] at sq; simp at sq; omega
  obtain ⟨t,q,hq,root⟩ := Nat.exists_eq_pow_mul_and_not_dvd nd 10 (by decide)
  have nq : q ≠ 0 := by intro h; simp [h] at root; contradiction
  have shape : s = 10^(2*t)*q^2 := by rw [← sq,root,mul_pow,←pow_mul,Nat.mul_comm t 2]
  have tail : f (q^2) = 1 := by
    rw [shape] at hit
    simpa [f, Nat.digits_base_pow_mul (by decide : 1 < 10) (pow_pos (Nat.pos_of_ne_zero nq) 2)] using hit
  have mod_sq : q^2 % 10 = (q%10)^2 % 10 := Nat.pow_mod q 2 10
  have last := terminal_units tail
  have residue : q % 10 = 1 ∨ q % 10 = 9 := by
    let w := q%10
    change q^2 % 10 = w^2 % 10 at mod_sq
    have hw : w ≤ 9 := by dsimp [w]; omega
    have hnw : w ≠ 0 := fun e => hq (Nat.dvd_of_mod_eq_zero e)
    rw [mod_sq] at last
    change w = 1 ∨ w = 9
    interval_cases w <;> first | decide | contradiction
  have odd : ¬ 2 ∣ q := by omega
  have five : ¬ 5 ∣ q := by omega
  obtain ⟨a,k,h3,eqk⟩ := Nat.exists_eq_pow_mul_and_not_dvd nq 3 (by decide)
  have nk : k ≠ 0 := by intro h; simp [h] at eqk; contradiction
  have kdq : k ∣ q := ⟨3^a, by rw [eqk,Nat.mul_comm]⟩
  have qdd : q ∣ d := ⟨10^t, by rw [root,Nat.mul_comm]⟩
  have only7 {p : ℕ} (prime : p.Prime) (divides : p ∣ k) : p = 7 := by
    have pq := dvd_trans divides kdq
    have pd := dvd_trans pq qdd
    have hsmall := OMA.prime_divisor_of_digit_image prime x (dvd_pow pd (by decide : 2 ≠ 0))
    interval_cases p <;> first | rfl | contradiction
  let b := k.primeFactorsList.length
  have hk : k = 7^b := Nat.eq_prime_pow_of_unique_prime_dvd nk only7
  have normalized : q^2 = 9^a * 49^b := by
    rw [eqk,hk,mul_pow,pow_right_comm 3 a 2,pow_right_comm 7 b 2]
    rfl
  refine ⟨t,a,b,?_,normalized ▸ tail,?_⟩
  · rw [shape,normalized,← Nat.mul_assoc,pow_mul]
    rfl
  · rw [← normalized,mod_sq]
    rcases residue with h | h <;> rw [h] <;> decide

/-- Terminal states that can occur after an iteration are exactly the decimal
zero paddings of terminal squares supported on 3 and 7. -/
theorem OMA.terminal_image_iff {s : ℕ} (hs : 0 < s) :
    (s ∈ Set.range f ∧ f s = 1) ↔
    ∃ t a b : ℕ, s = 100^t * 9^a * 49^b ∧ f (9^a * 49^b) = 1 := by
  constructor
  · rintro ⟨image, hit⟩
    obtain ⟨t, a, b, shape, tail, _⟩ := OMA.terminal_image_normal_form hs image hit
    exact ⟨t, a, b, shape, tail⟩
  · rintro ⟨t, a, b, rfl, tail⟩
    refine ⟨OMA.DecimalTerminal.normal_form_in_range t a b, ?_⟩
    have h : (100 : ℕ)^t = 10^(2*t) := by rw [pow_mul]; rfl
    rw [h, Nat.mul_assoc, decimal_zero_padding _ _ (by positivity), tail]

open OMA.S_oeis_a351327

/-- A start reaching 1 in two steps has matching 2- and 5-adic valuations
in the product of its nonzero decimal digits. -/
theorem OMA.two_step_digit_product_balance {n : ℕ} (hit : f (f n) = 1) :
    padicValNat 2 ((Nat.digits 10 n).filter (· ≠ 0)).prod =
      padicValNat 5 ((Nat.digits 10 n).filter (· ≠ 0)).prod := by
  let d := ((Nat.digits 10 n).filter (· ≠ 0)).prod
  have hd : 0 < d := List.prod_pos fun x hx =>
    Nat.pos_of_ne_zero (of_decide_eq_true (List.mem_filter.mp hx).2)
  obtain ⟨t,a,b,h,_,_⟩ := OMA.terminal_image_normal_form
    (s := f n) (pow_pos hd 2) ⟨n,rfl⟩ hit
  change d ^ 2 = _ at h
  have v {p : ℕ} [Fact p.Prime] :
      2 * padicValNat p d =
        t * padicValNat p 100 + a * padicValNat p 9 + b * padicValNat p 49 := by
    have hv := congrArg (padicValNat p) h
    rw [padicValNat.mul (a := 100 ^ t * 9 ^ a) (b := 49 ^ b) (by positivity) (by positivity),
      padicValNat.mul (a := 100 ^ t) (b := 9 ^ a) (by positivity) (by positivity)] at hv
    simpa only [padicValNat.pow] using hv
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have v₂ := v (p := 2)
  have v₅ := v (p := 5)
  change padicValNat 2 d = padicValNat 5 d
  have hundred {p : ℕ} [Fact p.Prime] (h₂ : p^2 ∣ 100) (h₃ : ¬ p^3 ∣ 100) :
      padicValNat p 100 = 2 := by
    rw [padicValNat_dvd_iff_le (by decide : (100 : ℕ) ≠ 0)] at h₂ h₃
    omega
  have a₂ := hundred (p := 2) (by decide) (by decide)
  have a₅ := hundred (p := 5) (by decide) (by decide)
  have b₂ : padicValNat 2 9 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have b₅ : padicValNat 5 9 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have c₂ : padicValNat 2 49 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have c₅ : padicValNat 5 49 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [a₂,b₂,c₂] at v₂
  rw [a₅,b₅,c₅] at v₅
  omega

namespace OMA.DecimalTerminal

open Finset

private def digitFactor (d : ℕ) : ℕ := if d = 0 then 1 else d

private def digitWeight : ℕ → ℕ
  | 2 | 6 => 4
  | 4 => 2
  | 8 => 1
  | 5 => 16
  | _ => 8

/-- Product of the nonzero digits in the last `k` decimal places. -/
def wordProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => digitFactor (n % 10) * wordProduct k (n / 10)

private def wordWeight : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => digitWeight (n % 10) * wordWeight k (n / 10)

private def digitTwos : ℕ → ℕ
  | 2 | 6 => 1
  | 4 => 2
  | 8 => 3
  | _ => 0

private theorem value_from_powers {p e n : ℕ} [Fact p.Prime] (hn : n ≠ 0)
    (lo : p^e ∣ n) (hi : ¬ p^(e+1) ∣ n) : padicValNat p n = e := by
  rw [padicValNat_dvd_iff_le hn] at lo hi
  omega

private theorem digit_weight_identity {d : ℕ} (hd : d < 10) :
    digitWeight d * 2 ^ padicValNat 2 (digitFactor d) =
      8 * 2 ^ padicValNat 5 (digitFactor d) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have v2 : padicValNat 2 (digitFactor d) = digitTwos d := by
    apply value_from_powers <;> interval_cases d <;> decide
  have v5 : padicValNat 5 (digitFactor d) = (if d = 5 then 1 else 0) := by
    apply value_from_powers <;> interval_cases d <;> decide
  rw [v2, v5]
  interval_cases d <;> decide

private theorem factor_ne_zero (d : ℕ) : digitFactor d ≠ 0 := by
  by_cases hd : d = 0 <;> simp [digitFactor, hd]

private theorem wordProduct_ne_zero (k n : ℕ) : wordProduct k n ≠ 0 := by
  induction k generalizing n with
  | zero => simp [wordProduct]
  | succ k ih => exact mul_ne_zero (factor_ne_zero _) (ih _)

theorem wordProduct_eq_digits {k n : ℕ} (hn : n < 10^k) :
    wordProduct k n = ((Nat.digits 10 n).filter (· ≠ 0)).prod := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, wordProduct]
  | succ k ih =>
    have ht : n/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hn)
    rw [wordProduct, ih ht]
    by_cases hzero : n = 0
    · simp [hzero, digitFactor]
    · rw [Nat.digits_eq_cons_digits_div (by decide) hzero]
      by_cases hd : n % 10 = 0 <;> simp [digitFactor, hd]

private theorem word_weight_identity (k n : ℕ) :
    wordWeight k n * 2 ^ padicValNat 2 (wordProduct k n) =
      8^k * 2 ^ padicValNat 5 (wordProduct k n) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction k generalizing n with
  | zero => simp [wordWeight, wordProduct]
  | succ k ih =>
    rw [wordWeight, wordProduct, padicValNat.mul (factor_ne_zero _) (wordProduct_ne_zero _ _),
      padicValNat.mul (factor_ne_zero _) (wordProduct_ne_zero _ _), pow_add, pow_add, pow_succ]
    have hd := digit_weight_identity (Nat.mod_lt n (by decide : 0 < 10))
    have ht := ih (n / 10)
    calc
      _ = (digitWeight (n%10) * 2 ^ padicValNat 2 (digitFactor (n%10))) *
        (wordWeight k (n/10) * 2 ^ padicValNat 2 (wordProduct k (n/10))) := by ac_rfl
      _ = _ := by rw [hd, ht, pow_add]; ac_rfl

private theorem sum_digit_blocks (q : ℕ) (f : ℕ → ℕ) :
    (∑ n ∈ range (q*10), f n) = ∑ t ∈ range q, ∑ d ∈ range 10, f (t*10+d) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ (fun t => ∑ d ∈ range 10, f (t*10+d))]

private theorem word_weight_sum (k : ℕ) : (∑ n ∈ range (10^k), wordWeight k n) = 67^k := by
  induction k with
  | zero => simp [wordWeight]
  | succ k ih =>
    rw [pow_succ, sum_digit_blocks, pow_succ]
    have total : (∑ d ∈ range 10, digitWeight d) = 67 := by decide
    calc
      _ = ∑ t ∈ range (10^k), (∑ d ∈ range 10, digitWeight d) * wordWeight k t := by
        apply sum_congr rfl
        intro t _
        rw [sum_mul]
        apply sum_congr rfl
        intro d hd
        have hlt := mem_range.mp hd
        simp only [wordWeight]
        congr 2 <;> omega
      _ = _ := by rw [total, ← mul_sum, ih, mul_comm]

theorem balanced_word_count (k : ℕ) :
    8^k * ((range (10^k)).filter (fun n => padicValNat 2 (wordProduct k n) =
      padicValNat 5 (wordProduct k n))).card ≤ 67^k := by
  let S := (range (10^k)).filter (fun n => padicValNat 2 (wordProduct k n) =
    padicValNat 5 (wordProduct k n))
  calc
    _ = ∑ _n ∈ S, 8^k := by simp [S, mul_comm]
    _ = ∑ n ∈ S, wordWeight k n := by
      apply sum_congr rfl
      intro n hn
      have eq := word_weight_identity k n
      rw [(mem_filter.mp hn).2] at eq
      exact (Nat.eq_of_mul_eq_mul_right (by positivity) eq).symm
    _ ≤ ∑ n ∈ range (10^k), wordWeight k n := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := word_weight_sum k

/-- The bound counts all inputs below `10^k`, including words with leading zeros. -/
theorem balanced_decimal_count (k : ℕ) :
    8^k * ((range (10^k)).filter (fun n => padicValNat 2 ((Nat.digits 10 n).filter (· ≠ 0)).prod =
      padicValNat 5 ((Nat.digits 10 n).filter (· ≠ 0)).prod)).card ≤ 67^k := by
  convert balanced_word_count k using 3
  apply filter_congr
  intro n hn
  rw [wordProduct_eq_digits (mem_range.mp hn)]


end OMA.DecimalTerminal

namespace OMA.DecimalTerminal

open OMA.S_oeis_a351327
open Filter
open scoped Topology

def twoStepCount (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => f (f n) = 1)).card

private theorem twoStepCount_mono : Monotone twoStepCount := by
  intro i j h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private theorem count_interpolate (h : ∀ k, 8^k * twoStepCount (10^k) ≤ 67^k)
    {N : ℕ} (hN : 1 ≤ N) :
    (twoStepCount N : ℝ) ≤ (67 / 8 : ℝ) * (N : ℝ) ^ (Real.log (67/8) / Real.log 10) := by
  obtain ⟨k, low, high⟩ := exists_nat_pow_near (by exact_mod_cast hN : (1 : ℝ) ≤ N)
    (by norm_num : 1 < (10 : ℝ))
  have stop : N ≤ 10^(k+1) := by exact_mod_cast high.le
  have cap : (twoStepCount (10^(k+1)) : ℝ) ≤ (67 / 8 : ℝ)^(k+1) := by
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]
    exact_mod_cast h (k+1)
  let β := Real.log (67/8) / Real.log 10
  have beta_nonneg : 0 ≤ β := div_nonneg (Real.log_nonneg (by norm_num))
    (Real.log_nonneg (by norm_num))
  have base : (10 : ℝ)^β = 67/8 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have powers : (67/8 : ℝ)^k = ((10:ℝ)^k)^β := by
    rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (10 : ℝ)), mul_comm,
      Real.rpow_mul_natCast (by norm_num : 0 ≤ (10 : ℝ)), base]
  calc
    (twoStepCount N : ℝ) ≤ twoStepCount (10^(k+1)) := by exact_mod_cast twoStepCount_mono stop
    _ ≤ _ := cap
    _ = (67/8 : ℝ) * ((10 : ℝ)^k)^β := by rw [pow_succ', powers]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) low beta_nonneg) (by norm_num)

private theorem twoStepDensity_of_bound
    (h : ∀ k, 8^k * twoStepCount (10^k) ≤ 67^k) :
    Tendsto (fun N : ℕ => (twoStepCount N : ℝ) / N) atTop (𝓝 0) := by
  let β := Real.log (67/8) / Real.log 10
  have hβ : β < 1 := by
    apply (div_lt_one (Real.log_pos (by norm_num))).mpr
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have lim : Tendsto (fun N : ℕ => (N : ℝ)^(-(1-β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun N : ℕ => (67/8 : ℝ) * (N:ℝ)^(-(1-β))) atTop (𝓝 0) := by
    simpa using lim.const_mul (67/8)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => by positivity)) _ lim'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have pos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  calc
    (twoStepCount N : ℝ) / N ≤ ((67/8 : ℝ) * (N:ℝ)^β) / N :=
      div_le_div_of_nonneg_right (count_interpolate h hN) pos.le
    _ = _ := by rw [neg_sub, Real.rpow_sub_one pos.ne', mul_div_assoc]

end OMA.DecimalTerminal

namespace OMA.DecimalTerminal

open OMA.S_oeis_a351327
open Filter
open scoped Topology

/-- Up to and including two iterations, the proportion among k-digit words
is bounded by (67/80)^k. Words are padded on the left with zeros. -/
theorem two_step_power_count (k : ℕ) : 8^k * twoStepCount (10^k) ≤ 67^k := by
  apply le_trans _ (balanced_decimal_count k)
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn, hit⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hn, OMA.two_step_digit_product_balance hit⟩

/-- A power saving for starts below any positive cutoff. -/
theorem two_step_cutoff {N : ℕ} (hN : 1 ≤ N) :
    (twoStepCount N : ℝ) ≤ (67 / 8 : ℝ) * (N : ℝ) ^ (Real.log (67/8) / Real.log 10) :=
  count_interpolate two_step_power_count hN

/-- The set of starts reaching 1 within two iterations has natural density zero. -/
theorem two_step_density :
    Tendsto (fun N : ℕ => (twoStepCount N : ℝ) / N) atTop (𝓝 0) :=
  twoStepDensity_of_bound two_step_power_count

end OMA.DecimalTerminal

open OMA.S_oeis_a351327

namespace OMA.DecimalTerminal

private theorem smooth_digits (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    ∃ i j a b : ℕ, ((l.filter (· ≠ 0)).prod)^2 = 4^i * 25^j * 9^a * 49^b := by
  induction l with
  | nil => exact ⟨0,0,0,0,by simp⟩
  | cons d l ih =>
    obtain ⟨i,j,a,b,h⟩ := ih fun e he => hl e (by simp [he])
    by_cases hd : d = 0
    · exact ⟨i,j,a,b,by simpa [hd] using h⟩
    have hf : ∀ v : Fin 10, v.val ≠ 0 → ∃ i j a b : Fin 4,
        v.val^2 = 4^i.val * 25^j.val * 9^a.val * 49^b.val := by decide +kernel
    obtain ⟨x,y,u,v,hv⟩ := hf ⟨d,hl d (by simp)⟩ hd
    refine ⟨x.val+i,y.val+j,u.val+a,v.val+b,?_⟩
    rw [show ((d::l).filter (· ≠ 0)) = d :: l.filter (· ≠ 0) by simp [hd]]
    simp only [List.prod_cons, mul_pow, h, pow_add]
    change d^2 = _ at hv
    rw [hv]
    ring

private theorem smooth_image {n : ℕ} :
    ∃ t q c a b : ℕ, (q = 4 ∨ q = 25) ∧ f n = 100^t * (q^c * 9^a * 49^b) := by
  obtain ⟨i,j,a,b,h⟩ := smooth_digits (Nat.digits 10 n) fun _ h =>
    Nat.digits_lt_base (by decide) h
  change f n = _ at h
  rcases le_total i j with hij | hji
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact ⟨i,25,c,a,b,Or.inr rfl,by rw [h,pow_add,show (100:ℕ)=4*25 by decide,mul_pow]; ring⟩
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hji
    exact ⟨j,4,c,a,b,Or.inl rfl,by rw [h,pow_add,show (100:ℕ)=4*25 by decide,mul_pow]; ring⟩

private theorem have_preimage (q c a b : ℕ) (hq : q=4 ∨ q=25) :
    q^c * 9^a * 49^b ∈ Set.range f := by
  have start : 9^a*49^b ∈ Set.range f := by simpa using normal_form_in_range 0 a b
  rw [mul_assoc]
  rcases hq with rfl | rfl
  · exact power_preserves c (fun _ hz => append_digit (d := 2) (by decide) (by decide) hz) start
  · exact power_preserves c (fun _ hz => append_digit (d := 5) (by decide) (by decide) hz) start

private theorem padding (t z : ℕ) (hz : 0 < z) : f (100^t*z) = f z := by
  rw [show (100:ℕ)^t = 10^(2*t) by rw [pow_mul]; rfl]
  exact decimal_zero_padding _ _ hz

/-- The three-step conjecture is equivalent to a finite-depth test on the
two normalized three-parameter families of smooth squares. -/
theorem three_step_iff_normalized_squares :
    (∀ n, IsTerm n → f^[3] n = 1) ↔
      ∀ q c a b : ℕ, q = 4 ∨ q = 25 →
        let s := q^c * 9^a * 49^b
        f (f (f s)) = 1 → f (f s) = 1 := by
  constructor
  · intro main q c a b hq
    obtain ⟨n,hn⟩ := have_preimage q c a b hq
    dsimp
    rw [← hn]
    intro hit
    by_cases h0 : n=0
    · subst n
      decide
    apply main n
    exact ⟨Nat.pos_of_ne_zero h0,4,hit⟩
  · intro test
    have drop (n : ℕ) (hit : f (f (f (f n))) = 1) : f (f (f n)) = 1 := by
      obtain ⟨t,q,c,a,b,hq,hs⟩ := smooth_image (n:=n)
      have hz : 0 < q^c * 9^a * 49^b := by
        rcases hq with rfl | rfl <;> positivity
      rw [hs,padding _ _ hz] at hit ⊢
      exact test q c a b hq hit
    intro n hn
    obtain ⟨positive,i,h⟩ := hn
    clear positive
    induction i generalizing n with
    | zero =>
      have e : n = 1 := h
      subst n
      decide
    | succ i ih =>
      exact drop n (ih (f n) (by simpa only [Function.iterate_succ_apply] using h))


end OMA.DecimalTerminal

namespace OMA.DecimalTerminal

theorem nine_order_five_power (j : ℕ) :
    orderOf (9 : ZMod (5^(j+1))) = 2 * 5^j := by
  have hj : 1 < (5 : ℕ)^(j+1) := one_lt_pow₀ (by decide) (by omega)
  let : Fact (1 < (5 : ℕ)^(j+1)) := ⟨hj⟩
  have hchar : (5 : ℕ)^(j+1) ≠ 2 := by
    rw [pow_succ]
    have : 0 < (5 : ℕ)^j := pow_pos (by decide) _
    omega
  have order₁ : orderOf (-1 : ZMod (5^(j+1))) = 2 := by
    simp [orderOf_neg_one, ZMod.ringChar_zmod_n, hchar]
  have order₂ : orderOf (-9 : ZMod (5^(j+1))) = 5^j := by
    convert ZMod.orderOf_one_add_mul_prime (p := 5) (by decide) (by decide)
      (-2 : ℤ) (by decide) j using 2
    norm_num
  rw [show (9 : ZMod (5^(j+1))) = (-1) * (-9) by ring,
    (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, order₁, order₂]
  rw [order₁,order₂]
  exact (show Nat.Coprime 2 5 by decide).pow_right _


private theorem nine_mod_five (a : ℕ) : 9^a % 5 = 1 ∨ 9^a % 5 = 4 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- Powers of nine enumerate all unit square classes modulo every power of five. -/
theorem nine_covers_five_power (j r : ℕ) (hr : r < 5^(j+1))
    (hm : r % 5 = 1 ∨ r % 5 = 4) : ∃ a < 2 * 5^j, 9^a % 5^(j+1) = r := by
  classical
  let pairs := (Finset.range (5^j)).product ({1,4} : Finset ℕ)
  let residues := pairs.image fun z => 5*z.1+z.2
  have member {s : ℕ} (hs : s < 5^(j+1)) (h : s%5 = 1 ∨ s%5 = 4) : s ∈ residues := by
    apply Finset.mem_image.mpr
    refine ⟨(s/5,s%5), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hs
    · simpa using h
    · omega
  have card : residues.card ≤ (Finset.range (2*5^j)).card := by
    exact (Finset.card_image_le).trans_eq (by simp [pairs,Finset.card_product]; omega)
  let F := fun a : ℕ => 9^a % 5^(j+1)
  have mapsto : Set.MapsTo F (Finset.range (2*5^j)) residues := by
    intro a _
    apply member (Nat.mod_lt _ (by positivity))
    simpa [F,Nat.mod_mod_of_dvd _ (dvd_pow_self 5 (by omega : j+1 ≠ 0))] using nine_mod_five a
  have inj : Set.InjOn F (Finset.range (2*5^j)) := by
    intro a ha b hb h
    have ea := Finset.mem_range.mp ha
    have eb := Finset.mem_range.mp hb
    apply pow_injOn_Iio_orderOf (x := (9 : ZMod (5^(j+1))))
    · simpa [Set.mem_Iio,nine_order_five_power] using ea
    · simpa [Set.mem_Iio,nine_order_five_power] using eb
    · have hh : 9^a ≡ 9^b [MOD 5^(j+1)] := h
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 hh
  obtain ⟨a,ha,he⟩ := Finset.surjOn_of_injOn_of_card_le F mapsto inj card (member hr hm)
  exact ⟨a, Finset.mem_range.mp ha, he⟩


end OMA.DecimalTerminal

namespace OMA.DecimalTerminal

/-- Above a fixed admissible suffix, the next two decimal digits form a single
residue class modulo four when divisibility by the corresponding power of two
is imposed. -/
theorem next_pair_class {j z t : ℕ} :
    2^(j+2) ∣ 2^j*z + 10^j*t ↔ 4 ∣ z+t := by
  have h : 2^j*z + 10^j*t = 2^j*(z+5^j*t) := by
    rw [show (10:ℕ) = 2*5 by decide,mul_pow]
    ring
  rw [h,pow_add, show (2:ℕ)^2 = 4 by decide, Nat.mul_dvd_mul_iff_left (by positivity)]
  have hc : 5^j ≡ 1 [MOD 4] := by simpa using (show 5 ≡ 1 [MOD 4] by decide).pow j
  have hm : z+5^j*t ≡ z+t [MOD 4] := by simpa using (hc.mul_right t).add_left z
  exact hm.dvd_iff (by decide : 4 ∣ 4)

/-- Each of the 25 admissible next pairs includes each specified tens digit
in at least two choices. -/
theorem next_pair_count (z : ℕ) (digit : Fin 10) :
    ((Finset.range 100).filter fun t => 4 ∣ z+t).card = 25 ∧
    2 ≤ ((Finset.range 100).filter fun t => 4 ∣ z+t ∧ t/10 = digit.val).card := by
  let i : Fin 4 := ⟨z%4, Nat.mod_lt _ (by decide)⟩
  have h : ∀ t : ℕ, 4 ∣ z+t ↔ 4 ∣ i.val+t := by
    intro t
    change _ ↔ 4 ∣ z%4+t
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero, Nat.add_mod z t 4,
      Nat.add_mod (z%4) t 4,Nat.mod_mod]
  simp_rw [h]
  have all : ∀ (i : Fin 4) (d : Fin 10),
      ((Finset.range 100).filter fun t => 4 ∣ i.val+t).card = 25 ∧
      2 ≤ ((Finset.range 100).filter fun t => 4 ∣ i.val+t ∧ t/10=d.val).card := by
    decide +kernel
  exact all i digit


end OMA.DecimalTerminal
