import OMAReductions.R_mo_306499_R1_H4_R1

-- Step mo-306499.R1.H4.R1.H3: hypothesis H3 of reduction mo-306499.R1.H4.R1
-- Credit: @StefanSpengler
-- H3 := ∀ f : ℕ → ℕ, (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) → f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) → ∀ n : ℕ, 1 < n → (∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ a g : ℕ, (g ≤ 17 ∨ (g % 2 = 1 ∧ 5 * ∑ e ∈ g.properDivisors, e ≤ 3 * g) ∨ (g % 2 = 0 ∧ 10 * ∑ e ∈ g.properDivisors, e ≤ 9 * g)) ∧ (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g) → ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-!
# Small powers or powers deficient with a margin: the orbit is eventually periodic

Suppose the orbit of `n` never repeats and from some point on every member is `a ^ g` with `a`
not a perfect power and `g ≤ 17`, or `g` odd with `5 * s(g) ≤ 3 * g`, or `g` even with
`10 * s(g) ≤ 9 * g`, where `s(g) = σ(g) - g`. Put `L = log (a ^ g)`.

* For `g ≤ 17` the members are eventually so large that `17 < a`, and exactly as in
  `mo-306499.R1.H3`: `L' = log P(g) + (s(g) / g) * L` with `P(g) ≤ 1728`; after `g = 6` the next
  power is not divisible by `3` and after `g = 12` it is odd.
* For the other two classes no information on overlaps is needed: the product over the union is
  at most `P(g) * a ^ s(g)`, so `L' ≤ log P(g) + s(g) * log a`. Since `P(g) ^ 2 = g ^ τ(g)` and
  `τ(g) ≤ 2 * ⌊√g⌋`, one gets `log P(g) ≤ g / 50 + C₀` with an absolute constant `C₀`. The margin
  in `s(g) / g` (`3 / 5` against weight `70`, `9 / 10` against weight at least `100`) pays for
  the factor `103` of the next weight and for `log P(g)`, because `log a ≥ log 2 ≥ 1 / 2`.

With the weights of `mo-306499.R1.H3` (`w 6 = 103`, `w 12 = 100`, `w g = 70` for odd `g`,
`w g = 100` otherwise) the quantity `V = w g * L` satisfies `V' ≤ C + (99 / 100) * V` in both
cases, so it stays bounded, and a bounded orbit without repetition is impossible.
-/

namespace OMA.Aux_mo_306499_R1_H4_R1_H3

open Finset

theorem nonpow_two : ∀ b k : ℕ, b ^ k = 2 → k = 1 := fun _ _ h =>
  (Nat.prime_two.pow_eq_iff.mp h).2

/-- A number that is not a perfect power is at least `2`. -/
theorem two_le_of_nonpow {a : ℕ} (ha : ∀ b k : ℕ, b ^ k = a → k = 1) : 2 ≤ a := by
  by_contra h
  have h01 : a = 0 ∨ a = 1 := by omega
  rcases h01 with rfl | rfl
  · have := ha 0 2 (by norm_num)
    omega
  · have := ha 1 2 (by norm_num)
    omega

/-- Without overlap the product over the union splits. -/
theorem prod_formula {a g : ℕ} (ha : 2 ≤ a) (h : g < a) :
    ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x
      = (∏ d ∈ g.divisors, d) * a ^ (∑ e ∈ g.properDivisors, e) := by
  have hdisj : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx'
    have h1 : a ^ e ≤ g := Nat.divisor_le hx
    have h2 : 0 < e := Nat.pos_of_mem_properDivisors he
    have h3 : a ≤ a ^ e := Nat.le_self_pow h2.ne' a
    omega
  rw [Finset.prod_union hdisj,
    Finset.prod_image (fun x _ y _ hxy => Nat.pow_right_injective ha hxy),
    Finset.prod_pow_eq_pow_sum]

/-- With or without overlap, the product over the union is at most `P(g) * a ^ s(g)`. -/
theorem prod_union_le {a g : ℕ} (ha : 2 ≤ a) :
    ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x
      ≤ (∏ d ∈ g.divisors, d) * a ^ (∑ e ∈ g.properDivisors, e) := by
  have h := Finset.prod_union_inter (s₁ := g.divisors)
    (s₂ := g.properDivisors.image (fun e => a ^ e)) (f := fun x : ℕ => x)
  have hpos : 0 < ∏ x ∈ g.divisors ∩ g.properDivisors.image (fun e => a ^ e), x :=
    Finset.prod_pos (fun x hx => Nat.pos_of_mem_divisors (Finset.mem_inter.mp hx).1)
  have himg : ∏ x ∈ g.properDivisors.image (fun e => a ^ e), x
      = a ^ (∑ e ∈ g.properDivisors, e) := by
    rw [Finset.prod_image (fun x _ y _ hxy => Nat.pow_right_injective ha hxy),
      Finset.prod_pow_eq_pow_sum]
  calc ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x
      ≤ (∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x)
        * ∏ x ∈ g.divisors ∩ g.properDivisors.image (fun e => a ^ e), x :=
        Nat.le_mul_of_pos_right _ hpos
    _ = (∏ x ∈ g.divisors, x) * ∏ x ∈ g.properDivisors.image (fun e => a ^ e), x := h
    _ = (∏ x ∈ g.divisors, x) * a ^ (∑ e ∈ g.properDivisors, e) := by rw [himg]

/-- `τ(g) ≤ 2 * r` whenever `g < (r + 1) * (r + 1)`: every divisor is at most `r` or is the
cofactor of a divisor that is at most `r`. -/
theorem card_divisors_le {g r : ℕ} (hg : g ≠ 0) (hr : g < (r + 1) * (r + 1)) :
    g.divisors.card ≤ 2 * r := by
  have hsub : g.divisors ⊆ Finset.Icc 1 r ∪ (Finset.Icc 1 r).image (fun e => g / e) := by
    intro d hd
    have hdvd : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    by_cases h : d ≤ r
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hdpos, h⟩)
    · refine Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨g / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hdvd) hdpos
      · by_contra hlt
        have h1 : r + 1 ≤ g / d := by omega
        have h2 : r + 1 ≤ d := by omega
        have h3 : (r + 1) * (r + 1) ≤ d * (g / d) := Nat.mul_le_mul h2 h1
        rw [Nat.mul_div_cancel' hdvd] at h3
        omega
      · exact Nat.div_div_self hdvd hg
  calc g.divisors.card
      ≤ (Finset.Icc 1 r ∪ (Finset.Icc 1 r).image (fun e => g / e)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 r).card + ((Finset.Icc 1 r).image (fun e => g / e)).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.Icc 1 r).card + (Finset.Icc 1 r).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * r := by
        rw [Nat.card_Icc]
        omega

theorem prod_divisors_sq (g : ℕ) :
    (∏ d ∈ g.divisors, d) * (∏ d ∈ g.divisors, d) = g ^ g.divisors.card := by
  have h := Nat.prod_div_divisors g (fun d => d)
  calc (∏ d ∈ g.divisors, d) * (∏ d ∈ g.divisors, d)
      = (∏ d ∈ g.divisors, g / d) * (∏ d ∈ g.divisors, d) := by rw [h]
    _ = ∏ d ∈ g.divisors, (g / d * d) := Finset.prod_mul_distrib.symm
    _ = ∏ _d ∈ g.divisors, g :=
        Finset.prod_congr rfl (fun d hd => Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd))
    _ = g ^ g.divisors.card := Finset.prod_const g

/-- `2 * log P(g) = τ(g) * log g`. -/
theorem two_log_prod_divisors (g : ℕ) :
    2 * Real.log ((∏ d ∈ g.divisors, d : ℕ) : ℝ) = (g.divisors.card : ℝ) * Real.log (g : ℝ) := by
  have h := prod_divisors_sq g
  have hR : ((∏ d ∈ g.divisors, d : ℕ) : ℝ) * ((∏ d ∈ g.divisors, d : ℕ) : ℝ)
      = (g : ℝ) ^ g.divisors.card := by exact_mod_cast h
  have hP0 : (∏ d ∈ g.divisors, d) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun d hd => (Nat.pos_of_mem_divisors hd).ne')
  have hP : ((∏ d ∈ g.divisors, d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hP0
  have hlog := congrArg Real.log hR
  rw [Real.log_mul hP hP, Real.log_pow] at hlog
  linarith

/-- The weight of a power. -/
def wt (g : ℕ) : ℕ :=
  if g = 6 then 103 else if g = 12 then 100 else if g % 2 = 1 then 70 else 100

theorem wt_le (g : ℕ) : wt g ≤ 103 := by
  unfold wt
  split_ifs <;> norm_num

theorem wt_ge (g : ℕ) : 70 ≤ wt g := by
  unfold wt
  split_ifs <;> norm_num

theorem wt_odd {g : ℕ} (h : g % 2 = 1) : wt g = 70 := by
  unfold wt
  have h6 : g ≠ 6 := by omega
  have h12 : g ≠ 12 := by omega
  simp [h6, h12, h]

/-- Every allowed step between small powers contracts the weighted size. -/
theorem weight_step : ∀ g ∈ Finset.Icc 2 17, ∀ g' ∈ Finset.Icc 2 17,
    (g = 6 → ¬ 3 ∣ g') → (g = 12 → ¬ 2 ∣ g') →
    100 * (∑ e ∈ g.properDivisors, e) * wt g' ≤ 99 * g * wt g := by
  decide

/-- A step from a small power to a power of weight `70` contracts the weighted size. -/
theorem weight_step_odd : ∀ g ∈ Finset.Icc 2 17,
    100 * (∑ e ∈ g.properDivisors, e) * 70 ≤ 99 * g * wt g := by
  decide

/-- A step from a small power other than `12` to a power of weight `100` contracts the weighted
size. -/
theorem weight_step_even : ∀ g ∈ Finset.Icc 2 17, g ≠ 12 →
    100 * (∑ e ∈ g.properDivisors, e) * 100 ≤ 99 * g * wt g := by
  decide

theorem wt_even_big {g : ℕ} (h : g % 2 = 0) (h18 : 17 < g) : wt g = 100 := by
  unfold wt
  have h6 : g ≠ 6 := by omega
  have h12 : g ≠ 12 := by omega
  have h1 : ¬ g % 2 = 1 := by omega
  simp [h6, h12, h1]

theorem wt_even_ge {g : ℕ} (h : g % 2 = 0) : 100 ≤ wt g := by
  unfold wt
  split_ifs <;> omega

theorem prod_divisors_le : ∀ g ∈ Finset.Icc 2 17, ∏ d ∈ g.divisors, d ≤ 1728 := by
  decide

theorem prod_divisors_six : ∏ d ∈ Nat.divisors 6, d = 36 := by decide

theorem sum_properDivisors_six : ∑ e ∈ Nat.properDivisors 6, e = 6 := by decide

theorem prod_divisors_twelve : ∏ d ∈ Nat.divisors 12, d = 1728 := by decide

theorem sum_properDivisors_twelve : ∑ e ∈ Nat.properDivisors 12, e = 16 := by decide

theorem factorization_36 : (36 : ℕ).factorization 2 = 2 := by
  have h : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp

theorem factorization_1728 : (1728 : ℕ).factorization 3 = 3 := by
  have h : (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp

/-- If `c ^ k = P * b ^ k` then `k` divides every exponent of `P`. -/
theorem dvd_factorization_of_pow_eq {c b P k : ℕ} (q : ℕ) (hP : P ≠ 0) (hb : b ≠ 0)
    (h : c ^ k = P * b ^ k) : k ∣ P.factorization q := by
  have h1 := congrArg (fun x => x.factorization q) h
  simp only [Nat.factorization_pow, Nat.factorization_mul hP (pow_ne_zero _ hb),
    Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at h1
  have h2 : k ∣ P.factorization q + k * b.factorization q := ⟨_, h1.symm⟩
  have h3 := Nat.dvd_sub h2 (Dvd.intro _ rfl : k ∣ k * b.factorization q)
  rwa [Nat.add_sub_cancel] at h3

/-- `36 * a ^ 6` is not a perfect power with exponent divisible by `3`. -/
theorem not_three_dvd_after_six {a a' g' : ℕ} (ha : a ≠ 0) (h : a' ^ g' = 36 * a ^ 6) :
    ¬ 3 ∣ g' := by
  rintro ⟨m, rfl⟩
  have h' : (a' ^ m) ^ 3 = 36 * (a ^ 2) ^ 3 := by
    rw [← pow_mul, ← pow_mul, mul_comm m 3]
    exact h
  have h3 := dvd_factorization_of_pow_eq 2 (by norm_num) (pow_ne_zero 2 ha) h'
  rw [factorization_36] at h3
  omega

/-- `1728 * a ^ 16` is not a perfect power with even exponent. -/
theorem not_two_dvd_after_twelve {a a' g' : ℕ} (ha : a ≠ 0) (h : a' ^ g' = 1728 * a ^ 16) :
    ¬ 2 ∣ g' := by
  rintro ⟨m, rfl⟩
  have h' : (a' ^ m) ^ 2 = 1728 * (a ^ 8) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm m 2]
    exact h
  have h3 := dvd_factorization_of_pow_eq 3 (by norm_num) (pow_ne_zero 8 ha) h'
  rw [factorization_1728] at h3
  omega

/-- One step of the weighted size at a small power. -/
theorem step_bound (w w' s g : ℕ) (logP C L L' : ℝ) (hg : 0 < g) (hw' : w' ≤ 103)
    (hlogP0 : 0 ≤ logP) (hlogP : logP ≤ C) (hL : 0 ≤ L)
    (hstep : 100 * s * w' ≤ 99 * g * w) (hrec : L' = logP + ((s : ℝ) / (g : ℝ)) * L) :
    (w' : ℝ) * L' ≤ 103 * C + 99 / 100 * ((w : ℝ) * L) := by
  have hw'R : (w' : ℝ) ≤ 103 := by exact_mod_cast hw'
  have hw'0 : (0 : ℝ) ≤ (w' : ℝ) := Nat.cast_nonneg w'
  have h1 : (w' : ℝ) * logP ≤ 103 * C := by nlinarith
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hst : (100 : ℝ) * (s : ℝ) * (w' : ℝ) ≤ 99 * (g : ℝ) * (w : ℝ) := by exact_mod_cast hstep
  have h2 : (w' : ℝ) * ((s : ℝ) / (g : ℝ)) ≤ 99 / 100 * (w : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hgR]
    nlinarith
  calc (w' : ℝ) * L' = (w' : ℝ) * logP + ((w' : ℝ) * ((s : ℝ) / (g : ℝ))) * L := by
        rw [hrec]
        ring
    _ ≤ 103 * C + (99 / 100 * (w : ℝ)) * L :=
        add_le_add h1 (mul_le_mul_of_nonneg_right h2 hL)
    _ = 103 * C + 99 / 100 * ((w : ℝ) * L) := by ring

/-- `log g ≤ g * c + (- log c)` for every `c > 0`. -/
theorem log_le_linear {g : ℕ} (hg : g ≠ 0) {c : ℝ} (hc : 0 < c) :
    Real.log (g : ℝ) ≤ (g : ℝ) * c + (- Real.log c) := by
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hg
  have h1 := Real.log_le_sub_one_of_pos (mul_pos hgR hc)
  rw [Real.log_mul hgR.ne' hc.ne'] at h1
  linarith

/-- `log P(g) ≤ g / 50 + 25 * K ^ 2` with an absolute constant `K`: the number of divisors of
`g` is at most `2 * r` for `r = ⌊√g⌋`, so `log P(g) ≤ r * log g ≤ 2 * r * log (r + 1)`. -/
theorem log_prod_divisors_le {g : ℕ} (hg : g ≠ 0) {D K : ℝ} (hD : D = - Real.log (1 / 200))
    (hK : K = 1 / 100 + 2 * D) :
    Real.log ((∏ d ∈ g.divisors, d : ℕ) : ℝ) ≤ (g : ℝ) / 50 + 25 * K ^ 2 := by
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℕ, r * r ≤ g ∧ g < (r + 1) * (r + 1) :=
    ⟨Nat.sqrt g, Nat.sqrt_le g, Nat.lt_succ_sqrt g⟩
  have hcard := card_divisors_le hg hr2
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hg
  have hlogg0 : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg hgR
  have h2 := two_log_prod_divisors g
  have hcardR : (g.divisors.card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hcard
  have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hrr : (r : ℝ) * (r : ℝ) ≤ (g : ℝ) := by exact_mod_cast hr1
  have hlt : (g : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h : g ≤ (r + 1) ^ 2 := by
      rw [sq]
      exact hr2.le
    exact_mod_cast h
  have hlogle : Real.log (g : ℝ) ≤ 2 * Real.log ((r : ℝ) + 1) := by
    have h := Real.log_le_log (by linarith) hlt
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hlin := log_le_linear (g := r + 1) (by omega) (c := 1 / 200) (by norm_num)
  rw [← hD] at hlin
  have hlin2 : Real.log ((r : ℝ) + 1) ≤ ((r : ℝ) + 1) * (1 / 200) + D := by exact_mod_cast hlin
  have h3 : Real.log ((∏ d ∈ g.divisors, d : ℕ) : ℝ) ≤ (r : ℝ) * Real.log (g : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hcardR hlogg0
    linarith
  have h4 : (r : ℝ) * Real.log (g : ℝ)
      ≤ (r : ℝ) * (2 * (((r : ℝ) + 1) * (1 / 200) + D)) :=
    mul_le_mul_of_nonneg_left (by linarith) hrR
  have h5 : (r : ℝ) * (2 * (((r : ℝ) + 1) * (1 / 200) + D))
      = (r : ℝ) * (r : ℝ) / 100 + K * (r : ℝ) := by
    rw [hK]
    ring
  have h6 : K * (r : ℝ) ≤ (r : ℝ) * (r : ℝ) / 100 + 25 * K ^ 2 := by
    nlinarith [sq_nonneg ((r : ℝ) - 50 * K)]
  linarith

/-- One step of the weighted size at a power that is deficient with a margin. -/
theorem step_bound_big (w w' s g : ℕ) (a C0 logP L L' : ℝ) (ha : 2 ≤ a)
    (hw' : w' ≤ 103) (hmargin : 10300 * s + 600 * g ≤ 99 * w * g)
    (hL : L = (g : ℝ) * Real.log a) (hlogP : logP ≤ (g : ℝ) / 50 + C0)
    (hrec : L' ≤ logP + (s : ℝ) * Real.log a) :
    (w' : ℝ) * L' ≤ 103 * |C0| + 99 / 100 * ((w : ℝ) * L) := by
  have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    linarith
  have hloga : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) ha
  have hla : (1 : ℝ) / 2 ≤ Real.log a := by linarith
  have hla0 : (0 : ℝ) ≤ Real.log a := by linarith
  have hgR : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
  have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hm : 10300 * (s : ℝ) + 600 * (g : ℝ) ≤ 99 * (w : ℝ) * (g : ℝ) := by
    exact_mod_cast hmargin
  have hw'R : (w' : ℝ) ≤ 103 := by exact_mod_cast hw'
  have hw'0 : (0 : ℝ) ≤ (w' : ℝ) := Nat.cast_nonneg w'
  have habs : C0 ≤ |C0| := le_abs_self C0
  have habs0 : 0 ≤ |C0| := abs_nonneg C0
  have hU : L' ≤ (g : ℝ) / 50 + |C0| + (s : ℝ) * Real.log a := by linarith
  have hsl : 0 ≤ (s : ℝ) * Real.log a := mul_nonneg hsR hla0
  have hgl : (g : ℝ) / 2 ≤ (g : ℝ) * Real.log a := by nlinarith
  have hnn : 0 ≤ (g : ℝ) / 50 + |C0| + (s : ℝ) * Real.log a := by linarith
  have hkey : 10300 * ((s : ℝ) * Real.log a) + 600 * ((g : ℝ) * Real.log a)
      ≤ 99 * ((w : ℝ) * ((g : ℝ) * Real.log a)) := by
    have h := mul_le_mul_of_nonneg_right hm hla0
    nlinarith
  calc (w' : ℝ) * L' ≤ (w' : ℝ) * ((g : ℝ) / 50 + |C0| + (s : ℝ) * Real.log a) :=
        mul_le_mul_of_nonneg_left hU hw'0
    _ ≤ 103 * ((g : ℝ) / 50 + |C0| + (s : ℝ) * Real.log a) :=
        mul_le_mul_of_nonneg_right hw'R hnn
    _ ≤ 103 * |C0| + 99 / 100 * ((w : ℝ) * L) := by
        rw [hL]
        linarith

end OMA.Aux_mo_306499_R1_H4_R1_H3

open OMA.Aux_mo_306499_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1.H3 := by
  intro f hF n _ hK
  obtain ⟨K, hK⟩ := hK
  have hf1 : f 1 = 1 := by
    have h := hF 2 0 nonpow_two
    simpa using h
  by_contra hcon
  have hne : ∀ k p : ℕ, 0 < p → f^[k + p] n ≠ f^[k] n := fun k p hp h => hcon ⟨k, p, hp, h⟩
  have hne1 : ∀ k, f^[k] n ≠ 1 := by
    intro k h
    apply hne k 1 one_pos
    rw [Function.iterate_succ_apply', h, hf1]
  have hinj : Function.Injective (fun k => f^[k] n) := by
    intro i j hij
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · refine hne i (j - i) (by omega) ?_
      rw [Nat.add_sub_cancel' h.le]
      exact hij.symm
    · refine hne j (i - j) (by omega) ?_
      rw [Nat.add_sub_cancel' h.le]
      exact hij
  have hfinite : ∀ N : ℕ, ∃ M : ℕ, ∀ k : ℕ, f^[k] n ≤ N → k ≤ M := by
    intro N
    have hfin : {k | f^[k] n ≤ N}.Finite := (Set.finite_Iic N).preimage hinj.injOn
    obtain ⟨M, hM⟩ := hfin.bddAbove
    exact ⟨M, fun k hk => hM hk⟩
  obtain ⟨M, hM⟩ := hfinite (17 ^ 17)
  have hroot : ∀ i, ∃ a g : ℕ, (g ≤ 17 ∨
        (g % 2 = 1 ∧ 5 * ∑ e ∈ g.properDivisors, e ≤ 3 * g) ∨
        (g % 2 = 0 ∧ 10 * ∑ e ∈ g.properDivisors, e ≤ 9 * g)) ∧
      (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[max K (M + 1) + i] n = a ^ g :=
    fun i => hK _ (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
  choose b g hcls hbnp hbeq using hroot
  have hb2 : ∀ i, 2 ≤ b i := fun i => two_le_of_nonpow (hbnp i)
  have hb0 : ∀ i, b i ≠ 0 := fun i => by
    have := hb2 i
    omega
  have hbig : ∀ i, g i ≤ 17 → 17 < b i := by
    intro i hgi
    by_contra hle
    have h1 : f^[max K (M + 1) + i] n ≤ 17 ^ 17 := by
      rw [hbeq]
      calc b i ^ g i ≤ 17 ^ g i := Nat.pow_le_pow_left (not_lt.mp hle) _
        _ ≤ 17 ^ 17 := Nat.pow_le_pow_right (by norm_num) hgi
    have h2 : max K (M + 1) + i ≤ M := hM _ h1
    have h3 : M + 1 ≤ max K (M + 1) := le_max_right _ _
    omega
  have hg2 : ∀ i, 2 ≤ g i := by
    intro i
    by_contra h
    have h01 : g i = 0 ∨ g i = 1 := by omega
    rcases h01 with h0 | h1
    · apply hne1 (max K (M + 1) + i)
      rw [hbeq, h0, pow_zero]
    · apply hne1 (max K (M + 1) + i + 1)
      rw [Function.iterate_succ_apply', hbeq, h1, hF (b i) 1 (hbnp i)]
      simp
  have hnext : ∀ i, b (i + 1) ^ g (i + 1)
      = ∏ x ∈ (g i).divisors ∪ (g i).properDivisors.image (fun e => b i ^ e), x := by
    intro i
    rw [← hbeq (i + 1), ← add_assoc, Function.iterate_succ_apply', hbeq i,
      hF (b i) (g i) (hbnp i)]
  have hrec : ∀ i, g i ≤ 17 → b (i + 1) ^ g (i + 1)
      = (∏ d ∈ (g i).divisors, d) * b i ^ (∑ e ∈ (g i).properDivisors, e) := by
    intro i hgi
    rw [hnext i]
    exact prod_formula (hb2 i) (lt_of_le_of_lt hgi (hbig i hgi))
  have hle : ∀ i, b (i + 1) ^ g (i + 1)
      ≤ (∏ d ∈ (g i).divisors, d) * b i ^ (∑ e ∈ (g i).properDivisors, e) := by
    intro i
    rw [hnext i]
    exact prod_union_le (hb2 i)
  -- the two forbidden transitions
  have ht6 : ∀ i, g i = 6 → ¬ 3 ∣ g (i + 1) := by
    intro i h6
    have h := hrec i (by omega)
    rw [h6, prod_divisors_six, sum_properDivisors_six] at h
    exact not_three_dvd_after_six (hb0 i) h
  have ht12 : ∀ i, g i = 12 → ¬ 2 ∣ g (i + 1) := by
    intro i h12
    have h := hrec i (by omega)
    rw [h12, prod_divisors_twelve, sum_properDivisors_twelve] at h
    exact not_two_dvd_after_twelve (hb0 i) h
  -- logarithmic sizes
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ → ℝ, ∀ i, L i = (g i : ℝ) * Real.log (b i : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have hbR : ∀ i, (2 : ℝ) ≤ (b i : ℝ) := fun i => by exact_mod_cast hb2 i
  have hL0 : ∀ i, 0 ≤ L i := by
    intro i
    rw [hLdef]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [hbR i]))
  have hP0 : ∀ i, (∏ d ∈ (g i).divisors, d) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr (fun d hd => (Nat.pos_of_mem_divisors hd).ne')
  have hLrec : ∀ i, g i ≤ 17 → L (i + 1) = Real.log ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ)
      + ((∑ e ∈ (g i).properDivisors, e : ℕ) : ℝ) / (g i : ℝ) * L i := by
    intro i hgi
    have h : ((b (i + 1) : ℝ)) ^ g (i + 1)
        = ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ) * (b i : ℝ) ^ (∑ e ∈ (g i).properDivisors, e) := by
      exact_mod_cast hrec i hgi
    have hlog := congrArg Real.log h
    have hPR : ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hP0 i
    have hbi : (b i : ℝ) ≠ 0 := by exact_mod_cast hb0 i
    rw [Real.log_pow, Real.log_mul hPR (pow_ne_zero _ hbi), Real.log_pow] at hlog
    have hgi0 : (g i : ℝ) ≠ 0 := by
      have := hg2 i
      exact_mod_cast (by omega : g i ≠ 0)
    rw [hLdef (i + 1), hLdef i, hlog]
    field_simp
  have hLle : ∀ i, L (i + 1) ≤ Real.log ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ)
      + ((∑ e ∈ (g i).properDivisors, e : ℕ) : ℝ) * Real.log (b i : ℝ) := by
    intro i
    have h : ((b (i + 1) : ℝ)) ^ g (i + 1)
        ≤ ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ)
          * (b i : ℝ) ^ (∑ e ∈ (g i).properDivisors, e) := by
      exact_mod_cast hle i
    have hpos : (0 : ℝ) < ((b (i + 1) : ℝ)) ^ g (i + 1) :=
      pow_pos (by linarith [hbR (i + 1)]) _
    have hlog := Real.log_le_log hpos h
    have hPR : ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hP0 i
    have hbi : (b i : ℝ) ≠ 0 := by exact_mod_cast hb0 i
    rw [Real.log_pow, Real.log_mul hPR (pow_ne_zero _ hbi), Real.log_pow] at hlog
    rw [hLdef (i + 1)]
    exact hlog
  -- the weighted size stays bounded
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = - Real.log (1 / 200) := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 1 / 100 + 2 * D := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = 25 * K0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 103 * Real.log 1728 + 103 * |C0| := ⟨_, rfl⟩
  have hlog1728 : 0 ≤ Real.log 1728 := Real.log_nonneg (by norm_num)
  have habsC0 : 0 ≤ |C0| := abs_nonneg C0
  have hstep : ∀ i, (wt (g (i + 1)) : ℝ) * L (i + 1)
      ≤ C + 99 / 100 * ((wt (g i) : ℝ) * L i) := by
    intro i
    rcases hcls i with hsmall | hdef
    · -- a small power: the exact recurrence and the table of weights
      have hmem : g i ∈ Finset.Icc 2 17 := Finset.mem_Icc.mpr ⟨hg2 i, hsmall⟩
      have hPpos : 1 ≤ ∏ d ∈ (g i).divisors, d := Nat.pos_of_ne_zero (hP0 i)
      have hPle : ∏ d ∈ (g i).divisors, d ≤ 1728 := prod_divisors_le (g i) hmem
      have hP1 : (1 : ℝ) ≤ ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ) := by exact_mod_cast hPpos
      have hP2 : ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ) ≤ 1728 := by exact_mod_cast hPle
      have hwstep : 100 * (∑ e ∈ (g i).properDivisors, e) * wt (g (i + 1))
          ≤ 99 * g i * wt (g i) := by
        by_cases hsmall' : g (i + 1) ≤ 17
        · exact weight_step (g i) hmem (g (i + 1))
            (Finset.mem_Icc.mpr ⟨hg2 (i + 1), hsmall'⟩) (ht6 i) (ht12 i)
        · rcases Nat.mod_two_eq_zero_or_one (g (i + 1)) with heven | hodd
          · rw [wt_even_big heven (by omega)]
            refine weight_step_even (g i) hmem ?_
            intro h12
            exact ht12 i h12 (Nat.dvd_of_mod_eq_zero heven)
          · rw [wt_odd hodd]
            exact weight_step_odd (g i) hmem
      have hmain := step_bound (wt (g i)) (wt (g (i + 1))) (∑ e ∈ (g i).properDivisors, e) (g i)
        (Real.log ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ)) (Real.log 1728) (L i) (L (i + 1))
        (by have := hg2 i; omega) (wt_le _) (Real.log_nonneg hP1)
        (Real.log_le_log (by linarith) hP2) (hL0 i) hwstep (hLrec i hsmall)
      rw [hC]
      linarith
    · -- a power that is deficient with a margin: the bound without overlaps is enough
      have hg0 : g i ≠ 0 := by
        have := hg2 i
        omega
      have hmargin : 10300 * (∑ e ∈ (g i).properDivisors, e) + 600 * g i
          ≤ 99 * wt (g i) * g i := by
        rcases hdef with ⟨hodd, h5⟩ | ⟨heven, h10⟩
        · rw [wt_odd hodd]
          omega
        · have hw : 99 * 100 * g i ≤ 99 * wt (g i) * g i :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 99 (wt_even_ge heven))
          omega
      have hlogP := log_prod_divisors_le hg0 hD hK0
      rw [← hC0] at hlogP
      have hmain := step_bound_big (wt (g i)) (wt (g (i + 1))) (∑ e ∈ (g i).properDivisors, e)
        (g i) (b i : ℝ) C0 (Real.log ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ)) (L i) (L (i + 1))
        (hbR i) (wt_le _) hmargin (hLdef i) hlogP (hLle i)
      rw [hC]
      linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max ((wt (g 0) : ℝ) * L 0) (100 * C) := ⟨_, rfl⟩
  have hB1 : (wt (g 0) : ℝ) * L 0 ≤ B := by
    rw [hB]
    exact le_max_left _ _
  have hB2 : 100 * C ≤ B := by
    rw [hB]
    exact le_max_right _ _
  have hV : ∀ i, (wt (g i) : ℝ) * L i ≤ B := by
    intro i
    induction i with
    | zero => exact hB1
    | succ i ih =>
      have := hstep i
      linarith
  -- so the orbit is bounded
  have hbound : ∀ i, f^[max K (M + 1) + i] n ≤ ⌊Real.exp (B / 70)⌋₊ := by
    intro i
    apply Nat.le_floor
    rw [hbeq i]
    push_cast
    have hpos : (0 : ℝ) < (b i : ℝ) ^ g i := pow_pos (by linarith [hbR i]) _
    rw [← Real.log_le_iff_le_exp hpos, Real.log_pow, ← hLdef i, le_div_iff₀ (by norm_num)]
    have h70 : (70 : ℝ) ≤ (wt (g i) : ℝ) := by exact_mod_cast wt_ge (g i)
    have h1 := hV i
    have h2 := hL0 i
    nlinarith
  obtain ⟨M2, hM2⟩ := hfinite ⌊Real.exp (B / 70)⌋₊
  have h3 := hM2 _ (hbound (M2 + 1))
  omega
