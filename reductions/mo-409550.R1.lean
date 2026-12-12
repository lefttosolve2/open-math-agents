import OMAStatements.S_mo_409550

/-!
## Rational approximation and the weighted sine series

The endpoint and all smaller exponents diverge unconditionally. Good
rational approximations to 1/(2π) give arbitrarily late blocks of size
q containing at least ⌊√q/100⌋ distinct indices whose total weight is
bounded away from zero.

For the converse, split into dyadic blocks. Within each block the sine
is either too far from a maximum to contribute significantly, or the
corresponding rotation falls in a short arc. The latter contributions
are summable given the stated denominator and counting estimates.
-/

namespace OMA.R_mo_409550_R1

open OMA.S_mo_409550 Real Finset Filter

noncomputable section

private def α := (2 * π)⁻¹

private theorem large_denom (B : ℕ) (hB : 1 ≤ B) :
    ∃ r : ℚ, B < r.den ∧ |(r.den:ℝ)*α - r.num| ≤ 1 / (r.den:ℝ) := by
  have hi : Irrational α := by
    simpa [α] using (irrational_pi.natCast_mul (by decide : (2:ℕ) ≠ 0)).inv
  let e (m : ℕ) := |(m:ℝ)*α - round ((m:ℝ)*α)|
  obtain ⟨m,hm,hmin⟩ := exists_min_image (Icc 1 B) e (nonempty_Icc.mpr hB)
  have hp : 0 < e m := abs_pos.mpr (sub_ne_zero.mpr
    ((hi.natCast_mul (Nat.ne_of_gt (mem_Icc.mp hm).1)).ne_int _))
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / e m)
  have hN' : 0 < N := by exact_mod_cast ((show 0 < 1/e m by positivity).trans hN)
  obtain ⟨r,hr,hd⟩ := exists_rat_abs_sub_le_and_den_le α hN'
  have hq : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hb : |(r.den:ℝ)*α - r.num| ≤ 1 / ((N:ℝ) + 1) := by
    rw [← div_div, le_div_iff₀ hq] at hr
    rw [Rat.cast_def] at hr
    calc
      _ = |(α - (r.num:ℝ)/r.den) * r.den| := by
        rw [sub_mul, div_mul_cancel₀ _ hq.ne', mul_comm α]
      _ ≤ _ := by rw [abs_mul, abs_of_pos hq]; exact hr
  refine ⟨r, ?_, hb.trans (one_div_le_one_div_of_le hq (by exact_mod_cast hd.trans (Nat.le_succ _)))⟩
  by_contra! hle
  have hl : e m ≤ e r.den := hmin r.den (mem_Icc.mpr ⟨r.pos,hle⟩)
  have hl' := hl.trans ((round_le _ r.num).trans hb)
  have := (div_lt_iff₀ hp).mp hN
  rw [le_div_iff₀ (by positivity)] at hl'
  nlinarith

/-- Each residue is taken exactly once by multiplication by the
numerator, as it is coprime to the denominator. -/
private theorem choose_progression (r : ℚ) :
    ∃ x : ℕ → ℕ, (∀ t, r.den ≤ x t ∧ x t < 2*r.den) ∧
      (∀ t, ∃ m : ℤ, (x t : ℤ) * r.num = r.den * m + t) ∧
      Set.InjOn x (Set.Iio r.den) := by
  let q := r.den
  have : NeZero q := ⟨r.pos.ne'⟩
  obtain ⟨u,v,h⟩ := r.isCoprime_num_den
  have hu : (u:ZMod q) * r.num = 1 := by
    have h' := congrArg (fun z : ℤ => (z:ZMod q)) h
    push_cast at h'
    simpa [q] using h'
  let x (t : ℕ) := q + ((t:ZMod q) * u).val
  have hx (t : ℕ) : (x t : ZMod q) * r.num = t := by
    simp [x,mul_assoc,hu]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro t
    change q ≤ x t ∧ x t < 2*q
    have := ZMod.val_lt ((t:ZMod q) * (u:ZMod q))
    unfold x
    omega
  · intro t
    obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (t:ℤ) (x t*r.num) q).mp
      (by push_cast; exact (hx t).symm)
    exact ⟨m, sub_eq_iff_eq_add.mp hm⟩
  · intro i hi j hj hij
    have h' : (i:ZMod q) = j := by rw [← hx, hij, hx]
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (show i < q from hi),
      Nat.mod_eq_of_lt (show j < q from hj)] using congrArg ZMod.val h'

private theorem phase {r : ℚ} (hr : |(r.den:ℝ)*α - r.num| ≤ 1 / (r.den:ℝ))
    {K x j : ℕ} (hk : 10000*K^2 ≤ r.den) (hj : j < K) (hx : x < 2*r.den)
    {m : ℤ} (hm : (x:ℤ)*r.num = r.den * m + (↑(r.den/4+j):ℤ)) :
    (x:ℝ) * (1 - sin x) ≤ 1 := by
  let q : ℝ := r.den
  let t := r.den/4+j
  let δ := (x:ℝ)-π/2-m*(2*π)
  have hq : 0 < q := by unfold q; exact_mod_cast r.pos
  have hx' : (x:ℝ) < 2*q := by unfold q; exact_mod_cast hx
  have hk' : (10000:ℝ)*K^2 ≤ q := by unfold q; exact_mod_cast hk
  have ht : |(t:ℝ)-q/4| ≤ K+1 := by
    have h₁ : 4*(t:ℝ)+4 ≥ q := by unfold q; exact_mod_cast (show 4*t+4 ≥ r.den by unfold t; omega)
    have h₂ : 4*(t:ℝ) ≤ q+4*K := by unfold q; exact_mod_cast
      (show 4*t ≤ r.den+4*K by unfold t; omega)
    rw [abs_le]
    constructor <;> linarith
  have herr : |(x:ℝ) * (q*α - r.num)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg x)).trans ?_
    change (x:ℝ) * (1/q) ≤ _
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hq]
    exact hx'.le
  have hmod := congrArg (fun z : ℤ => (z:ℝ)) hm
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add] at hmod
  change (x:ℝ) * r.num = q*m+t at hmod
  have he : q * δ = (2*π)*((x:ℝ)*(q*α-r.num)+((t:ℝ)-q/4)) := by
    have ha : 2*π*α = 1 := mul_inv_cancel₀ (by positivity)
    unfold δ
    linear_combination 2 * π * hmod - x * q * ha
  have hδ : |q*δ| ≤ 32*K := by
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    have hh := (abs_add_le _ _).trans (add_le_add herr ht)
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*π)).trans ?_
    have hk1 : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    nlinarith [Real.pi_lt_four, mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (Nat.cast_nonneg (α:=ℝ) K)]
  have hsq : q*δ^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hq
    rw [← mul_assoc, ← sq, ← mul_pow, ← sq_abs]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hδ 2]
  have hsin : sin x = cos δ := by
    rw [← Real.sin_add_pi_div_two, ← Real.sin_add_int_mul_two_pi (δ + π / 2) m]
    congr 1
    unfold δ
    ring
  rw [hsin]
  have hc : 1 - cos δ ≤ δ^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]
  refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg x)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hx'.le (sq_nonneg δ)]

private theorem weight {a : ℝ} (ha : a ≤ 1/2) {x K : ℕ} (hx : 0 < x)
    (hK : x ≤ (300*K)^2) (hs : (x:ℝ) * (1 - sin x) ≤ 1) :
    1 / (600*(K:ℝ)) ≤ term a (x-1) := by
  let y := (2 + sin x) / 3
  have hy : 0 ≤ y := by unfold y; linarith [Real.neg_one_le_sin x]
  have hnum : (1:ℝ)/2 ≤ y^x := by
    refine le_trans ?_ (one_add_mul_sub_le_pow (by linarith : -1 ≤ y) x)
    unfold y
    linarith
  have hden : (x:ℝ)^a ≤ 300*K := by
    refine (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx : (1:ℝ) ≤ x) ha).trans ?_
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hK⟩
  have hk : 0 < K := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hK; omega
  unfold term
  rw [Nat.sub_add_cancel hx]
  have hcast : ((x-1:ℕ):ℝ) + 1 = x := by exact_mod_cast Nat.sub_add_cancel hx
  simp only [hcast]
  conv_rhs => rw [div_mul_eq_div_div, ← div_pow]
  change 1 / (600*(K:ℝ)) ≤ y^x / (x:ℝ)^a
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg (α := ℝ) K)]

/-- The endpoint diverges, and so do all smaller weights. -/
theorem divergent {a : ℝ} (ha : a ≤ 1/2) : ¬ Summable (term a) := by
  intro h
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h (1/600) (by norm_num)
  obtain ⟨r,hr,hε⟩ := large_denom (s.sup id + 10001) (by omega)
  let q := r.den
  let K := Nat.sqrt q / 100
  have hq : 10000 ≤ q := by unfold q; omega
  have hk : 0 < K := by
    have : 100 ≤ Nat.sqrt q := Nat.le_sqrt.mpr hq
    unfold K
    omega
  have hb : 10000*K^2 ≤ q := by
    have h₁ : 100*K ≤ Nat.sqrt q := by unfold K; omega
    nlinarith [Nat.sqrt_le q]
  have hb' : 2*q ≤ (300*K)^2 := by
    have h₁ : Nat.sqrt q + 1 ≤ 200*K := by unfold K at *; omega
    nlinarith [Nat.lt_succ_sqrt' q]
  obtain ⟨x,hx,hm,hi⟩ := choose_progression r
  let f (j : ℕ) := x (q/4+j) - 1
  have ht {j : ℕ} (hj : j ∈ range K) : q/4+j < q := by
    have := mem_range.mp hj
    have hkq : 2*K ≤ q := by nlinarith
    omega
  have inj : Set.InjOn f (↑(range K) : Set ℕ) := by
    intro i hi' j hj' hij
    have h₁ := (hx (q/4+i)).1
    have h₂ := (hx (q/4+j)).1
    apply Nat.add_left_cancel (n := q/4)
    apply hi (ht hi') (ht hj')
    unfold f at hij
    change q ≤ _ at h₁ h₂
    omega
  have hdis : Disjoint ((range K).image f) s := by
    rw [Finset.disjoint_left]
    intro n hn hns
    obtain ⟨j,_,rfl⟩ := mem_image.mp hn
    have hl := (hx (q/4+j)).1
    have hu : f j ≤ s.sup id := le_sup (f:=id) hns
    change q ≤ _ at hl
    change s.sup id + 10001 < q at hr
    unfold f at hu
    omega
  have hsum := hs _ hdis
  rw [sum_image inj, Real.norm_eq_abs] at hsum
  have lower : (1:ℝ)/600 ≤ ∑ i ∈ range K, term a (f i) := by
    calc
      _ = ∑ _i ∈ range K, (1:ℝ) / (600*K) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi'
        obtain ⟨hl,hu⟩ := hx (q/4+i)
        obtain ⟨m,hx'⟩ := hm (q/4+i)
        have hp : 0 < x (q/4+i) := lt_of_lt_of_le r.pos hl
        exact weight ha hp (hu.le.trans hb') (phase hε hb (mem_range.mp hi') hu hx')
  exact (not_lt_of_ge (lower.trans (le_abs_self _))) hsum

end

/-- A sufficient Diophantine condition, namely irrationality exponent
at most three for the rotation number 1/(2π). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ r : ℚ,
    1 ≤ A * (r.den:ℝ)^((3:ℝ)+ε) * |(2*π)⁻¹ - (r:ℝ)|

/-- Finite counting estimate on an interval with a given approximation.
A near hit lies within δ turns of a sine maximum. -/
def H2 : Prop :=
  ∀ (N : ℕ) (r : ℚ) (δ : ℝ), 0 < N → r.den ≤ N → 0 ≤ δ →
    |(r.den:ℝ)*(2*π)⁻¹ - r.num| ≤ 1 / (N:ℝ) →
    (((Ico (N-1) (2*N-1)).filter fun n =>
        let t := ((n+1:ℕ):ℝ) * (2*π)⁻¹ - 1/4
        |t - round t| ≤ δ).card:ℝ) ≤
      24 * (N * δ + (N:ℝ) / r.den)

section

private theorem approx (h1 : H1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ r : ℚ, r.den ≤ N ∧ |(r.den:ℝ)*α - r.num| ≤ 1 / (N:ℝ) ∧
        (N:ℝ) / r.den ≤ C * (N:ℝ)^(1/2 + ε) := by
  obtain ⟨A,hA,h⟩ := h1 (ε * 2) (by positivity)
  refine ⟨√A, by positivity, ?_⟩
  intro N hN
  obtain ⟨r,hr,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hq : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hqN : (r.den:ℝ) ≤ N := by exact_mod_cast hd
  have hdist : |α - (r:ℝ)| ≤ 1 / ((N:ℝ)*r.den) :=
    hr.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hq.le))
  refine ⟨r, hd, ?_, ?_⟩
  · rw [← div_div, le_div_iff₀ hq, Rat.cast_def] at hdist
    calc
      _ = |(α - (r.num:ℝ)/r.den) * r.den| := by
        rw [sub_mul, div_mul_cancel₀ _ hq.ne', mul_comm α]
      _ ≤ _ := by rw [abs_mul, abs_of_pos hq]; exact hdist
  have hbig := (h r).trans (mul_le_mul_of_nonneg_left hdist
    (by positivity : 0 ≤ A * (r.den:ℝ)^((3:ℝ) + ε * 2)))
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul,
      Real.rpow_add hq, Real.rpow_ofNat,
      show ε*2 = ε*((2:ℕ):ℝ) by norm_num,
      Real.rpow_mul_natCast hq.le] at hbig
  have hroot : √(N:ℝ) ≤ √A * r.den * (N:ℝ)^ε := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le]
    apply le_of_mul_le_mul_right _ hq
    have hpow := Real.rpow_le_rpow hq.le hqN hε.le
    calc
      _ ≤ _ := hbig
      _ ≤ A*((r.den:ℝ)^3 * ((N:ℝ)^ε)^2) := by gcongr
      _ = _ := by ring
  rw [div_le_iff₀ hq, Real.rpow_add hN', ← Real.sqrt_eq_rpow]
  calc
    (N:ℝ) = √(N:ℝ) * √(N:ℝ) := (Real.mul_self_sqrt hN'.le).symm
    _ ≤ √(N:ℝ) * (√A * r.den * (N:ℝ)^ε) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = _ := by ring

private noncomputable def offset (x : ℕ) : ℝ :=
  let t := (x:ℝ) * α - 1/4
  t - round t

private lemma envelope (x : ℕ) :
    (2 + sin x) / 3 ≤ exp (-2 * offset x ^ 2) := by
  let m := round ((x:ℝ) * α - 1/4)
  let y := 2 * π * offset x
  have he : y + π/2 + m*(2*π) = x := by
    have h : 2*π*α = 1 := mul_inv_cancel₀ (by positivity)
    unfold y offset m
    dsimp only
    linear_combination x * h
  have hy : |y| ≤ π := by
    unfold y
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    have ho : |offset x| ≤ 1/2 := abs_sub_round _
    nlinarith [mul_le_mul_of_nonneg_left ho Real.pi_pos.le]
  have hs : sin x = cos y := by
    rw [← he, sin_add_int_mul_two_pi, sin_add_pi_div_two]
  have hc := Real.cos_le_one_sub_mul_cos_sq hy
  have he' : 2 / π ^ 2 * y ^ 2 = 8 * offset x ^ 2 := by
    unfold y
    field_simp
    ring
  rw [he'] at hc
  rw [hs]
  linarith [Real.add_one_le_exp (-2 * offset x ^ 2), sq_nonneg (offset x)]

private lemma numerator_nonneg (n : ℕ) : 0 ≤ (2 + sin (n:ℝ)) / 3 := by
  linarith [neg_one_le_sin n]

private lemma numerator_le (n : ℕ) : (2 + sin (n:ℝ)) / 3 ≤ 1 := by
  linarith [sin_le_one n]

private lemma term_formula (a : ℝ) (n : ℕ) :
    term a n = ((2 + sin ((n+1:ℕ):ℝ))/3)^(n+1) / ((n+1:ℕ):ℝ)^a := by
  simp only [term, div_mul_eq_div_div, div_pow, Nat.cast_add, Nat.cast_one]

private lemma term_pos (a : ℝ) (n : ℕ) : 0 ≤ term a n := by
  rw [term_formula]
  exact div_nonneg (pow_nonneg (numerator_nonneg _) _) (by positivity)

private lemma far_bound {a : ℝ} (ha : 0 < a) {n k N : ℕ} (hN : 0 < N)
    (hn : N ≤ n+1) (hf : ((k:ℝ)+1) / √(N:ℝ) < |offset (n+1)|) :
    term a n ≤ (exp (-2))^k := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_lt_iff₀ (by positivity)] at hf
  have hb := pow_le_pow_left₀ (by positivity) hf.le 2
  rw [mul_pow, sq_abs, Real.sq_sqrt hN'.le] at hb
  have hh : (k:ℝ) ≤ ((n+1:ℕ):ℝ)*offset (n+1)^2 := by
    have hn' : (N:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (offset (n+1)))]
  rw [term_formula]
  refine le_trans (div_le_self (pow_nonneg (numerator_nonneg _) _)
    (Real.one_le_rpow (by exact_mod_cast (Nat.succ_pos n)) ha.le)) ?_
  refine le_trans (pow_le_pow_left₀ (numerator_nonneg _) (envelope _) _) ?_
  rw [← exp_nat_mul, ← exp_nat_mul]
  exact exp_le_exp.mpr (by nlinarith)

private lemma near_bound {a : ℝ} (ha : 0 < a) {n N : ℕ} (hn : N ≤ n+1) (hp : 0 < N) :
    term a n ≤ 1 / (N:ℝ)^a := by
  rw [term_formula]
  exact div_le_div₀ zero_le_one (pow_le_one₀ (numerator_nonneg _) (numerator_le _))
    (by positivity) (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) ha.le)

private lemma hit_count (h2 : H2) {N : ℕ} (hp : 0 < N)
    (k : ℕ) (b C : ℝ) (hb : 1/2 ≤ b) (r : ℚ) (hr : r.den ≤ N)
    (hε : |(r.den:ℝ)*α - r.num| ≤ 1 / (N:ℝ)) (hc : (N:ℝ)/r.den ≤ C*(N:ℝ)^b) :
    (((Ico (N-1) (2*N-1)).filter fun n => |offset (n+1)| ≤ ((k:ℝ)+1) / √(N:ℝ)).card:ℝ)
      ≤ 24*((k:ℝ)+1+C)*(N:ℝ)^b := by
  have hp' : (0:ℝ) < N := by exact_mod_cast hp
  refine (h2 N r _ hp hr (by positivity) hε).trans ?_
  have hs : √(N:ℝ) ≤ (N:ℝ)^b := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) hb
  have he : (N:ℝ) * (((k:ℝ)+1) / √(N:ℝ)) = ((k:ℝ)+1)*√(N:ℝ) := by
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt hp'.le, congrArg (fun x => (k:ℝ)*x) (Real.sq_sqrt hp'.le)]
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k:ℝ)+1)]

private lemma block (h2 : H2) {a b C : ℝ} (ha : 0 < a) (hb : (1:ℝ)/2 ≤ b)
    (k : ℕ) (r : ℚ) (hr : r.den ≤ 2^k)
    (hε : |(r.den:ℝ)*α - r.num| ≤ 1 / ((2^k:ℕ):ℝ))
    (hc : ((2^k:ℕ):ℝ)/r.den ≤ C*((2^k:ℕ):ℝ)^b) :
    ∑ n ∈ Ico (2^k-1) (2^(k+1)-1), term a n ≤
      24 * ((k:ℝ)+1+C) * ((2:ℝ)^(b-a))^k + (2*exp (-2))^k := by
  let N : ℕ := 2^k
  have hp : 0 < N := by unfold N; positivity
  let F := Ico (N-1) (2*N-1)
  let P (n : ℕ) := |offset (n+1)| ≤ ((k:ℝ)+1) / √(N:ℝ)
  have hf : F.card = N := by unfold F; rw [Nat.card_Ico]; omega
  have he : (2^(k+1):ℕ) = 2*N := pow_succ' _ _
  rw [he]
  change ∑ n ∈ F, term a n ≤ _
  calc
    _ ≤ ∑ n ∈ F, ((if P n then 1 / (N:ℝ)^a else 0) + (exp (-2))^k) := by
      apply sum_le_sum
      intro n hn
      have hn' : N ≤ n+1 := by have hh := (mem_Ico.mp hn).1; omega
      split
      · exact (near_bound ha hn' hp).trans (le_add_of_nonneg_right (by positivity))
      · rw [zero_add]
        exact far_bound ha hp hn' (lt_of_not_ge ‹¬ P n›)
    _ = ((F.filter P).card:ℝ) / (N:ℝ)^a + (2*exp (-2))^k := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hf]
      have hg : (N:ℝ)*(exp (-2))^k = (2*exp (-2))^k := by
        unfold N
        rw [Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      rw [← mul_div_assoc, mul_one, hg]
    _ ≤ _ := by
      apply add_le_add_left
      have hc' : ((F.filter P).card:ℝ) ≤ 24*((k:ℝ)+1+C)*(N:ℝ)^b :=
        hit_count h2 hp k b C hb r hr hε hc
      refine (div_le_div_of_nonneg_right hc' (by positivity)).trans_eq ?_
      rw [mul_div_assoc, ← Real.rpow_sub (by positivity)]
      unfold N
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num), mul_comm (k:ℝ),
        Real.rpow_mul_natCast (by norm_num)]

private lemma sum_by_blocks {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hb : ∀ k : ℕ, ∑ n ∈ Ico (2^k-1) (2^(k+1)-1), f n ≤ g k)
    (hg : Summable g) : Summable f := by
  have hp (k : ℕ) : 0 ≤ g k := (sum_nonneg fun i _ => hf i).trans (hb k)
  have bound (k : ℕ) : ∑ n ∈ range (2^k-1), f n ≤ ∑ i ∈ range k, g i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : 2^k-1 ≤ 2^(k+1)-1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) _
      rw [← sum_range_add_sum_Ico f h, sum_range_succ]
      exact add_le_add ih (hb k)
  refine summable_of_sum_range_le (c := ∑' i, g i) hf fun k => ?_
  have hle : k ≤ 2^k-1 := by have := k.lt_two_pow_self; omega
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hle) (fun i _ _ => hf i)).trans
    ((bound k).trans (hg.sum_le_tsum _ (fun i _ => hp i)))

theorem convergent (h1 : H1) (h2 : H2) {a : ℝ} (ha : 1/2 < a) : Summable (term a) := by
  let ε := (a - 1/2) / 2
  obtain ⟨C,_,hc⟩ := approx h1 ε (by unfold ε; linarith)
  let b := 1/2 + ε
  let t := (2:ℝ)^(b-a)
  refine sum_by_blocks (g := fun k : ℕ => 24*((k:ℝ)+1+C)*t^k + (2*exp (-2))^k)
    (term_pos _) ?_ ?_
  · intro k
    obtain ⟨r,hr,hε,hq⟩ := hc (2^k) (by positivity)
    exact block h2 (by linarith) (by unfold b ε; linarith) k r hr hε hq
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by unfold b ε; linarith)
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖t‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos ht])
  have hg := summable_geometric_of_lt_one ht.le ht'
  have he : 2*exp (-2) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith [Real.add_one_le_exp 2]
  apply Summable.add _ (summable_geometric_of_lt_one (by positivity) he)
  apply ((hs.add (hg.mul_left (1+C))).mul_left 24).congr
  intro k
  simp only [pow_one]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_409550.main := by
  intro h1 h2 a _ _
  exact ⟨fun h => lt_of_not_ge fun ha => divergent ha h, convergent h1 h2⟩

end

end OMA.R_mo_409550_R1
