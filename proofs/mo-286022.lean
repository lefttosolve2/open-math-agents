import OMAStatements.S_mo_286022

open OMA.S_mo_286022
open scoped Matrix Classical

namespace Mo286022Proof

/-! ### Part 1: Explicit nontrivial continuous additive character `e2 : ℚ_[2] → ℂ` -/

private lemma q15 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 2))

private lemma q4 (k : ℤ) : ‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ) ^ (-k) := by
  rw [norm_zpow, q15, inv_zpow, ← zpow_neg]

private lemma q12 (n : ℕ) : ‖(2 : ℚ_[2]) ^ n‖ = (2 : ℝ) ^ (-(n : ℤ)) := by
  simpa using q4 n

private lemma q7 (x y : ℚ_[2]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma q27 {x y : ℚ_[2]} (h : ‖x‖ ≠ ‖y‖) :
    ‖x - y‖ = max ‖x‖ ‖y‖ := by
  have h' : ‖x‖ ≠ ‖-y‖ := by simpa [norm_neg] using h
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h'

private lemma q5 (n : ℕ) : ‖(n : ℚ_[2])‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

private lemma q21 (x : ℚ_[2]) :
    let n := if ‖x‖ ≤ 1 then 0 else (-x.valuation).toNat
    ‖(2 : ℚ_[2]) ^ n * x‖ ≤ 1 := by
  intro n
  by_cases hx : ‖x‖ ≤ 1
  · simp [n, hx]
  · have hx0 : x ≠ 0 := by
      intro h; simp [h] at hx
    have hnorm : ‖x‖ = (2 : ℝ) ^ (-x.valuation) := by
      simpa using Padic.norm_eq_zpow_neg_valuation hx0
    have hval : 0 < -x.valuation := by
      by_contra h
      push Not at h
      have : (2 : ℝ) ^ (-x.valuation) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) h
      exact hx (hnorm ▸ this)
    have hn : (n : ℤ) = -x.valuation := by
      simp only [n, hx, ↓reduceIte]
      exact Int.toNat_of_nonneg (le_of_lt hval)
    rw [norm_mul, q12, hnorm, hn, ← zpow_add₀ (by norm_num)]
    simp

private noncomputable def q39 (x : ℚ_[2]) (m : ℕ) (hm : ‖(2 : ℚ_[2]) ^ m * x‖ ≤ 1) : ℂ :=
  Complex.exp
    (2 * Real.pi * Complex.I * ((PadicInt.appr (⟨(2 : ℚ_[2]) ^ m * x, hm⟩ : ℤ_[2]) m : ℕ) : ℂ) /
      ((2 : ℂ) ^ m))

private noncomputable def e2 (x : ℚ_[2]) : ℂ :=
  q39 x (if ‖x‖ ≤ 1 then 0 else (-x.valuation).toNat) (q21 x)

private lemma q23 (m : ℕ) (a b : ℕ)
    (hdvd : ((2 : ℤ) ^ m) ∣ ((a : ℤ) - (b : ℤ))) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / ((2 : ℂ) ^ m)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / ((2 : ℂ) ^ m)) := by
  obtain ⟨t, ht⟩ := hdvd
  have hpow : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  have hdiff : 2 * Real.pi * Complex.I * (a : ℂ) / ((2 : ℂ) ^ m) =
      2 * Real.pi * Complex.I * (b : ℂ) / ((2 : ℂ) ^ m) + (t : ℂ) * (2 * Real.pi * Complex.I) := by
    have htC : (a : ℂ) = (b : ℂ) + ((2 : ℂ) ^ m) * (t : ℂ) := by
      have h1 : (a : ℂ) - (b : ℂ) = ((2 : ℂ) ^ m) * (t : ℂ) := by exact_mod_cast ht
      linear_combination h1
    rw [htC]
    field_simp [hpow]
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma q25 (m : ℕ) (a b : ℕ)
    (h : ((2 : ℤ_[2]) ^ m) ∣ ((a : ℤ_[2]) - (b : ℤ_[2]))) :
    ((2 : ℤ) ^ m) ∣ ((a : ℤ) - (b : ℤ)) := by
  have hker : PadicInt.toZModPow m ((a : ℤ_[2]) - (b : ℤ_[2])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact h
  rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at hker
  have hker' : (((a : ℤ) - (b : ℤ) : ℤ) : ZMod (2 ^ m)) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact sub_eq_zero.mpr hker
  rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat] at hker'

private lemma q17 (m : ℕ) (z : ℤ_[2]) :
    (2 : ℤ_[2]) ^ m ∣ z - (z.appr m : ℤ_[2]) :=
  Ideal.mem_span_singleton.mp (by simpa [Nat.cast_pow, Nat.cast_ofNat] using PadicInt.appr_spec m z)

private lemma q30 (x : ℚ_[2]) (m : ℕ) (hm : ‖(2 : ℚ_[2]) ^ m * x‖ ≤ 1) :
    e2 x = q39 x m hm := by
  dsimp [e2]
  set n : ℕ := if ‖x‖ ≤ 1 then 0 else (-x.valuation).toNat
  have hnm : n ≤ m := by
    by_cases hx : ‖x‖ ≤ 1
    · simp [n, hx]
    · have hx0 : x ≠ 0 := by intro h; simp [h] at hx
      have hnorm : ‖x‖ = (2 : ℝ) ^ (-x.valuation) := by
        simpa using Padic.norm_eq_zpow_neg_valuation hx0
      rw [norm_mul, q12, hnorm, ← zpow_add₀ (by norm_num)] at hm
      have hle : -(m : ℤ) + -x.valuation ≤ 0 := by
        by_contra hc
        push Not at hc
        have : (1 : ℝ) < (2 : ℝ) ^ (-(m : ℤ) + -x.valuation) := one_lt_zpow₀ (by norm_num) hc
        linarith
      simp only [n, hx, ↓reduceIte]
      omega
  let z1 : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ n * x, q21 x⟩
  let z2 : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ m * x, hm⟩
  have hz : z2 = (2 : ℤ_[2]) ^ (m - n) * z1 := by
    apply Subtype.ext
    change (2 : ℚ_[2]) ^ m * x = (2 : ℚ_[2]) ^ (m - n) * ((2 : ℚ_[2]) ^ n * x)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnm]
  have hd1 : (2 : ℤ_[2]) ^ n ∣ z1 - (z1.appr n : ℤ_[2]) := q17 n z1
  have hd2 : (2 : ℤ_[2]) ^ m ∣ z2 - (z2.appr m : ℤ_[2]) := q17 m z2
  have hd3 : (2 : ℤ_[2]) ^ m ∣ z2 - ((2 ^ (m - n) * z1.appr n : ℕ) : ℤ_[2]) := by
    obtain ⟨c, hc⟩ := hd1
    refine ⟨c, ?_⟩
    rw [hz, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_sub, hc, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hnm]
  have hd4 : (2 : ℤ_[2]) ^ m ∣ ((2 ^ (m - n) * z1.appr n : ℕ) : ℤ_[2]) - (z2.appr m : ℤ_[2]) := by
    have := dvd_sub hd2 hd3
    convert this using 1
    ring
  have hdZ := q25 m (2 ^ (m - n) * z1.appr n) (z2.appr m) hd4
  have heq := q23 m (2 ^ (m - n) * z1.appr n) (z2.appr m) hdZ
  change Complex.exp (2 * Real.pi * Complex.I * ((z1.appr n : ℕ) : ℂ) / ((2 : ℂ) ^ n)) =
    Complex.exp (2 * Real.pi * Complex.I * ((z2.appr m : ℕ) : ℂ) / ((2 : ℂ) ^ m))
  rw [← heq]
  congr 1
  have h2m : ((2 : ℂ) ^ m) = ((2 : ℂ) ^ (m - n)) * ((2 : ℂ) ^ n) := by
    rw [← pow_add, Nat.sub_add_cancel hnm]
  have h2mn : ((2 : ℂ) ^ (m - n)) ≠ 0 := pow_ne_zero (m - n) (by norm_num)
  have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  push_cast
  rw [h2m]
  field_simp [h2mn, h2n]

private lemma q9 {x : ℚ_[2]} (hx : ‖x‖ ≤ 1) : e2 x = 1 := by
  have hm : ‖(2 : ℚ_[2]) ^ 0 * x‖ ≤ 1 := by simpa using hx
  rw [q30 x 0 hm]
  let z : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ 0 * x, hm⟩
  change Complex.exp (2 * Real.pi * Complex.I * ((z.appr 0 : ℕ) : ℂ) / ((2 : ℂ) ^ 0)) = 1
  have hlt : z.appr 0 < 2 ^ 0 := PadicInt.appr_lt z 0
  have h0 : z.appr 0 = 0 := by omega
  simp [h0]

private lemma q45 (x y : ℚ_[2]) : e2 (x + y) = e2 x * e2 y := by
  let nx := if ‖x‖ ≤ 1 then 0 else (-x.valuation).toNat
  let ny := if ‖y‖ ≤ 1 then 0 else (-y.valuation).toNat
  let m := max nx ny
  have hmx : ‖(2 : ℚ_[2]) ^ m * x‖ ≤ 1 := by
    have h1 := q21 x
    have hle : nx ≤ m := le_max_left _ _
    calc ‖(2 : ℚ_[2]) ^ m * x‖
      _ = ‖(2 : ℚ_[2]) ^ (m - nx) * ((2 : ℚ_[2]) ^ nx * x)‖ := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      _ = ‖(2 : ℚ_[2]) ^ (m - nx)‖ * ‖(2 : ℚ_[2]) ^ nx * x‖ := norm_mul _ _
      _ ≤ 1 * 1 := by
        refine mul_le_mul ?_ h1 (norm_nonneg _) zero_le_one
        rw [q12]
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      _ = 1 := one_mul 1
  have hmy : ‖(2 : ℚ_[2]) ^ m * y‖ ≤ 1 := by
    have h1 := q21 y
    have hle : ny ≤ m := le_max_right _ _
    calc ‖(2 : ℚ_[2]) ^ m * y‖
      _ = ‖(2 : ℚ_[2]) ^ (m - ny) * ((2 : ℚ_[2]) ^ ny * y)‖ := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      _ = ‖(2 : ℚ_[2]) ^ (m - ny)‖ * ‖(2 : ℚ_[2]) ^ ny * y‖ := norm_mul _ _
      _ ≤ 1 * 1 := by
        refine mul_le_mul ?_ h1 (norm_nonneg _) zero_le_one
        rw [q12]
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      _ = 1 := one_mul 1
  have hmxy : ‖(2 : ℚ_[2]) ^ m * (x + y)‖ ≤ 1 := by
    rw [mul_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hmx hmy)
  rw [q30 (x + y) m hmxy, q30 x m hmx, q30 y m hmy]
  let zx : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ m * x, hmx⟩
  let zy : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ m * y, hmy⟩
  let zxy : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ m * (x + y), hmxy⟩
  change Complex.exp (2 * Real.pi * Complex.I * ((zxy.appr m : ℕ) : ℂ) / ((2 : ℂ) ^ m)) =
    Complex.exp (2 * Real.pi * Complex.I * ((zx.appr m : ℕ) : ℂ) / ((2 : ℂ) ^ m)) *
      Complex.exp (2 * Real.pi * Complex.I * ((zy.appr m : ℕ) : ℂ) / ((2 : ℂ) ^ m))
  rw [← Complex.exp_add]
  have hsum : zxy = zx + zy := by
    apply Subtype.ext
    change (2 : ℚ_[2]) ^ m * (x + y) = (2 : ℚ_[2]) ^ m * x + (2 : ℚ_[2]) ^ m * y
    ring
  have hdxy : (2 : ℤ_[2]) ^ m ∣ zxy - (zxy.appr m : ℤ_[2]) := q17 m zxy
  have hdx : (2 : ℤ_[2]) ^ m ∣ zx - (zx.appr m : ℤ_[2]) := q17 m zx
  have hdy : (2 : ℤ_[2]) ^ m ∣ zy - (zy.appr m : ℤ_[2]) := q17 m zy
  have hd : (2 : ℤ_[2]) ^ m ∣ ((zxy.appr m : ℕ) : ℤ_[2]) - ((zx.appr m + zy.appr m : ℕ) : ℤ_[2]) := by
    have hsub : ((zxy.appr m : ℕ) : ℤ_[2]) - ((zx.appr m + zy.appr m : ℕ) : ℤ_[2]) =
        (zx - (zx.appr m : ℤ_[2])) + (zy - (zy.appr m : ℤ_[2])) - (zxy - (zxy.appr m : ℤ_[2])) := by
      have h1 : zx + zy - zxy = 0 := by rw [← hsum, sub_self]
      push_cast
      linear_combination -h1
    rw [hsub]
    exact dvd_sub (dvd_add hdx hdy) hdxy
  have hdZ := q25 m (zxy.appr m) (zx.appr m + zy.appr m) hd
  rw [q23 m (zxy.appr m) (zx.appr m + zy.appr m) hdZ]
  congr 1
  push_cast
  ring

private lemma q66 : e2 0 = 1 := q9 (by simp)

private lemma q70 (x : ℚ_[2]) : e2 (-x) = (e2 x)⁻¹ := by
  have h := q45 x (-x)
  rw [add_neg_cancel, q66] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma q54 (x : ℚ_[2]) (m : ℕ) (hm : ‖(2 : ℚ_[2]) ^ m * x‖ ≤ 1) :
    ‖q39 x m hm‖ = 1 := by
  let z : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ m * x, hm⟩
  change ‖Complex.exp (2 * Real.pi * Complex.I * ((z.appr m : ℕ) : ℂ) / ((2 : ℂ) ^ m))‖ = 1
  have harg : 2 * Real.pi * Complex.I * ((z.appr m : ℕ) : ℂ) / ((2 : ℂ) ^ m) =
      (((2 * Real.pi * ((z.appr m : ℕ) : ℝ) / ((2 : ℝ) ^ m)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma q60 (x : ℚ_[2]) : ‖e2 x‖ = 1 :=
  q54 _ _ _

private lemma q58 : Continuous e2 := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨1, zero_lt_one, fun y hy => ?_⟩
  have hsub : ‖y - x‖ ≤ 1 := le_of_lt (by simpa [dist_eq_norm] using hy)
  have heq : e2 y = e2 x := by
    calc e2 y = e2 ((y - x) + x) := by rw [sub_add_cancel]
      _ = e2 (y - x) * e2 x := q45 _ _
      _ = 1 * e2 x := by rw [q9 hsub]
      _ = e2 x := one_mul _
  simp [heq, hε]

private lemma q42 (k n : ℕ) :
    e2 ((k : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((2 : ℂ) ^ n)) := by
  have hmul : (2 : ℚ_[2]) ^ n * ((k : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))) = (k : ℚ_[2]) := by
    rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    simp
  have hm : ‖(2 : ℚ_[2]) ^ n * ((k : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))‖ ≤ 1 := by
    rw [hmul]
    exact q5 k
  rw [q30 _ n hm]
  dsimp [q39]
  let z : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ n * ((k : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))), hm⟩
  have hz : z = (k : ℤ_[2]) := by apply Subtype.ext; exact hmul
  have hd : (2 : ℤ_[2]) ^ n ∣ (z.appr n : ℤ_[2]) - (k : ℤ_[2]) := by
    rw [← hz]
    simpa [neg_sub] using dvd_neg.mpr (q17 n z)
  exact q23 n (z.appr n) k (q25 n (z.appr n) k hd)

private lemma q69 : e2 ((2 : ℚ_[2]) ^ (-(1 : ℤ))) = -1 := by
  have h := q42 1 1
  simp only [Nat.cast_one, one_mul, mul_one, pow_one] at h
  rw [h]
  have harg : 2 * Real.pi * Complex.I / 2 = Real.pi * Complex.I := by ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma q52 : ∃ x : ℚ_[2], e2 x ≠ 1 :=
  ⟨(2 : ℚ_[2]) ^ (-(1 : ℤ)), by rw [q69]; norm_num⟩

/-! ### Part 2: Coset representatives of `2^{-n} ℤ_2 / 2^m ℤ_2` -/

private lemma q19 (n m : ℕ) (x : ℚ_[2]) (hx : ‖x‖ ≤ (2 : ℝ) ^ n) :
    ∃! k : Fin (2 ^ (n + m)),
      ‖x - (k : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  have hzx : ‖(2 : ℚ_[2]) ^ n * x‖ ≤ 1 := by
    rw [norm_mul, q12]
    calc (2 : ℝ) ^ (-(n : ℤ)) * ‖x‖
      _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
  let z : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ n * x, hzx⟩
  let k0 : Fin (2 ^ (n + m)) := ⟨z.appr (n + m), PadicInt.appr_lt z (n + m)⟩
  have hk0 : ‖x - (k0.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    have hd : (2 : ℤ_[2]) ^ (n + m) ∣ z - (k0.val : ℤ_[2]) := q17 (n + m) z
    obtain ⟨c, hc⟩ := hd
    have hq : (2 : ℚ_[2]) ^ n * x - (k0.val : ℚ_[2]) = (2 : ℚ_[2]) ^ (n + m) * (c : ℚ_[2]) := by
      have h := congrArg ((↑) : ℤ_[2] → ℚ_[2]) hc
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at h
      have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
        rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.coe_natCast]; norm_num
      rw [h2coe] at h
      exact h
    have hdiff : x - (k0.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)) = (2 : ℚ_[2]) ^ m * (c : ℚ_[2]) := by
      have h2n : (2 : ℚ_[2]) ^ n ≠ 0 := by norm_num
      have h2z : (2 : ℚ_[2]) ^ n * (2 : ℚ_[2]) ^ (-(n : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
      apply mul_left_cancel₀ h2n
      calc (2 : ℚ_[2]) ^ n * (x - (k0.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))
        _ = (2 : ℚ_[2]) ^ n * x - (k0.val : ℚ_[2]) * ((2 : ℚ_[2]) ^ n * (2 : ℚ_[2]) ^ (-(n : ℤ))) := by ring
        _ = (2 : ℚ_[2]) ^ n * x - (k0.val : ℚ_[2]) := by rw [h2z, mul_one]
        _ = (2 : ℚ_[2]) ^ (n + m) * (c : ℚ_[2]) := hq
        _ = (2 : ℚ_[2]) ^ n * ((2 : ℚ_[2]) ^ m * (c : ℚ_[2])) := by rw [pow_add, mul_assoc]
    rw [hdiff, norm_mul, q12]
    calc (2 : ℝ) ^ (-(m : ℤ)) * ‖(c : ℚ_[2])‖
      _ ≤ (2 : ℝ) ^ (-(m : ℤ)) * 1 := mul_le_mul_of_nonneg_left c.2 (by positivity)
      _ = (2 : ℝ) ^ (-(m : ℤ)) := mul_one _
  refine ⟨k0, hk0, ?_⟩
  · intro k hk
    have hsub : ‖((k.val : ℚ_[2]) - (k0.val : ℚ_[2])) * (2 : ℚ_[2]) ^ (-(n : ℤ))‖ ≤
        (2 : ℝ) ^ (-(m : ℤ)) := by
      have heq : ((k.val : ℚ_[2]) - (k0.val : ℚ_[2])) * (2 : ℚ_[2]) ^ (-(n : ℤ)) =
          (x - (k0.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))) -
            (x - (k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))) := by ring
      rw [heq]
      exact (q7 _ _).trans (max_le hk0 hk)
    rw [norm_mul, q4, neg_neg, zpow_natCast] at hsub
    have hknorm : ‖(k.val : ℚ_[2]) - (k0.val : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-((n + m : ℕ) : ℤ)) := by
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hmul : ‖(k.val : ℚ_[2]) - (k0.val : ℚ_[2])‖ * (2 : ℝ) ^ n ≤
          (2 : ℝ) ^ (-((n + m : ℕ) : ℤ)) * (2 : ℝ) ^ n := by
        calc ‖(k.val : ℚ_[2]) - (k0.val : ℚ_[2])‖ * (2 : ℝ) ^ n
          _ ≤ (2 : ℝ) ^ (-(m : ℤ)) := hsub
          _ = (2 : ℝ) ^ (-((n + m : ℕ) : ℤ)) * (2 : ℝ) ^ n := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
            congr 1; omega
      exact le_of_mul_le_mul_right hmul h2n
    have hdZ : ((2 : ℤ) ^ (n + m)) ∣ ((k.val : ℤ) - (k0.val : ℤ)) := by
      by_cases hkeq : k.val = k0.val
      · simp [hkeq]
      · have hpadic : (2 : ℤ_[2]) ^ (n + m) ∣ ((k.val : ℤ_[2]) - (k0.val : ℤ_[2])) := by
          have hc : ‖((k.val : ℚ_[2]) - (k0.val : ℚ_[2])) * (2 : ℚ_[2]) ^ (-((n + m : ℕ) : ℤ))‖ ≤ 1 := by
            rw [norm_mul, q4, neg_neg, zpow_natCast]
            calc ‖(k.val : ℚ_[2]) - (k0.val : ℚ_[2])‖ * (2 : ℝ) ^ (n + m)
              _ ≤ (2 : ℝ) ^ (-((n + m : ℕ) : ℤ)) * (2 : ℝ) ^ (n + m) :=
                mul_le_mul_of_nonneg_right hknorm (by positivity)
              _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
          refine ⟨⟨((k.val : ℚ_[2]) - (k0.val : ℚ_[2])) * (2 : ℚ_[2]) ^ (-((n + m : ℕ) : ℤ)), hc⟩, ?_⟩
          apply Subtype.ext
          change (k.val : ℚ_[2]) - (k0.val : ℚ_[2]) =
            (2 : ℚ_[2]) ^ (n + m) * (((k.val : ℚ_[2]) - (k0.val : ℚ_[2])) * (2 : ℚ_[2]) ^ (-((n + m : ℕ) : ℤ)))
          rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
          simp
        exact q25 (n + m) k.val k0.val hpadic
    have hlt1 : (k.val : ℤ) < (2 : ℤ) ^ (n + m) := by exact_mod_cast k.isLt
    have hlt2 : (k0.val : ℤ) < (2 : ℤ) ^ (n + m) := by exact_mod_cast k0.isLt
    obtain ⟨t, ht⟩ := hdZ
    have ht0 : t = 0 := by
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (n + m) := by positivity
      have h1 : -((2 : ℤ) ^ (n + m)) < (k.val : ℤ) - (k0.val : ℤ) := by omega
      have h2 : (k.val : ℤ) - (k0.val : ℤ) < (2 : ℤ) ^ (n + m) := by omega
      rw [ht] at h1 h2
      nlinarith
    rw [ht0, mul_zero] at ht
    ext
    omega

private lemma q16 (m : ℕ) (x : ℚ_[2]) (hx : ‖x‖ ≤ 1) :
    ∃! k : Fin (2 ^ m), ‖x - (k.val : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  obtain ⟨k, hk, huniq⟩ := q19 0 m x (by simpa using hx)
  simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hk huniq
  refine ⟨⟨k.val, by simpa using k.isLt⟩, hk, fun y hy => ?_⟩
  have h := huniq ⟨y.val, by simpa using y.isLt⟩ hy
  exact Fin.ext (by simpa using congrArg Fin.val h)

/-! ### Part 3: Möbius action of `GL₂(ℚ_2)` on `P¹(ℚ_2) = Option ℚ_[2]` -/

private abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) ℚ_[2]

private noncomputable def q6 (g : GL2) : Option ℚ_[2] → Option ℚ_[2]
  | none =>
      if g.val 1 0 = 0 then none else some (g.val 0 0 / g.val 1 0)
  | some x =>
      if g.val 1 0 * x + g.val 1 1 = 0 then none
      else some ((g.val 0 0 * x + g.val 0 1) / (g.val 1 0 * x + g.val 1 1))

private lemma q35 (g : GL2) : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := by
  have h := Matrix.GeneralLinearGroup.det_ne_zero g
  rwa [Matrix.det_fin_two] at h

private lemma q63 (z : Option ℚ_[2]) : q6 1 z = z := by
  cases z with
  | none => simp [q6]
  | some x => simp [q6]

private lemma q22 (g h : GL2) (z : Option ℚ_[2]) :
    q6 (g * h) z = q6 g (q6 h z) := by
  have hdetg := q35 g
  have hdeth := q35 h
  set a := g.val 0 0 with ha; set b := g.val 0 1 with hb; set c := g.val 1 0 with hc_def; set d := g.val 1 1 with hd_def
  set p := h.val 0 0 with hp_def; set q := h.val 0 1 with hq_def; set r := h.val 1 0 with hr_def; set s := h.val 1 1 with hs_def
  have hm00 : (g * h).val 0 0 = a * p + b * r := by simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, p, r]
  have hm01 : (g * h).val 0 1 = a * q + b * s := by simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, q, s]
  have hm10 : (g * h).val 1 0 = c * p + d * r := by simp [Matrix.mul_apply, Fin.sum_univ_two, c, d, p, r]
  have hm11 : (g * h).val 1 1 = c * q + d * s := by simp [Matrix.mul_apply, Fin.sum_univ_two, c, d, q, s]
  cases z with
  | none =>
    simp only [q6, hm00, hm10, ← ha, ← hb, ← hc_def, ← hd_def, ← hp_def, ← hq_def, ← hr_def, ← hs_def]
    by_cases hr : r = 0
    · have hp : p ≠ 0 := by intro hp0; apply hdeth; simp [hr, hp0]
      simp only [hr, ↓reduceIte, mul_zero, add_zero]
      by_cases hc : c = 0
      · simp [hc]
      · have hcp : c * p ≠ 0 := mul_ne_zero hc hp
        simp only [hc, hcp, ↓reduceIte]
        congr 1; field_simp [hp, hc]
    · simp only [hr, ↓reduceIte]
      have hden : c * (p / r) + d = (c * p + d * r) / r := by field_simp [hr]
      have hnum : a * (p / r) + b = (a * p + b * r) / r := by field_simp [hr]
      rw [hden, hnum]
      by_cases hcpd : c * p + d * r = 0
      · simp [hcpd]
      · have hdiv : (c * p + d * r) / r ≠ 0 := div_ne_zero hcpd hr
        simp only [hcpd, hdiv, ↓reduceIte]
        congr 1; field_simp [hr, hcpd]
  | some x =>
    simp only [q6, hm00, hm01, hm10, hm11, ← ha, ← hb, ← hc_def, ← hd_def, ← hp_def, ← hq_def, ← hr_def, ← hs_def]
    have hnum_id : (a * p + b * r) * x + (a * q + b * s) = a * (p * x + q) + b * (r * x + s) := by ring
    have hden_id : (c * p + d * r) * x + (c * q + d * s) = c * (p * x + q) + d * (r * x + s) := by ring
    rw [hnum_id, hden_id]
    by_cases hrs : r * x + s = 0
    · have hpq : p * x + q ≠ 0 := by
        intro hpq0
        apply hdeth
        have : (p * s - q * r) * x = (p * x + q) * s - q * (r * x + s) := by ring
        by_cases hx0 : x = 0
        · simp [hx0] at hrs hpq0; simp [hrs, hpq0]
        · rw [hpq0, hrs] at this
          have hpsqr : p * s - q * r = 0 := by
            apply mul_right_cancel₀ hx0
            simpa using this
          exact hpsqr
      simp only [hrs, ↓reduceIte, mul_zero, add_zero]
      by_cases hc : c = 0
      · simp [hc]
      · have hcpq : c * (p * x + q) ≠ 0 := mul_ne_zero hc hpq
        simp only [hc, hcpq, ↓reduceIte]
        congr 1; field_simp [hpq, hc]
    · simp only [hrs, ↓reduceIte]
      have hden : c * ((p * x + q) / (r * x + s)) + d =
          (c * (p * x + q) + d * (r * x + s)) / (r * x + s) := by
        apply mul_right_cancel₀ hrs
        rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hrs, div_mul_cancel₀ _ hrs]
      have hnum : a * ((p * x + q) / (r * x + s)) + b =
          (a * (p * x + q) + b * (r * x + s)) / (r * x + s) := by
        apply mul_right_cancel₀ hrs
        rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hrs, div_mul_cancel₀ _ hrs]
      rw [hden, hnum]
      by_cases hbig : c * (p * x + q) + d * (r * x + s) = 0
      · simp [hbig]
      · have hdiv : (c * (p * x + q) + d * (r * x + s)) / (r * x + s) ≠ 0 := div_ne_zero hbig hrs
        simp only [hbig, hdiv, ↓reduceIte]
        congr 1; rw [div_div_div_cancel_right₀ hrs]

private noncomputable def q24 (a d : ℚ_[2]) (ha : a ≠ 0) (hd : d ≠ 0) : GL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, d]
    (by rw [Matrix.det_fin_two]; simp [ha, hd])

private noncomputable def q31 : GL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0]
    (by rw [Matrix.det_fin_two]; norm_num)

private noncomputable def q20 (v : ℚ_[2]) : GL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; v, 1]
    (by rw [Matrix.det_fin_two]; norm_num)

private lemma q14 (u : ℚ_[2]) : (unipotent 2 u)⁻¹ = unipotent 2 (-u) := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two]

private lemma q46 (v : ℚ_[2]) : (q20 v)⁻¹ = q20 (-v) := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q20, Matrix.mul_apply, Fin.sum_univ_two]

private lemma q38 : q31⁻¹ = q31 := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q31, Matrix.mul_apply, Fin.sum_univ_two]

private lemma q32 (a d : ℚ_[2]) (ha : a ≠ 0) (hd : d ≠ 0) :
    (q24 a d ha hd)⁻¹ = q24 a⁻¹ d⁻¹ (inv_ne_zero ha) (inv_ne_zero hd) := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q24, Matrix.mul_apply, Fin.sum_univ_two, ha, hd]

private lemma q10 (u : ℚ_[2]) : q6 (unipotent 2 u) none = none := by
  simp [q6, unipotent]

private lemma q2 (u x : ℚ_[2]) :
    q6 (unipotent 2 u) (some x) = some (x + u) := by
  simp [q6, unipotent]

private lemma q29 (a d : ℚ_[2]) (ha : a ≠ 0) (hd : d ≠ 0) :
    q6 (q24 a d ha hd) none = none := by
  simp [q6, q24]

private lemma q13 (a d : ℚ_[2]) (ha : a ≠ 0) (hd : d ≠ 0) (x : ℚ_[2]) :
    q6 (q24 a d ha hd) (some x) = some (a * x / d) := by
  simp [q6, q24, hd]

private lemma q33 : q6 q31 none = some 0 := by
  simp [q6, q31]

private lemma q18 (x : ℚ_[2]) :
    q6 q31 (some x) = if x = 0 then none else some x⁻¹ := by
  by_cases hx : x = 0 <;> simp [q6, q31, hx]

private lemma q40 (v : ℚ_[2]) : q6 (q20 v) (some 0) = some 0 := by
  simp [q6, q20]

private lemma mobius_lower_none (v : ℚ_[2]) :
    q6 (q20 v) none = if v = 0 then none else some v⁻¹ := by
  by_cases hv : v = 0 <;> simp [q6, q20, hv]

private lemma q49 (v x : ℚ_[2]) :
    q6 (q20 v) (some x) = if v * x + 1 = 0 then none else some (x / (v * x + 1)) := by
  simp [q6, q20]

private lemma q64 (g : GL2) :
    (∃ (a d b : ℚ_[2]) (ha : a ≠ 0) (hd : d ≠ 0), g = unipotent 2 b * q24 a d ha hd) ∨
    (∃ (b1 b2 a d : ℚ_[2]) (ha : a ≠ 0) (hd : d ≠ 0),
      g = unipotent 2 b1 * q24 a d ha hd * q31 * unipotent 2 b2) := by
  have hdet := q35 g
  set a := g.val 0 0; set b := g.val 0 1; set c := g.val 1 0; set d := g.val 1 1
  by_cases hc : c = 0
  · have ha : a ≠ 0 := by intro h; apply hdet; simp [h, hc]
    have hd : d ≠ 0 := by intro h; apply hdet; simp [h, hc]
    left
    refine ⟨a, d, b / d, ha, hd, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotent, q24, Matrix.mul_apply, Fin.sum_univ_two, hc, div_mul_cancel₀ _ hd, a, b, c, d]
  · right
    have hdet' : -(a * d - b * c) / c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hdet) hc
    refine ⟨a / c, d / c, -(a * d - b * c) / c, c, hdet', hc, ?_⟩
    have hc' : g.val 1 0 ≠ 0 := hc
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotent, q24, q31, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] <;>
      field_simp [hc'] <;> ring

/-! ### Part 4: Locally constant functions on `P¹(ℚ_2)` and the Steinberg representation `St` -/

private def q26 (f : Option ℚ_[2] → ℂ) : Prop :=
  (∃ R : ℕ, ∀ x : ℚ_[2], (2 : ℝ) ^ R ≤ ‖x‖ → f (some x) = f none) ∧
  (∃ M : ℕ, ∀ x y : ℚ_[2], ‖x - y‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) → f (some x) = f (some y))

private def q11 : Submodule ℂ (Option ℚ_[2] → ℂ) where
  carrier := {f | q26 f}
  zero_mem' := ⟨⟨0, fun _ _ => rfl⟩, ⟨0, fun _ _ _ => rfl⟩⟩
  add_mem' := by
    rintro f g ⟨⟨Rf, hRf⟩, ⟨Mf, hMf⟩⟩ ⟨⟨Rg, hRg⟩, ⟨Mg, hMg⟩⟩
    refine ⟨⟨max Rf Rg, fun x hx => ?_⟩, ⟨max Mf Mg, fun x y hxy => ?_⟩⟩
    · have h1 : (2 : ℝ) ^ Rf ≤ ‖x‖ := (pow_le_pow_right₀ (by norm_num) (le_max_left _ _)).trans hx
      have h2 : (2 : ℝ) ^ Rg ≤ ‖x‖ := (pow_le_pow_right₀ (by norm_num) (le_max_right _ _)).trans hx
      simp [hRf x h1, hRg x h2]
    · have h1 : ‖x - y‖ ≤ (2 : ℝ) ^ (-(Mf : ℤ)) :=
        hxy.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have h2 : ‖x - y‖ ≤ (2 : ℝ) ^ (-(Mg : ℤ)) :=
        hxy.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
      simp [hMf x y h1, hMg x y h2]
  smul_mem' := by
    rintro c f ⟨⟨R, hR⟩, ⟨M, hM⟩⟩
    exact ⟨⟨R, fun x hx => by simp [hR x hx]⟩, ⟨M, fun x y hxy => by simp [hM x y hxy]⟩⟩

private lemma q8 {ι : Type*} (s : Finset ι) (f : ι → q11)
    (z : Option ℚ_[2]) :
    (∑ i ∈ s, f i).1 z = ∑ i ∈ s, (f i).1 z := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congrArg (fun t => (f a).1 z + t) ih

private lemma q28 {f : Option ℚ_[2] → ℂ} (hf : q26 f) (u : ℚ_[2]) :
    q26 (fun z => f (q6 (unipotent 2 u) z)) := by
  obtain ⟨⟨R, hR⟩, ⟨M, hM⟩⟩ := hf
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ‖u‖ < (2 : ℝ) ^ K := by
    obtain ⟨K, hK⟩ := exists_nat_gt ‖u‖
    exact ⟨K, hK.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
  refine ⟨⟨max R K, fun x hx => ?_⟩, ⟨M, fun x y hxy => ?_⟩⟩
  · dsimp only
    rw [q2, q10]
    have hKle : ‖u‖ < ‖x‖ := hK.trans_le ((pow_le_pow_right₀ (by norm_num) (le_max_right _ _)).trans hx)
    have hnx : ‖x + u‖ = ‖x‖ := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hKle) |>.trans (max_eq_left hKle.le)
    exact hR (x + u) (hnx ▸ (pow_le_pow_right₀ (by norm_num) (le_max_left _ _)).trans hx)
  · dsimp only
    rw [q2, q2]
    exact hM (x + u) (y + u) (by simpa [add_sub_add_right_eq_sub] using hxy)

private lemma q34 {f : Option ℚ_[2] → ℂ} (hf : q26 f)
    (a d : ℚ_[2]) (ha : a ≠ 0) (hd : d ≠ 0) :
    q26 (fun z => f (q6 (q24 a d ha hd) z)) := by
  obtain ⟨⟨R, hR⟩, ⟨M, hM⟩⟩ := hf
  have hc0 : a / d ≠ 0 := div_ne_zero ha hd
  have hc_norm : ‖a / d‖ = (2 : ℝ) ^ (-(a / d).valuation) := by
    simpa using Padic.norm_eq_zpow_neg_valuation hc0
  set v : ℤ := (a / d).valuation
  let R' : ℕ := (max (R : ℤ) ((R : ℤ) + v)).toNat
  let M' : ℕ := (max (M : ℤ) ((M : ℤ) - v)).toNat
  refine ⟨⟨R', fun x hx => ?_⟩, ⟨M', fun x y hxy => ?_⟩⟩
  · dsimp only
    rw [q13, q29, mul_div_right_comm]
    have h1 : ‖a / d * x‖ = (2 : ℝ) ^ (-v) * ‖x‖ := by rw [norm_mul, hc_norm]
    apply hR
    rw [h1]
    have hR' : (R : ℤ) + v ≤ (R' : ℤ) := le_trans (le_max_right _ _) (Int.self_le_toNat _)
    calc (2 : ℝ) ^ R = (2 : ℝ) ^ (-v) * (2 : ℝ) ^ ((R : ℤ) + v) := by
          rw [← zpow_add₀ (by norm_num), ← zpow_natCast]; congr 1; omega
      _ ≤ (2 : ℝ) ^ (-v) * (2 : ℝ) ^ R' := by
          gcongr; rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hR'
      _ ≤ (2 : ℝ) ^ (-v) * ‖x‖ := mul_le_mul_of_nonneg_left hx (by positivity)
  · dsimp only
    rw [q13, q13]
    apply hM
    have heq : a * x / d - a * y / d = (a / d) * (x - y) := by ring
    rw [heq, norm_mul, hc_norm]
    have hM' : (M : ℤ) - v ≤ (M' : ℤ) := le_trans (le_max_right _ _) (Int.self_le_toNat _)
    calc (2 : ℝ) ^ (-v) * ‖x - y‖
      _ ≤ (2 : ℝ) ^ (-v) * (2 : ℝ) ^ (-(M' : ℤ)) := mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = (2 : ℝ) ^ (-v + -(M' : ℤ)) := (zpow_add₀ (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (-(M : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)

private lemma q41 {f : Option ℚ_[2] → ℂ} (hf : q26 f) :
    q26 (fun z => f (q6 q31 z)) := by
  obtain ⟨⟨R, hR⟩, ⟨M, hM⟩⟩ := hf
  refine ⟨⟨M, fun x hx => ?_⟩, ⟨M + 2 * R + 1, fun x y hxy => ?_⟩⟩
  · dsimp only
    rw [q33, q18]
    have hx0 : x ≠ 0 := by
      intro h; simp [h] at hx
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
    simp only [hx0, ↓reduceIte]
    apply hM x⁻¹ 0
    rw [sub_zero, norm_inv]
    calc ‖x‖⁻¹ ≤ ((2 : ℝ) ^ M)⁻¹ := inv_anti₀ (by positivity) hx
      _ = (2 : ℝ) ^ (-(M : ℤ)) := by rw [zpow_neg, zpow_natCast]
  · dsimp only
    rw [q18, q18]
    by_cases hx_small : ‖x‖ ≤ (2 : ℝ) ^ (-(R : ℤ))
    · have hy_small : ‖y‖ ≤ (2 : ℝ) ^ (-(R : ℤ)) := by
        have hy_eq : y = x - (x - y) := by ring
        rw [hy_eq]
        refine (q7 _ _).trans (max_le hx_small ?_)
        exact hxy.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have hfx : f (if x = 0 then none else some x⁻¹) = f none := by
        by_cases hx0 : x = 0
        · simp [hx0]
        · simp only [hx0, ↓reduceIte]
          apply hR x⁻¹
          rw [norm_inv]
          have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx0
          calc (2 : ℝ) ^ R = ((2 : ℝ) ^ (-(R : ℤ)))⁻¹ := by rw [zpow_neg, zpow_natCast, inv_inv]
            _ ≤ ‖x‖⁻¹ := inv_anti₀ hpos hx_small
      have hfy : f (if y = 0 then none else some y⁻¹) = f none := by
        by_cases hy0 : y = 0
        · simp [hy0]
        · simp only [hy0, ↓reduceIte]
          apply hR y⁻¹
          rw [norm_inv]
          have hpos : (0 : ℝ) < ‖y‖ := norm_pos_iff.mpr hy0
          calc (2 : ℝ) ^ R = ((2 : ℝ) ^ (-(R : ℤ)))⁻¹ := by rw [zpow_neg, zpow_natCast, inv_inv]
            _ ≤ ‖y‖⁻¹ := inv_anti₀ hpos hy_small
      rw [hfx, hfy]
    · push Not at hx_small
      have hlt : ‖x - y‖ < ‖x‖ := by
        calc ‖x - y‖ ≤ (2 : ℝ) ^ (-((M + 2 * R + 1 : ℕ) : ℤ)) := hxy
          _ ≤ (2 : ℝ) ^ (-(R : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ < ‖x‖ := hx_small
      have hy_norm : ‖y‖ = ‖x‖ := by
        have hy_eq : y = x + (-(x - y)) := by ring
        rw [hy_eq]
        have hlt' : ‖-(x - y)‖ < ‖x‖ := by rw [norm_neg]; exact hlt
        exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt')).trans (max_eq_left hlt'.le)
      have hx0 : x ≠ 0 := norm_pos_iff.mp ((by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(R : ℤ))).trans hx_small)
      have hy0 : y ≠ 0 := norm_pos_iff.mp (hy_norm ▸ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(R : ℤ))).trans hx_small)
      simp only [hx0, hy0, ↓reduceIte]
      apply hM x⁻¹ y⁻¹
      have hdiff : x⁻¹ - y⁻¹ = -(x - y) / (x * y) := by field_simp [hx0, hy0]; ring
      rw [hdiff, norm_div, norm_neg, norm_mul, hy_norm]
      have hden : (2 : ℝ) ^ (-((2 * R : ℕ) : ℤ)) ≤ ‖x‖ * ‖x‖ := by
        have h1 : (2 : ℝ) ^ (-(R : ℤ)) * (2 : ℝ) ^ (-(R : ℤ)) ≤ ‖x‖ * ‖x‖ :=
          mul_le_mul hx_small.le hx_small.le (by positivity) (norm_nonneg _)
        rw [← zpow_add₀ (by norm_num)] at h1
        convert h1 using 2; omega
      calc ‖x - y‖ / (‖x‖ * ‖x‖)
        _ ≤ (2 : ℝ) ^ (-((M + 2 * R + 1 : ℕ) : ℤ)) / (2 : ℝ) ^ (-((2 * R : ℕ) : ℤ)) := by
          exact div_le_div₀ (by positivity) hxy (by positivity) hden
        _ = (2 : ℝ) ^ (-((M + 2 * R + 1 : ℕ) : ℤ) - (-((2 * R : ℕ) : ℤ))) := (zpow_sub₀ (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (-(M : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)

private lemma q43 {f : Option ℚ_[2] → ℂ} (hf : q26 f) (g : GL2) :
    q26 (fun z => f (q6 g z)) := by
  rcases q64 g with ⟨a, d, b, ha, hd, rfl⟩ | ⟨b1, b2, a, d, ha, hd, rfl⟩
  · have h1 := q28 hf b
    have h2 := q34 h1 a d ha hd
    simpa [q22] using h2
  · have h1 := q28 hf b1
    have h2 := q34 h1 a d ha hd
    have h3 := q41 h2
    have h4 := q28 h3 b2
    simpa [q22] using h4

private noncomputable def πLoc (g : GL2) : Module.End ℂ q11 where
  toFun f := ⟨fun z => f.1 (q6 g⁻¹ z), q43 f.2 g⁻¹⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma q67 : πLoc 1 = 1 := by
  ext f z
  simp [πLoc, q63]

private lemma q68 (g h : GL2) : πLoc (g * h) = πLoc g * πLoc h := by
  ext f z
  simp [πLoc, mul_inv_rev, q22]

private def q50 (c : ℂ) : q11 :=
  ⟨fun _ => c, ⟨⟨0, fun _ _ => rfl⟩, ⟨0, fun _ _ _ => rfl⟩⟩⟩

private def q1 : Submodule ℂ q11 where
  carrier := {f | ∃ c : ℂ, ∀ z, f.1 z = c}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := by rintro f g ⟨cf, hcf⟩ ⟨cg, hcg⟩; exact ⟨cf + cg, fun z => by simp [hcf z, hcg z]⟩
  smul_mem' := by rintro a f ⟨cf, hcf⟩; exact ⟨a * cf, fun z => by simp [hcf z]⟩

private abbrev St : Type := q11 ⧸ q1

private lemma q53 (g : GL2) :
    q1 ≤ q1.comap (πLoc g) := by
  rintro f ⟨c, hc⟩
  exact ⟨c, fun z => hc (q6 g⁻¹ z)⟩

private noncomputable def πSt : GL2 →* Module.End ℂ St where
  toFun g := Submodule.mapQ q1 q1 (πLoc g) (q53 g)
  map_one' := by
    apply LinearMap.ext
    intro v
    refine Quotient.inductionOn' v fun f => ?_
    change Submodule.mkQ q1 (πLoc 1 f) = Submodule.mkQ q1 f
    rw [q67]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    refine Quotient.inductionOn' v fun f => ?_
    change Submodule.mkQ q1 (πLoc (g * h) f) =
      Submodule.mkQ q1 (πLoc g (πLoc h f))
    rw [q68]; rfl

/-! ### Part 5: Smoothness and admissibility of `πSt` -/

private def q55 (k : ℕ) : Set GL2 :=
  {g : GL2 | ∀ i j : Fin 2,
    ‖g.val i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ < (2 : ℝ) ^ (-(k : ℤ)) ∧
    ‖g.inv i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ < (2 : ℝ) ^ (-(k : ℤ))}

private lemma q59 (k : ℕ) : IsOpen (q55 k) := by
  have h1 : ∀ i j : Fin 2, IsOpen {g : GL2 | ‖g.val i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ < (2 : ℝ) ^ (-(k : ℤ))} := by
    intro i j
    have hcont : Continuous (fun g : GL2 => ‖g.val i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖) := by
      have hval : Continuous (fun g : GL2 => g.val) := Units.continuous_val
      have hentry : Continuous (fun g : GL2 => g.val i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp hval)
      exact (hentry.sub continuous_const).norm
    exact isOpen_lt hcont continuous_const
  have h2 : ∀ i j : Fin 2, IsOpen {g : GL2 | ‖g.inv i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ < (2 : ℝ) ^ (-(k : ℤ))} := by
    intro i j
    have hcont : Continuous (fun g : GL2 => ‖g.inv i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖) := by
      have hinv : Continuous (fun g : GL2 => g.inv) := Units.continuous_coe_inv
      have hentry : Continuous (fun g : GL2 => g.inv i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp hinv)
      exact (hentry.sub continuous_const).norm
    exact isOpen_lt hcont continuous_const
  have heq : q55 k = ⋂ i : Fin 2, ⋂ j : Fin 2,
      ({g : GL2 | ‖g.val i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ < (2 : ℝ) ^ (-(k : ℤ))} ∩
       {g : GL2 | ‖g.inv i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ < (2 : ℝ) ^ (-(k : ℤ))}) := by
    ext g; simp [q55]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (h1 i j).inter (h2 i j)

private lemma q57 (k : ℕ) : (1 : GL2) ∈ q55 k := by
  intro i j
  simp only [Units.val_one, Units.inv_eq_val_inv, inv_one, sub_self, norm_zero]
  exact ⟨by positivity, by positivity⟩

private lemma q61 : IsSmooth πSt := by
  intro v
  refine Quotient.inductionOn' v fun f => ?_
  obtain ⟨⟨R, hR⟩, ⟨M, hM⟩⟩ := f.2
  let k : ℕ := max M 1 + 2 * R + 1
  refine ⟨q55 k, q59 k, q57 k, fun g hg => ?_⟩
  change Submodule.mkQ q1 (πLoc g f) = Submodule.mkQ q1 f
  congr 1
  ext z
  change f.1 (q6 g⁻¹ z) = f.1 z
  set a := g.inv 0 0; set b := g.inv 0 1; set c := g.inv 1 0; set d := g.inv 1 1
  have ha1 : ‖a - 1‖ < (2 : ℝ) ^ (-(k : ℤ)) := by simpa [a] using (hg 0 0).2
  have hb1 : ‖b‖ < (2 : ℝ) ^ (-(k : ℤ)) := by simpa [b] using (hg 0 1).2
  have hc1 : ‖c‖ < (2 : ℝ) ^ (-(k : ℤ)) := by simpa [c] using (hg 1 0).2
  have hd1 : ‖d - 1‖ < (2 : ℝ) ^ (-(k : ℤ)) := by simpa [d] using (hg 1 1).2
  have hk_pos : (2 : ℝ) ^ (-(k : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  have hna : ‖a‖ = 1 := by
    have : a = 1 + (a - 1) := by ring
    rw [this]
    have hlt : ‖a - 1‖ < ‖(1 : ℚ_[2])‖ := by simpa using ha1.trans hk_pos
    exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt)).trans (by simpa using max_eq_left hlt.le)
  have hnd : ‖d‖ = 1 := by
    have : d = 1 + (d - 1) := by ring
    rw [this]
    have hlt : ‖d - 1‖ < ‖(1 : ℚ_[2])‖ := by simpa using hd1.trans hk_pos
    exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt)).trans (by simpa using max_eq_left hlt.le)
  have h2R_le_2k : (2 : ℝ) ^ R ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  cases z with
  | none =>
    simp only [q6, Units.val_inv_eq_inv_val]
    change f.1 (if c = 0 then none else some (a / c)) = f.1 none
    by_cases hc0 : c = 0
    · simp [hc0]
    · simp only [hc0, ↓reduceIte]
      apply hR (a / c)
      rw [norm_div, hna]
      have hpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc0
      calc (2 : ℝ) ^ R ≤ (2 : ℝ) ^ k := h2R_le_2k
        _ = ((2 : ℝ) ^ (-(k : ℤ)))⁻¹ := by rw [zpow_neg, zpow_natCast, inv_inv]
        _ ≤ ‖c‖⁻¹ := inv_anti₀ hpos hc1.le
        _ = 1 / ‖c‖ := (one_div _).symm
  | some x =>
    simp only [q6, Units.val_inv_eq_inv_val]
    change f.1 (if c * x + d = 0 then none else some ((a * x + b) / (c * x + d))) = f.1 (some x)
    by_cases hxR : (2 : ℝ) ^ R ≤ ‖x‖
    · rw [hR x hxR]
      by_cases hcd : c * x + d = 0
      · simp [hcd]
      · simp only [hcd, ↓reduceIte]
        apply hR
        have h1x : 1 ≤ ‖x‖ := le_trans (one_le_pow₀ (by norm_num)) hxR
        have hbx : ‖b‖ < ‖a * x‖ := by
          rw [norm_mul, hna, one_mul]
          exact (hb1.trans hk_pos).trans_le h1x
        have hnum : ‖a * x + b‖ = ‖x‖ := by
          rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hbx), max_eq_left hbx.le, norm_mul, hna, one_mul]
        rw [norm_div, hnum]
        by_cases hcx1 : ‖c * x‖ ≤ 1
        · have hden_le : ‖c * x + d‖ ≤ 1 :=
            (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hcx1 hnd.le)
          have hpos : 0 < ‖c * x + d‖ := norm_pos_iff.mpr hcd
          calc (2 : ℝ) ^ R ≤ ‖x‖ := hxR
            _ = ‖x‖ / 1 := (div_one _).symm
            _ ≤ ‖x‖ / ‖c * x + d‖ := div_le_div_of_nonneg_left (norm_nonneg _) hpos hden_le
        · push Not at hcx1
          have hden : ‖c * x + d‖ = ‖c‖ * ‖x‖ := by
            have hlt : ‖d‖ < ‖c * x‖ := hnd.symm ▸ hcx1
            rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt), max_eq_left hlt.le, norm_mul]
          rw [hden]
          have hx0 : ‖x‖ ≠ 0 := ne_of_gt ((by positivity : (0 : ℝ) < 1).trans_le h1x)
          have hc0 : ‖c‖ > 0 := by
            by_contra hc0'
            push Not at hc0'
            have : ‖c‖ = 0 := le_antisymm hc0' (norm_nonneg _)
            rw [norm_mul, this, zero_mul] at hcx1
            linarith
          have hsimp : ‖x‖ / (‖c‖ * ‖x‖) = ‖c‖⁻¹ := by field_simp [hx0]
          rw [hsimp]
          calc (2 : ℝ) ^ R ≤ (2 : ℝ) ^ k := h2R_le_2k
            _ = ((2 : ℝ) ^ (-(k : ℤ)))⁻¹ := by rw [zpow_neg, zpow_natCast, inv_inv]
            _ ≤ ‖c‖⁻¹ := inv_anti₀ hc0 hc1.le
    · push Not at hxR
      have hcx_lt : ‖c * x‖ < 1 := by
        rw [norm_mul]
        calc ‖c‖ * ‖x‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ R :=
              mul_le_mul hc1.le hxR.le (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (-(k : ℤ) + R) := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
          _ < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
      have hden : ‖c * x + d‖ = 1 := by
        have hlt : ‖c * x‖ < ‖d‖ := hnd.symm ▸ hcx_lt
        rw [add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt), max_eq_left hlt.le, hnd]
      have hcd : c * x + d ≠ 0 := norm_pos_iff.mp (hden.symm ▸ zero_lt_one)
      simp only [hcd, ↓reduceIte]
      apply hM
      have hdiff : (a * x + b) / (c * x + d) - x =
          ((a - d) * x + b - c * x * x) / (c * x + d) := by
        apply mul_right_cancel₀ hcd
        rw [sub_mul, div_mul_cancel₀ _ hcd, div_mul_cancel₀ _ hcd]
        ring
      rw [hdiff, norm_div, hden, div_one]
      have had : ‖a - d‖ < (2 : ℝ) ^ (-(k : ℤ)) := by
        have : a - d = (a - 1) - (d - 1) := by ring
        rw [this]
        exact (q7 _ _).trans_lt (max_lt ha1 hd1)
      have h1 : ‖(a - d) * x‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
        rw [norm_mul]
        calc ‖a - d‖ * ‖x‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ R :=
              mul_le_mul had.le hxR.le (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (-(k : ℤ) + R) := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
          _ ≤ (2 : ℝ) ^ (-(M : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : ‖b‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) :=
        hb1.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have h3 : ‖c * x * x‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
        rw [norm_mul, norm_mul]
        calc ‖c‖ * ‖x‖ * ‖x‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ R * (2 : ℝ) ^ R := by
              have hcx : ‖c‖ * ‖x‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ R :=
                mul_le_mul hc1.le hxR.le (norm_nonneg _) (by positivity)
              exact mul_le_mul hcx hxR.le (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (-(k : ℤ) + R + R) := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
          _ ≤ (2 : ℝ) ^ (-(M : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact (q7 _ _).trans
        (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)

private lemma q44 : Continuous (fun u : ℚ_[2] => unipotent 2 u) := by
  rw [Units.continuous_iff]
  constructor
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [unipotent] <;> fun_prop
  · have hinv : (fun u : ℚ_[2] => (unipotent 2 u)⁻¹.val) = fun u => (unipotent 2 (-u)).val := by
      ext u i j; rw [q14]
    change Continuous (fun u : ℚ_[2] => ((unipotent 2 u)⁻¹ : GL2).val)
    rw [hinv]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [unipotent] <;> fun_prop

private lemma q47 : Continuous q20 := by
  rw [Units.continuous_iff]
  constructor
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [q20] <;> fun_prop
  · have hinv : (fun v : ℚ_[2] => ((q20 v)⁻¹ : GL2).val) = fun v => (q20 (-v)).val := by
      ext v i j; rw [q46]
    change Continuous (fun v : ℚ_[2] => ((q20 v)⁻¹ : GL2).val)
    rw [hinv]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [q20] <;> fun_prop

private lemma q51 : IsAdmissible πSt := by
  refine ⟨q61, fun K hK_open _ => ?_⟩
  have h1K : (1 : GL2) ∈ (K : Set GL2) := K.one_mem
  have hU_open : IsOpen ((fun u : ℚ_[2] => unipotent 2 u) ⁻¹' (K : Set GL2)) :=
    hK_open.preimage q44
  have hL_open : IsOpen (q20 ⁻¹' (K : Set GL2)) :=
    hK_open.preimage q47
  have h0U : (0 : ℚ_[2]) ∈ (fun u : ℚ_[2] => unipotent 2 u) ⁻¹' (K : Set GL2) := by
    have : unipotent 2 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [unipotent]
    simpa [this] using h1K
  have h0L : (0 : ℚ_[2]) ∈ q20 ⁻¹' (K : Set GL2) := by
    have : q20 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [q20]
    simpa [this] using h1K
  obtain ⟨ε1, hε1_pos, hε1⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  obtain ⟨ε2, hε2_pos, hε2⟩ := Metric.isOpen_iff.mp hL_open 0 h0L
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 1 ≤ k ∧ (2 : ℝ) ^ (-(k : ℤ)) < min ε1 ε2 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hε1_pos hε2_pos) (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨max n 1, le_max_right _ _, ?_⟩
    calc (2 : ℝ) ^ (-((max n 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = ((2 : ℝ)⁻¹) ^ n := by rw [zpow_neg, zpow_natCast, inv_pow]
      _ < min ε1 ε2 := hn
  have hUK : ∀ u : ℚ_[2], ‖u‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) → unipotent 2 u ∈ K := fun u hu =>
    hε1 (by simpa [Metric.mem_ball, dist_zero_right] using hu.trans_lt (hk2.trans_le (min_le_left _ _)))
  have hLK : ∀ v : ℚ_[2], ‖v‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) → q20 v ∈ K := fun v hv =>
    hε2 (by simpa [Metric.mem_ball, dist_zero_right] using hv.trans_lt (hk2.trans_le (min_le_right _ _)))
  let S : Submodule ℂ q11 := (fixedSubmodule πSt K).comap (Submodule.mkQ q1)
  let ev : S →ₗ[ℂ] (Fin (2 ^ k) ⊕ Fin (2 ^ (k - 1)) → ℂ) :=
    { toFun := fun f idx => match idx with
        | Sum.inl a => f.1.1 (some (a.val : ℚ_[2]))
        | Sum.inr b => if b.val = 0 then f.1.1 none else f.1.1 (some ((2 * (b.val : ℚ_[2]))⁻¹))
      map_add' := fun _ _ => by ext idx; cases idx <;> simp <;> split_ifs <;> rfl
      map_smul' := fun _ _ => by ext idx; cases idx <;> simp <;> split_ifs <;> rfl }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hU_inv : ∀ u : ℚ_[2], ‖u‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) → ∀ z, f.1.1 (q6 (unipotent 2 (-u)) z) = f.1.1 z := by
      intro u hu
      have hfix : πSt (unipotent 2 u) (Submodule.mkQ q1 f.1) = Submodule.mkQ q1 f.1 :=
        f.2 (unipotent 2 u) (hUK u hu)
      have hmem : πLoc (unipotent 2 u) f.1 - f.1 ∈ q1 :=
        (Submodule.Quotient.eq q1).mp hfix
      obtain ⟨c, hc⟩ := hmem
      have hc0 : c = 0 := by
        have hnone := hc none
        simpa [πLoc, q14, q10] using hnone.symm
      intro z
      have hz := hc z
      rw [hc0] at hz
      simpa [πLoc, q14, sub_eq_zero] using hz
    have hL_inv : ∀ v : ℚ_[2], ‖v‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) → ∀ z, f.1.1 (q6 (q20 (-v)) z) = f.1.1 z := by
      intro v hv
      have hfix : πSt (q20 v) (Submodule.mkQ q1 f.1) = Submodule.mkQ q1 f.1 :=
        f.2 (q20 v) (hLK v hv)
      have hmem : πLoc (q20 v) f.1 - f.1 ∈ q1 :=
        (Submodule.Quotient.eq q1).mp hfix
      obtain ⟨c, hc⟩ := hmem
      have hc0 : c = 0 := by
        have hzero := hc (some 0)
        simpa [πLoc, q46, q40] using hzero.symm
      intro z
      have hz := hc z
      rw [hc0] at hz
      simpa [πLoc, q46, sub_eq_zero] using hz
    ext z
    change f.1.1 z = 0
    have hnone0 : f.1.1 none = 0 := by
      have := congrFun hf (Sum.inr ⟨0, by positivity⟩)
      simpa [ev] using this
    cases z with
    | none => exact hnone0
    | some x =>
      by_cases hx1 : ‖x‖ ≤ 1
      · obtain ⟨a, ha, -⟩ := q16 k x hx1
        have hshift := hU_inv (x - (a.val : ℚ_[2])) ha (some x)
        rw [q2] at hshift
        have hxeq : x + -(x - (a.val : ℚ_[2])) = (a.val : ℚ_[2]) := by ring
        rw [hxeq] at hshift
        have ha0 : f.1.1 (some (a.val : ℚ_[2])) = 0 := by
          have := congrFun hf (Sum.inl a)
          simpa [ev] using this
        rw [← hshift, ha0]
      · push Not at hx1
        have hx0 : x ≠ 0 := by intro h; simp [h] at hx1; linarith
        have hy_norm : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx1
        have h2y_norm : ‖x⁻¹ / 2‖ ≤ 1 := by
          have hnorm : ‖x⁻¹‖ = (2 : ℝ) ^ (-(x⁻¹).valuation) := by
            simpa using Padic.norm_eq_zpow_neg_valuation (inv_ne_zero hx0)
          have hval : 1 ≤ (x⁻¹).valuation := by
            by_contra hc; push Not at hc
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (-(x⁻¹).valuation) := one_le_zpow₀ (by norm_num) (by omega)
            linarith
          rw [norm_div, hnorm, q15, div_inv_eq_mul, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
          exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        obtain ⟨b, hb, -⟩ := q16 (k - 1) (x⁻¹ / 2) h2y_norm
        let v : ℚ_[2] := x⁻¹ - 2 * (b.val : ℚ_[2])
        have hv_norm : ‖v‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
          have hveq : v = 2 * (x⁻¹ / 2 - (b.val : ℚ_[2])) := by ring
          rw [hveq, norm_mul, q15]
          calc (2 : ℝ)⁻¹ * ‖x⁻¹ / 2 - (b.val : ℚ_[2])‖
            _ ≤ (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left hb (by positivity)
            _ = (2 : ℝ) ^ (-(1 : ℤ) + -((k - 1 : ℕ) : ℤ)) := by rw [← zpow_neg_one, ← zpow_add₀ (by norm_num)]
            _ = (2 : ℝ) ^ (-(k : ℤ)) := by congr 1; omega
        have hshift := hL_inv v hv_norm (some x)
        rw [q49] at hshift
        have hden : (-v) * x + 1 = 2 * (b.val : ℚ_[2]) * x := by
          dsimp [v]; field_simp [hx0]; ring
        rw [hden] at hshift
        by_cases hb0 : b.val = 0
        · simp only [hb0, Nat.cast_zero, mul_zero, zero_mul, ↓reduceIte] at hshift
          rw [← hshift, hnone0]
        · have hb0' : (b.val : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hb0
          have h2b0 : (2 : ℚ_[2]) * (b.val : ℚ_[2]) * x ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hb0') hx0
          simp only [h2b0, ↓reduceIte] at hshift
          have hfrac : x / (2 * (b.val : ℚ_[2]) * x) = (2 * (b.val : ℚ_[2]))⁻¹ := by
            field_simp [hx0, hb0']
          rw [hfrac] at hshift
          have hfb0 : f.1.1 (some (2 * (b.val : ℚ_[2]))⁻¹) = 0 := by
            have := congrFun hf (Sum.inr b)
            change (if b.val = 0 then f.1.1 none else f.1.1 (some (2 * (b.val : ℚ_[2]))⁻¹)) = 0 at this
            rwa [if_neg hb0] at this
          rw [← hshift, hfb0]
  have hS_fin : FiniteDimensional ℂ S := Module.Finite.of_injective ev hev_inj
  let qmap : S →ₗ[ℂ] fixedSubmodule πSt K :=
    { toFun := fun f => ⟨Submodule.mkQ q1 f.1, f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hq_surj : Function.Surjective qmap := by
    rintro ⟨v, hv⟩
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective q1 v
    exact ⟨⟨f, hv⟩, rfl⟩
  exact Module.Finite.of_surjective qmap hq_surj

/-! ### Part 6: Ball indicator functions, infinite-dimensionality, and irreducibility of `πSt` -/

private noncomputable def q3 (a : ℚ_[2]) (r : ℤ) : q11 :=
  ⟨fun z => match z with
      | none => 0
      | some x => if ‖x - a‖ ≤ (2 : ℝ) ^ (-r) then 1 else 0,
   by
     obtain ⟨K, hK⟩ : ∃ K : ℕ, max ‖a‖ ((2 : ℝ) ^ (-r)) < (2 : ℝ) ^ K := by
       obtain ⟨K, hK⟩ := exists_nat_gt (max ‖a‖ ((2 : ℝ) ^ (-r)))
       exact ⟨K, hK.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
     refine ⟨⟨K, fun x hx => ?_⟩, ⟨r.toNat, fun x y hxy => ?_⟩⟩
     · have hax : ‖a‖ < ‖x‖ := (le_max_left _ _).trans_lt (hK.trans_le hx)
       have hxa : ‖x - a‖ = ‖x‖ :=
         (q27 (ne_of_gt hax)).trans (max_eq_left hax.le)
       have hgt : (2 : ℝ) ^ (-r) < ‖x - a‖ :=
         hxa ▸ (le_max_right _ _).trans_lt (hK.trans_le hx)
       exact if_neg (not_le.mpr hgt)
     · have hle : (2 : ℝ) ^ (-(r.toNat : ℤ)) ≤ (2 : ℝ) ^ (-r) :=
         zpow_le_zpow_right₀ (by norm_num) (by omega)
       have hxy' : ‖x - y‖ ≤ (2 : ℝ) ^ (-r) := hxy.trans hle
       have hiff : ‖x - a‖ ≤ (2 : ℝ) ^ (-r) ↔ ‖y - a‖ ≤ (2 : ℝ) ^ (-r) := by
         constructor
         · intro h
           have : y - a = (x - a) - (x - y) := by ring
           rw [this]
           exact (q7 _ _).trans (max_le h hxy')
         · intro h
           have : x - a = (x - y) + (y - a) := by ring
           rw [this]
           exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxy' h)
       exact if_congr hiff rfl rfl⟩

private lemma q36 : ¬ FiniteDimensional ℂ St := by
  intro hfin
  let seq : ℕ → St := fun n => Submodule.mkQ q1 (q3 ((2 : ℚ_[2]) ^ (-((n + 1 : ℕ) : ℤ))) 0)
  have hli : LinearIndependent ℂ seq := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hmem : (∑ j ∈ s, g j • q3 ((2 : ℚ_[2]) ^ (-((j + 1 : ℕ) : ℤ))) 0) ∈ q1 := by
      have hq0 : Submodule.mkQ q1
          (∑ j ∈ s, g j • q3 ((2 : ℚ_[2]) ^ (-((j + 1 : ℕ) : ℤ))) 0) = 0 := by
        simpa [seq, map_sum, map_smul] using hg
      exact (Submodule.Quotient.mk_eq_zero q1).mp hq0
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c = 0 := by
      have hnone := hc none
      rw [q8] at hnone
      have hz : ∀ j ∈ s, (g j • q3 ((2 : ℚ_[2]) ^ (-((j + 1 : ℕ) : ℤ))) 0).1 none = 0 :=
        fun j _ => by simp [q3]
      rw [Finset.sum_eq_zero hz] at hnone
      exact hnone.symm
    have hpt := hc (some ((2 : ℚ_[2]) ^ (-((i + 1 : ℕ) : ℤ))))
    rw [hc0, q8] at hpt
    have hterm : ∀ j ∈ s,
        (g j • q3 ((2 : ℚ_[2]) ^ (-((j + 1 : ℕ) : ℤ))) 0).1
          (some ((2 : ℚ_[2]) ^ (-((i + 1 : ℕ) : ℤ)))) =
        if j = i then g i else 0 := by
      intro j _
      change g j * (if ‖(2 : ℚ_[2]) ^ (-((i + 1 : ℕ) : ℤ)) - (2 : ℚ_[2]) ^ (-((j + 1 : ℕ) : ℤ))‖ ≤ (2 : ℝ) ^ (-(0 : ℤ)) then (1 : ℂ) else 0) = _
      simp only [neg_zero, zpow_zero]
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte]
        have hne : ‖(2 : ℚ_[2]) ^ (-((i + 1 : ℕ) : ℤ))‖ ≠ ‖(2 : ℚ_[2]) ^ (-((j + 1 : ℕ) : ℤ))‖ := by
          rw [q4, q4, neg_neg, neg_neg, zpow_natCast, zpow_natCast]
          intro heq
          have : i + 1 = j + 1 := (StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2))) heq
          exact hji (by omega)
        have hgt : 1 < ‖(2 : ℚ_[2]) ^ (-((i + 1 : ℕ) : ℤ)) - (2 : ℚ_[2]) ^ (-((j + 1 : ℕ) : ℤ))‖ := by
          rw [q27 hne, q4, neg_neg, zpow_natCast]
          have : (1 : ℝ) < (2 : ℝ) ^ (i + 1) := one_lt_pow₀ (by norm_num) (by omega)
          exact this.trans_le (le_max_left _ _)
        rw [if_neg (not_le.mpr hgt), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i, if_pos hi] at hpt
    exact hpt
  have h1 : Module.rank ℂ St < Cardinal.aleph0 := Module.rank_lt_aleph0 ℂ St
  have h2 : Cardinal.aleph0 ≤ Module.rank ℂ St := by
    simpa [Cardinal.mk_nat] using hli.cardinal_lift_le_rank
  exact not_lt_of_ge h2 h1

private lemma q56 : Nontrivial St := by
  refine ⟨⟨Submodule.mkQ q1 (q3 0 0), 0, ?_⟩⟩
  intro h
  have hmem : q3 0 0 ∈ q1 := (Submodule.Quotient.mk_eq_zero _).mp h
  obtain ⟨c, hc⟩ := hmem
  have h1 := hc none
  have h2 := hc (some 0)
  simp [q3] at h1 h2
  rw [← h1] at h2
  exact one_ne_zero h2

private lemma q62 (N : ℕ) (k : Fin (2 ^ N)) :
    ∑ j : Fin (2 ^ N), e2 (-((j.val : ℚ_[2]) * (k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(N : ℤ)))) =
      if k.val = 0 then (2 ^ N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / ((2 : ℂ) ^ N)))
  have hterm : ∀ j : Fin (2 ^ N),
      e2 (-((j.val : ℚ_[2]) * (k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(N : ℤ)))) = ζ ^ j.val := by
    intro j
    rw [q70, ← Nat.cast_mul, q42 (j.val * k.val) N, ← Complex.exp_neg,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
  by_cases hk0 : k.val = 0
  · simp [hk0, ζ]
  · simp only [hk0, ↓reduceIte]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2N : ((2 : ℂ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
      have hrat : -((k.val : ℂ) / ((2 : ℂ) ^ N)) = (t : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc (2 * Real.pi * Complex.I : ℂ) * -((k.val : ℂ) / ((2 : ℂ) ^ N))
          _ = -(2 * Real.pi * Complex.I * (k.val : ℂ) / ((2 : ℂ) ^ N)) := by ring
          _ = (t : ℂ) * (2 * Real.pi * Complex.I) := ht
          _ = (2 * Real.pi * Complex.I) * (t : ℂ) := by ring
      have hint : -((k.val : ℤ)) = (t : ℤ) * ((2 : ℤ) ^ N) := by
        have hC : -((k.val : ℂ)) = (t : ℂ) * ((2 : ℂ) ^ N) := by
          have := congrArg (fun z => z * ((2 : ℂ) ^ N)) hrat
          simpa [div_mul_cancel₀ _ h2N] using this
        exact_mod_cast hC
      have hlt : k.val < 2 ^ N := k.isLt
      have hpos : (0 : ℤ) < (k.val : ℤ) := by omega
      have h2Npos : (0 : ℤ) < (2 : ℤ) ^ N := by positivity
      have : (0 : ℤ) < -((2 : ℤ) ^ N * t) := by linarith
      have ht_neg : t ≤ -1 := by nlinarith
      nlinarith
    have hζpow : ζ ^ (2 ^ N) = 1 := by
      rw [← Complex.exp_nat_mul]
      have h2N : ((2 : ℂ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
      have harg : ((2 ^ N : ℕ) : ℂ) * -(2 * Real.pi * Complex.I * (k.val : ℂ) / ((2 : ℂ) ^ N)) =
          ((- (k.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [h2N]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ (2 ^ N)
    rw [hζpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ1)

private lemma q48 : IsIrreducible πSt := by
  refine ⟨q56, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  let Wt : Submodule ℂ q11 := W.comap (Submodule.mkQ q1)
  have hconst_le : q1 ≤ Wt := by
    intro f hf
    change Submodule.mkQ q1 f ∈ W
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero q1).mpr hf]
    exact W.zero_mem
  have hWt_inv : ∀ (g : GL2) (f : q11), f ∈ Wt → πLoc g f ∈ Wt := by
    intro g f hf
    exact hW g (Submodule.mkQ q1 f) hf
  -- Step 1: Extract a nonconstant function `f0 ∈ Wt`, move two distinct values to `0` and `∞`,
  -- normalize so `f0 (some 0) = 1` and `f0 none = 0`.
  have hex_nonconst : ∃ f ∈ Wt, f ∉ q1 := by
    by_contra h
    push Not at h
    apply hbot
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective q1 v
    exact (Submodule.Quotient.mk_eq_zero q1).mpr (h f hv)
  obtain ⟨f_raw, hf_raw_mem, hf_raw_nc⟩ := hex_nonconst
  have hex_diff : ∃ z1 z2 : Option ℚ_[2], f_raw.1 z1 ≠ f_raw.1 z2 := by
    by_contra h
    push Not at h
    exact hf_raw_nc ⟨f_raw.1 none, fun z => h z none⟩
  obtain ⟨z1, z2, hne⟩ := hex_diff
  have hex_norm : ∃ f ∈ Wt, f.1 (some 0) = 1 ∧ f.1 none = 0 := by
    -- Find `g : GL2` mapping `some 0 ↦ z1` and `none ↦ z2` (so `πLoc g⁻¹ f_raw` evaluates `f_raw` at `g • ·`)
    have hex_g : ∃ g : GL2, q6 g (some 0) = z1 ∧ q6 g none = z2 := by
      cases z1 with
      | none =>
        cases z2 with
        | none => exact absurd rfl hne
        | some y =>
          refine ⟨unipotent 2 y * q31, ?_, ?_⟩
          · rw [q22, q18]; simp [q10]
          · rw [q22, q33, q2]; simp
      | some x =>
        cases z2 with
        | none =>
          refine ⟨unipotent 2 x, ?_, ?_⟩
          · simp [q2]
          · exact q10 x
        | some y =>
          have hxy : y - x ≠ 0 := by
            intro h; apply hne; rw [(sub_eq_zero.mp h).symm]
          refine ⟨unipotent 2 y * q24 (y - x) 1 hxy one_ne_zero * q31 * unipotent 2 (-1), ?_, ?_⟩
          · rw [q22, q22, q22, q2, zero_add,
              q18, if_neg (by norm_num : (-1 : ℚ_[2]) ≠ 0), inv_neg, inv_one,
              q13, div_one, q2]
            congr 1; ring
          · rw [q22, q22, q22, q10, q33,
              q13, q2]
            simp
    obtain ⟨g, hg1, hg2⟩ := hex_g
    let f1 : q11 := πLoc g⁻¹ f_raw
    have hf1_mem : f1 ∈ Wt := hWt_inv g⁻¹ f_raw hf_raw_mem
    have hf1_0 : f1.1 (some 0) = f_raw.1 z1 := by simp [f1, πLoc, hg1]
    have hf1_inf : f1.1 none = f_raw.1 z2 := by simp [f1, πLoc, hg2]
    let d : ℂ := f1.1 (some 0) - f1.1 none
    have hd : d ≠ 0 := sub_ne_zero.mpr (by rw [hf1_0, hf1_inf]; exact hne)
    let f2 : q11 := d⁻¹ • (f1 - q50 (f1.1 none))
    have hf2_mem : f2 ∈ Wt :=
      Wt.smul_mem d⁻¹ (Wt.sub_mem hf1_mem (hconst_le ⟨f1.1 none, fun _ => rfl⟩))
    refine ⟨f2, hf2_mem, ?_, ?_⟩
    · change d⁻¹ * (f1.1 (some 0) - f1.1 none) = 1
      exact inv_mul_cancel₀ hd
    · change d⁻¹ * (f1.1 none - f1.1 none) = 0
      simp
  obtain ⟨f0, hf0_mem, hf0_zero, hf0_none⟩ := hex_norm
  -- Step 2: Finite Fourier projection to get `h(z) = e2(ξ z) * 1_{2^{-R} ℤ_2}(z) ∈ Wt`
  obtain ⟨⟨R, hR⟩, ⟨M, hM⟩⟩ := f0.2
  -- Note: `f0 (some x) = 0` for `‖x‖ ≥ 2^R` (so `f0 (some x) = 0` whenever `‖x‖ > 2^R`)
  have hsupp : ∀ x : ℚ_[2], ¬ ‖x‖ ≤ (2 : ℝ) ^ R → f0.1 (some x) = 0 := fun x hx =>
    (hR x (le_of_lt (not_le.mp hx))).trans hf0_none
  let N : ℕ := R + M
  let u : Fin (2 ^ N) → ℚ_[2] := fun k => (k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(R : ℤ))
  let ξ : Fin (2 ^ N) → ℚ_[2] := fun j => (j.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(M : ℤ))
  let c : Fin (2 ^ N) → ℂ := fun j => ∑ k : Fin (2 ^ N), e2 (-(ξ j * u k)) * f0.1 (some (u k))
  have hsum_c : ∑ j : Fin (2 ^ N), c j = (2 ^ N : ℂ) := by
    calc ∑ j : Fin (2 ^ N), c j
      _ = ∑ k : Fin (2 ^ N), (∑ j : Fin (2 ^ N), e2 (-(ξ j * u k))) * f0.1 (some (u k)) := by
        dsimp [c]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
      _ = ∑ k : Fin (2 ^ N), (if k.val = 0 then (2 ^ N : ℂ) else 0) * f0.1 (some (u k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have harg : ∀ j : Fin (2 ^ N), ξ j * u k = (j.val : ℚ_[2]) * (k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(N : ℤ)) := by
          intro j
          dsimp [ξ, u, N]
          rw [neg_add, zpow_add₀ (by norm_num)]
          ring
        simpa only [harg] using q62 N k
      _ = (2 ^ N : ℂ) := by
        let k0 : Fin (2 ^ N) := ⟨0, by positivity⟩
        rw [Finset.sum_eq_single k0]
        · simp [k0, u, hf0_zero]
        · intro k _ hk
          have : k.val ≠ 0 := fun h => hk (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ k0) h
  have hex_j : ∃ j : Fin (2 ^ N), c j ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ j : Fin (2 ^ N), c j = 0 := Finset.sum_eq_zero fun j _ => h j
    rw [hsum_c] at h0
    exact (pow_ne_zero N (by norm_num : (2 : ℂ) ≠ 0)) h0
  obtain ⟨j0, hj0⟩ := hex_j
  let g_proj : q11 := ∑ k : Fin (2 ^ N), e2 (ξ j0 * u k) • πLoc (unipotent 2 (u k)) f0
  have hg_proj_mem : g_proj ∈ Wt :=
    Wt.sum_mem fun k _ => Wt.smul_mem _ (hWt_inv _ _ hf0_mem)
  let h_char : q11 := (c j0)⁻¹ • g_proj
  have hh_char_mem : h_char ∈ Wt := Wt.smul_mem _ hg_proj_mem
  have hh_char_none : h_char.1 none = 0 := by
    change (c j0)⁻¹ * g_proj.1 none = 0
    dsimp [g_proj]
    rw [q8]
    have hz : ∀ k : Fin (2 ^ N), (e2 (ξ j0 * u k) • πLoc (unipotent 2 (u k)) f0).1 none = 0 := fun k => by
      change e2 (ξ j0 * u k) * f0.1 (q6 (unipotent 2 (u k))⁻¹ none) = 0
      rw [q14, q10, hf0_none, mul_zero]
    rw [Finset.sum_eq_zero (fun k _ => hz k), mul_zero]
  have hh_char_some : ∀ x : ℚ_[2],
      h_char.1 (some x) = if ‖x‖ ≤ (2 : ℝ) ^ R then e2 (ξ j0 * x) else 0 := by
    intro x
    change (c j0)⁻¹ * g_proj.1 (some x) = _
    dsimp [g_proj]
    rw [q8]
    have hgeval : ∀ k : Fin (2 ^ N),
        (e2 (ξ j0 * u k) • πLoc (unipotent 2 (u k)) f0).1 (some x) =
        e2 (ξ j0 * u k) * f0.1 (some (x + -(u k))) := fun k => by
      change e2 (ξ j0 * u k) * f0.1 (q6 (unipotent 2 (u k))⁻¹ (some x)) = _
      rw [q14, q2]
    simp_rw [hgeval]
    by_cases hxR : ‖x‖ ≤ (2 : ℝ) ^ R
    · simp only [hxR, ↓reduceIte]
      have hbij : ∃ e : Fin (2 ^ N) ≃ Fin (2 ^ N),
          ∀ k, ‖(x + -(u k)) - u (e k)‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
        have hfun : ∀ k : Fin (2 ^ N), ∃! l : Fin (2 ^ N),
            ‖(x + -(u k)) - u l‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
          intro k
          have huk : ‖u k‖ ≤ (2 : ℝ) ^ R := by
            dsimp [u]
            rw [norm_mul, q4, neg_neg, zpow_natCast]
            calc ‖(k.val : ℚ_[2])‖ * (2 : ℝ) ^ R ≤ 1 * (2 : ℝ) ^ R :=
                  mul_le_mul_of_nonneg_right (q5 _) (by positivity)
              _ = (2 : ℝ) ^ R := one_mul _
          have hxu : ‖x + -(u k)‖ ≤ (2 : ℝ) ^ R :=
            (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxR (by simpa using huk))
          simpa [u, N] using q19 R M (x + -(u k)) hxu
        let f : Fin (2 ^ N) → Fin (2 ^ N) := fun k => (hfun k).choose
        have hf_spec : ∀ k, ‖(x + -(u k)) - u (f k)‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) := fun k => (hfun k).choose_spec.1
        have hf_inj : Function.Injective f := by
          intro k1 k2 heq
          have h1 := hf_spec k1
          have h2 := hf_spec k2
          rw [heq] at h1
          have hsub : ‖u k1 - u k2‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
            have : u k1 - u k2 = ((x + -(u k2)) - u (f k2)) - ((x + -(u k1)) - u (f k2)) := by ring
            rw [this]
            exact (q7 _ _).trans (max_le h2 h1)
          have h1' : ‖u k1 - u k1‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) := by simp
          have hu1 : ‖u k1‖ ≤ (2 : ℝ) ^ R := by
            dsimp [u]
            rw [norm_mul, q4, neg_neg, zpow_natCast]
            calc ‖(k1.val : ℚ_[2])‖ * (2 : ℝ) ^ R ≤ 1 * (2 : ℝ) ^ R :=
                  mul_le_mul_of_nonneg_right (q5 _) (by positivity)
              _ = (2 : ℝ) ^ R := one_mul _
          obtain ⟨l, -, huniq⟩ := q19 R M (u k1) hu1
          exact (huniq k1 h1').trans (huniq k2 hsub).symm
        exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf_spec⟩
      obtain ⟨e, he⟩ := hbij
      have hterm : ∀ k : Fin (2 ^ N),
          e2 (ξ j0 * u k) * f0.1 (some (x + -(u k))) =
          e2 (ξ j0 * x) * (e2 (-(ξ j0 * u (e k))) * f0.1 (some (u (e k)))) := by
        intro k
        have hfk : f0.1 (some (x + -(u k))) = f0.1 (some (u (e k))) := hM _ _ (he k)
        have hξ_norm : ‖ξ j0‖ ≤ (2 : ℝ) ^ M := by
          dsimp [ξ]
          rw [norm_mul, q4, neg_neg, zpow_natCast]
          calc ‖(j0.val : ℚ_[2])‖ * (2 : ℝ) ^ M ≤ 1 * (2 : ℝ) ^ M :=
                mul_le_mul_of_nonneg_right (q5 _) (by positivity)
            _ = (2 : ℝ) ^ M := one_mul _
        have he2_eq : e2 (ξ j0 * u k) = e2 (ξ j0 * x) * e2 (-(ξ j0 * u (e k))) := by
          have hdiff_le : ‖ξ j0 * ((x + -(u k)) - u (e k))‖ ≤ 1 := by
            rw [norm_mul]
            calc ‖ξ j0‖ * ‖(x + -(u k)) - u (e k)‖
              _ ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ (-(M : ℤ)) :=
                mul_le_mul hξ_norm (he k) (norm_nonneg _) (by positivity)
              _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
          have h1 := q9 hdiff_le
          have hsplit : ξ j0 * u k + ξ j0 * ((x + -(u k)) - u (e k)) = ξ j0 * x + -(ξ j0 * u (e k)) := by ring
          calc e2 (ξ j0 * u k)
            _ = e2 (ξ j0 * u k) * e2 (ξ j0 * ((x + -(u k)) - u (e k))) := by rw [h1, mul_one]
            _ = e2 (ξ j0 * u k + ξ j0 * ((x + -(u k)) - u (e k))) := (q45 _ _).symm
            _ = e2 (ξ j0 * x + -(ξ j0 * u (e k))) := by rw [hsplit]
            _ = e2 (ξ j0 * x) * e2 (-(ξ j0 * u (e k))) := q45 _ _
        rw [hfk, he2_eq, mul_assoc]
      rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum,
        Equiv.sum_comp e (fun l => e2 (-(ξ j0 * u l)) * f0.1 (some (u l)))]
      change (c j0)⁻¹ * (e2 (ξ j0 * x) * c j0) = e2 (ξ j0 * x)
      field_simp [hj0]
    · simp only [hxR, ↓reduceIte]
      have hzero : ∀ k : Fin (2 ^ N), f0.1 (some (x + -(u k))) = 0 := by
        intro k
        apply hsupp
        have huk : ‖u k‖ ≤ (2 : ℝ) ^ R := by
          dsimp [u]
          rw [norm_mul, q4, neg_neg, zpow_natCast]
          calc ‖(k.val : ℚ_[2])‖ * (2 : ℝ) ^ R ≤ 1 * (2 : ℝ) ^ R :=
                mul_le_mul_of_nonneg_right (q5 _) (by positivity)
            _ = (2 : ℝ) ^ R := one_mul _
        have hlt : ‖-(u k)‖ < ‖x‖ := by rw [norm_neg]; exact huk.trans_lt (not_le.mp hxR)
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt), max_eq_left hlt.le]
        exact hxR
      simp [hzero]
  -- Step 3: Deduce `q3 0 0 ∈ Wt`!
  have hind0 : q3 0 0 ∈ Wt := by
    by_cases hξ_small : ‖ξ j0‖ ≤ (2 : ℝ) ^ (-(R : ℤ))
    · -- Then `e2 (ξ j0 * x) = 1` for all `‖x‖ ≤ 2^R`, so `h_char = q3 0 (-R)`!
      have h_eq : h_char = q3 0 (-(R : ℤ)) := by
        ext z
        cases z with
        | none => exact hh_char_none
        | some x =>
          rw [hh_char_some]
          simp only [q3, sub_zero, neg_neg, zpow_natCast]
          by_cases hxR : ‖x‖ ≤ (2 : ℝ) ^ R
          · simp only [hxR, ↓reduceIte]
            apply q9
            rw [norm_mul]
            calc ‖ξ j0‖ * ‖x‖ ≤ (2 : ℝ) ^ (-(R : ℤ)) * (2 : ℝ) ^ R :=
                  mul_le_mul hξ_small hxR (norm_nonneg _) (by positivity)
              _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
          · simp [hxR]
      have hR_mem : q3 0 (-(R : ℤ)) ∈ Wt := h_eq ▸ hh_char_mem
      have h2R : (2 : ℚ_[2]) ^ R ≠ 0 := by norm_num
      have hscale : πLoc (q24 ((2 : ℚ_[2]) ^ R) 1 h2R one_ne_zero) (q3 0 (-(R : ℤ))) = q3 0 0 := by
        ext z
        cases z with
        | none =>
          change (q3 0 (-(R : ℤ))).1 (q6 (q24 ((2 : ℚ_[2]) ^ R) 1 h2R one_ne_zero)⁻¹ none) = 0
          rw [q32, q29]; rfl
        | some x =>
          change (q3 0 (-(R : ℤ))).1 (q6 (q24 ((2 : ℚ_[2]) ^ R) 1 h2R one_ne_zero)⁻¹ (some x)) = _
          rw [q32, q13, inv_one, div_one]
          simp only [q3, sub_zero, neg_neg, zpow_natCast, neg_zero, zpow_zero]
          rw [norm_mul, norm_inv, q12, ← zpow_neg, neg_neg, zpow_natCast]
          have hiff : (2 : ℝ) ^ R * ‖x‖ ≤ (2 : ℝ) ^ R ↔ ‖x‖ ≤ 1 := by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
            constructor
            · intro h; exact le_of_mul_le_mul_left (by simpa [mul_one] using h) hpos
            · intro h; simpa [mul_one] using mul_le_mul_of_nonneg_left h hpos.le
          exact if_congr hiff rfl rfl
      exact hscale ▸ hWt_inv _ _ hR_mem
    · push Not at hξ_small
      have hξ0 : ξ j0 ≠ 0 := by
        intro h; rw [h, norm_zero] at hξ_small; linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(R : ℤ)) by positivity]
      -- Scale `h_char` by `z ↦ (ξ j0)⁻¹ * z` via `πLoc (q24 (ξ j0) 1 hξ0 one_ne_zero)`!
      let h1 : q11 := πLoc (q24 (ξ j0) 1 hξ0 one_ne_zero) h_char
      have hh1_mem : h1 ∈ Wt := hWt_inv _ _ hh_char_mem
      have hξ_norm : ‖ξ j0‖ = (2 : ℝ) ^ (-(ξ j0).valuation) := by
        simpa using Padic.norm_eq_zpow_neg_valuation hξ0
      have hL_pos : 1 ≤ (R : ℤ) - (ξ j0).valuation := by
        rw [hξ_norm] at hξ_small
        have : -(R : ℤ) < -(ξ j0).valuation := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp hξ_small
        omega
      let L : ℕ := ((R : ℤ) - (ξ j0).valuation).toNat
      have hL_eq : (L : ℤ) = (R : ℤ) - (ξ j0).valuation := Int.toNat_of_nonneg (by omega)
      have hL_ge1 : 1 ≤ L := by omega
      have hh1_none : h1.1 none = 0 := by
        change h_char.1 (q6 (q24 (ξ j0) 1 hξ0 one_ne_zero)⁻¹ none) = 0
        rw [q32, q29]; exact hh_char_none
      have hh1_some : ∀ x : ℚ_[2], h1.1 (some x) = if ‖x‖ ≤ (2 : ℝ) ^ L then e2 x else 0 := by
        intro x
        change h_char.1 (q6 (q24 (ξ j0) 1 hξ0 one_ne_zero)⁻¹ (some x)) = _
        rw [q32, q13, inv_one, div_one, hh_char_some]
        have hmul : ξ j0 * ((ξ j0)⁻¹ * x) = x := by field_simp [hξ0]
        rw [hmul]
        have hiff : ‖(ξ j0)⁻¹ * x‖ ≤ (2 : ℝ) ^ R ↔ ‖x‖ ≤ (2 : ℝ) ^ L := by
          rw [norm_mul, norm_inv, hξ_norm, ← zpow_neg, neg_neg]
          constructor
          · intro h
            calc ‖x‖ = (2 : ℝ) ^ (-(ξ j0).valuation) * ((2 : ℝ) ^ (ξ j0).valuation * ‖x‖) := by
                  rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; simp
              _ ≤ (2 : ℝ) ^ (-(ξ j0).valuation) * (2 : ℝ) ^ R :=
                  mul_le_mul_of_nonneg_left h (by positivity)
              _ = (2 : ℝ) ^ L := by
                  rw [← zpow_natCast (2 : ℝ) R, ← zpow_add₀ (by norm_num), ← zpow_natCast (2 : ℝ) L]
                  congr 1; omega
          · intro h
            calc (2 : ℝ) ^ (ξ j0).valuation * ‖x‖
              _ ≤ (2 : ℝ) ^ (ξ j0).valuation * (2 : ℝ) ^ L :=
                  mul_le_mul_of_nonneg_left h (by positivity)
              _ = (2 : ℝ) ^ R := by
                  rw [← zpow_natCast (2 : ℝ) L, ← zpow_add₀ (by norm_num), ← zpow_natCast (2 : ℝ) R]
                  congr 1; omega
        exact if_congr hiff rfl rfl
      -- Invert `h1` and subtract `1`: `h2(z) = h1(1/z) - 1 ∈ Wt`!
      let h2 : q11 := πLoc q31 h1 - q50 1
      have hh2_mem : h2 ∈ Wt := Wt.sub_mem (hWt_inv _ _ hh1_mem) (hconst_le ⟨1, fun _ => rfl⟩)
      have hh2_none : h2.1 none = 0 := by
        change h1.1 (q6 q31⁻¹ none) - 1 = 0
        rw [q38, q33, hh1_some]
        simp [q66]
      have hh2_some_zero : h2.1 (some 0) = -1 := by
        change h1.1 (q6 q31⁻¹ (some 0)) - 1 = -1
        rw [q38, q18]
        simp [hh1_none]
      have hh2_supp : ∀ x : ℚ_[2], ¬ ‖x‖ ≤ (2 : ℝ)⁻¹ → h2.1 (some x) = 0 := by
        intro x hx
        have hx1 : 1 ≤ ‖x‖ := by
          have hx0 : x ≠ 0 := by intro h; simp [h] at hx
          have hnorm : ‖x‖ = (2 : ℝ) ^ (-x.valuation) := by
            simpa using Padic.norm_eq_zpow_neg_valuation hx0
          rw [hnorm] at hx ⊢
          have : x.valuation ≤ 0 := by
            by_contra hc; push Not at hc
            apply hx
            rw [← zpow_neg_one]
            exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          exact one_le_zpow₀ (by norm_num) (by omega)
        have hx0 : x ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1).trans_le hx1)
        change h1.1 (q6 q31⁻¹ (some x)) - 1 = 0
        rw [q38, q18, if_neg hx0, hh1_some]
        have hinv_le1 : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx1
        have hinv_leL : ‖x⁻¹‖ ≤ (2 : ℝ) ^ L := hinv_le1.trans (one_le_pow₀ (by norm_num))
        rw [if_pos hinv_leL, q9 hinv_le1, sub_self]
      have hh2_re_nonpos : ∀ x : ℚ_[2], (h2.1 (some x)).re ≤ 0 := by
        intro x
        change (h1.1 (q6 q31⁻¹ (some x)) - 1).re ≤ 0
        rw [q38, q18]
        by_cases hx0 : x = 0
        · simp [hx0, hh1_none]
        · simp only [hx0, ↓reduceIte, hh1_some]
          split_ifs
          · rw [Complex.sub_re, Complex.one_re]
            have := (Complex.re_le_norm (e2 x⁻¹)).trans_eq (q60 x⁻¹)
            linarith
          · simp
      -- Since `h2 ∈ q11`, pick `M2 ≥ 1` such that `h2` is constant on balls of radius `2^{-M2}`!
      obtain ⟨-, ⟨M2_raw, hM2_raw⟩⟩ := h2.2
      let M2 : ℕ := max M2_raw 1
      have hM2 : ∀ x y : ℚ_[2], ‖x - y‖ ≤ (2 : ℝ) ^ (-(M2 : ℤ)) → h2.1 (some x) = h2.1 (some y) :=
        fun x y hxy => hM2_raw x y (hxy.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
      -- Average `h2` over cosets of `2^{M2} ℤ_2` inside `2 ℤ_2`:
      -- `v_k = 2 * k` for `k : Fin (2 ^ (M2 - 1))`!
      let v : Fin (2 ^ (M2 - 1)) → ℚ_[2] := fun k => 2 * (k.val : ℚ_[2])
      let h3 : q11 := ∑ k : Fin (2 ^ (M2 - 1)), πLoc (unipotent 2 (v k)) h2
      have hh3_mem : h3 ∈ Wt := Wt.sum_mem fun k _ => hWt_inv _ _ hh2_mem
      let C : ℂ := ∑ k : Fin (2 ^ (M2 - 1)), h2.1 (some (v k))
      have hC_ne : C ≠ 0 := by
        intro hC0
        have hre : C.re = 0 := by rw [hC0]; simp
        have hre_le : C.re ≤ -1 := by
          dsimp [C]
          rw [Complex.re_sum]
          let k0 : Fin (2 ^ (M2 - 1)) := ⟨0, by positivity⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
          have h0 : (h2.1 (some (v k0))).re = -1 := by
            simp [k0, v, hh2_some_zero]
          have hrest : ∑ x ∈ Finset.univ.erase k0, (h2.1 (some (v x))).re ≤ 0 :=
            Finset.sum_nonpos fun x _ => hh2_re_nonpos (v x)
          linarith
        linarith
      have hh3_eq : (C⁻¹ • h3) = q3 0 1 := by
        ext z
        cases z with
        | none =>
          change C⁻¹ * h3.1 none = 0
          dsimp [h3]
          rw [q8]
          have hz : ∀ k : Fin (2 ^ (M2 - 1)), (πLoc (unipotent 2 (v k)) h2).1 none = 0 := fun k => by
            change h2.1 (q6 (unipotent 2 (v k))⁻¹ none) = 0
            rw [q14, q10, hh2_none]
          rw [Finset.sum_eq_zero (fun k _ => hz k), mul_zero]
        | some x =>
          change C⁻¹ * h3.1 (some x) =
            if ‖x - 0‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) then 1 else 0
          dsimp [h3]
          rw [q8]
          have h3eval : ∀ k : Fin (2 ^ (M2 - 1)),
              (πLoc (unipotent 2 (v k)) h2).1 (some x) = h2.1 (some (x + -(v k))) := fun k => by
            change h2.1 (q6 (unipotent 2 (v k))⁻¹ (some x)) = _
            rw [q14, q2]
          simp_rw [h3eval]
          simp only [sub_zero, zpow_neg_one]
          by_cases hx : ‖x‖ ≤ (2 : ℝ)⁻¹
          · simp only [hx, ↓reduceIte]
            have hx2 : ‖x / 2‖ ≤ 1 := by
              rw [norm_div, q15, div_inv_eq_mul]
              linarith
            have hbij : ∃ e : Fin (2 ^ (M2 - 1)) ≃ Fin (2 ^ (M2 - 1)),
                ∀ k, ‖(x + -(v k)) - v (e k)‖ ≤ (2 : ℝ) ^ (-(M2 : ℤ)) := by
              have hfun : ∀ k : Fin (2 ^ (M2 - 1)), ∃! l : Fin (2 ^ (M2 - 1)),
                  ‖(x + -(v k)) - v l‖ ≤ (2 : ℝ) ^ (-(M2 : ℤ)) := by
                intro k
                have hxk : ‖(x + -(v k)) / 2‖ ≤ 1 := by
                  have : (x + -(v k)) / 2 = x / 2 - (k.val : ℚ_[2]) := by dsimp [v]; ring
                  rw [this]
                  exact (q7 _ _).trans (max_le hx2 (q5 _))
                obtain ⟨l, hl, huniq⟩ := q16 (M2 - 1) ((x + -(v k)) / 2) hxk
                refine ⟨l, ?_, ?_⟩
                · dsimp only
                  have : (x + -(v k)) - v l = 2 * ((x + -(v k)) / 2 - (l.val : ℚ_[2])) := by dsimp [v]; ring
                  rw [this, norm_mul, q15]
                  calc (2 : ℝ)⁻¹ * ‖(x + -(v k)) / 2 - (l.val : ℚ_[2])‖
                    _ ≤ (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-((M2 - 1 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left hl (by positivity)
                    _ = (2 : ℝ) ^ (-(M2 : ℤ)) := by
                      rw [← zpow_neg_one, ← zpow_add₀ (by norm_num)]; congr 1; omega
                · intro l' hl'
                  apply huniq
                  have : (x + -(v k)) / 2 - (l'.val : ℚ_[2]) = ((x + -(v k)) - v l') / 2 := by dsimp [v]; ring
                  rw [this, norm_div, q15, div_inv_eq_mul]
                  calc ‖(x + -(v k)) - v l'‖ * 2
                    _ ≤ (2 : ℝ) ^ (-(M2 : ℤ)) * 2 := mul_le_mul_of_nonneg_right hl' (by norm_num)
                    _ = (2 : ℝ) ^ (-((M2 - 1 : ℕ) : ℤ)) := by
                      rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
              let f : Fin (2 ^ (M2 - 1)) → Fin (2 ^ (M2 - 1)) := fun k => (hfun k).choose
              have hf_spec : ∀ k : Fin (2 ^ (M2 - 1)),
                  ‖(x + -(v k)) - v (f k)‖ ≤ (2 : ℝ) ^ (-(M2 : ℤ)) := fun k => (hfun k).choose_spec.1
              have hf_inj : Function.Injective f := by
                intro k1 k2 heq
                have h1 := hf_spec k1
                have h2 := hf_spec k2
                rw [heq] at h1
                have hsub : ‖v k1 - v k2‖ ≤ (2 : ℝ) ^ (-(M2 : ℤ)) := by
                  have : v k1 - v k2 = ((x + -(v k2)) - v (f k2)) - ((x + -(v k1)) - v (f k2)) := by ring
                  rw [this]
                  exact (q7 _ _).trans (max_le h2 h1)
                have hsub' : ‖(k1.val : ℚ_[2]) - (k2.val : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-((M2 - 1 : ℕ) : ℤ)) := by
                  have : (k1.val : ℚ_[2]) - (k2.val : ℚ_[2]) = (v k1 - v k2) / 2 := by dsimp [v]; ring
                  rw [this, norm_div, q15, div_inv_eq_mul]
                  calc ‖v k1 - v k2‖ * 2 ≤ (2 : ℝ) ^ (-(M2 : ℤ)) * 2 := mul_le_mul_of_nonneg_right hsub (by norm_num)
                    _ = (2 : ℝ) ^ (-((M2 - 1 : ℕ) : ℤ)) := by
                      rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
                obtain ⟨l, -, huniq⟩ := q16 (M2 - 1) (k1.val : ℚ_[2]) (q5 k1.val)
                exact (huniq k1 (by simp)).trans (huniq k2 hsub').symm
              exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf_spec⟩
            obtain ⟨e, he⟩ := hbij
            have hsum_eq : ∑ k : Fin (2 ^ (M2 - 1)), h2.1 (some (x + -(v k))) = C := by
              calc ∑ k : Fin (2 ^ (M2 - 1)), h2.1 (some (x + -(v k)))
                _ = ∑ k : Fin (2 ^ (M2 - 1)), h2.1 (some (v (e k))) :=
                  Finset.sum_congr rfl fun k _ => hM2 _ _ (he k)
                _ = C := Equiv.sum_comp e (fun l => h2.1 (some (v l)))
            rw [hsum_eq, inv_mul_cancel₀ hC_ne]
          · simp only [hx, ↓reduceIte]
            have hzero : ∀ k : Fin (2 ^ (M2 - 1)), h2.1 (some (x + -(v k))) = 0 := by
              intro k
              apply hh2_supp
              have hvk : ‖-(v k)‖ ≤ (2 : ℝ)⁻¹ := by
                dsimp [v]
                rw [norm_neg, norm_mul, q15]
                calc (2 : ℝ)⁻¹ * ‖(k.val : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ * 1 :=
                      mul_le_mul_of_nonneg_left (q5 _) (by positivity)
                  _ = (2 : ℝ)⁻¹ := mul_one _
              have hlt : ‖-(v k)‖ < ‖x‖ := hvk.trans_lt (not_le.mp hx)
              rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt), max_eq_left hlt.le]
              exact hx
            simp [hzero]
      have hind1 : q3 0 1 ∈ Wt := hh3_eq ▸ Wt.smul_mem C⁻¹ hh3_mem
      have hscale : πLoc (q24 (2 : ℚ_[2])⁻¹ 1 (by norm_num) one_ne_zero) (q3 0 1) = q3 0 0 := by
        ext z
        cases z with
        | none =>
          change (q3 0 1).1 (q6 (q24 (2 : ℚ_[2])⁻¹ 1 (by norm_num) one_ne_zero)⁻¹ none) = 0
          rw [q32, q29]; rfl
        | some x =>
          change (q3 0 1).1 (q6 (q24 (2 : ℚ_[2])⁻¹ 1 (by norm_num) one_ne_zero)⁻¹ (some x)) = _
          rw [q32, q13, inv_inv, inv_one, div_one]
          simp only [q3, sub_zero, zpow_neg_one, neg_zero, zpow_zero]
          rw [norm_mul, q15]
          have hiff : (2 : ℝ)⁻¹ * ‖x‖ ≤ (2 : ℝ)⁻¹ ↔ ‖x‖ ≤ 1 := by
            constructor <;> intro h <;> linarith
          exact if_congr hiff rfl rfl
      exact hscale ▸ hWt_inv _ _ hind1
  -- Step 4: Every ball indicator `q3 a r` lies in `Wt`, hence EVERY `f ∈ q11` lies in `Wt`!
  have hind_any : ∀ (a : ℚ_[2]) (r : ℕ), q3 a (r : ℤ) ∈ Wt := by
    intro a r
    have h2r : (2 : ℚ_[2]) ^ r ≠ 0 := by norm_num
    have hact : πLoc (unipotent 2 a * q24 ((2 : ℚ_[2]) ^ r) 1 h2r one_ne_zero) (q3 0 0) = q3 a (r : ℤ) := by
      ext z
      cases z with
      | none =>
        change (q3 0 0).1 (q6 (unipotent 2 a * q24 ((2 : ℚ_[2]) ^ r) 1 h2r one_ne_zero)⁻¹ none) = 0
        rw [mul_inv_rev, q22, q14, q32, q10, q29]; rfl
      | some x =>
        change (q3 0 0).1 (q6 (unipotent 2 a * q24 ((2 : ℚ_[2]) ^ r) 1 h2r one_ne_zero)⁻¹ (some x)) = _
        rw [mul_inv_rev, q22, q14, q32, q2, q13,
          inv_one, div_one]
        simp only [q3, sub_zero, neg_zero, zpow_zero]
        rw [norm_mul, norm_inv, q12, ← zpow_neg, neg_neg, zpow_natCast]
        have hsub : x + -a = x - a := by ring
        rw [hsub]
        have hiff : (2 : ℝ) ^ r * ‖x - a‖ ≤ 1 ↔ ‖x - a‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
          constructor
          · intro h
            calc ‖x - a‖ = (2 : ℝ) ^ (-(r : ℤ)) * ((2 : ℝ) ^ r * ‖x - a‖) := by
                  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
              _ ≤ (2 : ℝ) ^ (-(r : ℤ)) * 1 := mul_le_mul_of_nonneg_left h (by positivity)
              _ = (2 : ℝ) ^ (-(r : ℤ)) := mul_one _
          · intro h
            calc (2 : ℝ) ^ r * ‖x - a‖ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (-(r : ℤ)) :=
                  mul_le_mul_of_nonneg_left h (by positivity)
              _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
        exact if_congr hiff rfl rfl
    exact hact ▸ hWt_inv _ _ hind0
  rw [eq_top_iff]
  intro v _
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective q1 v
  suffices hf_mem : f ∈ Wt from hf_mem
  obtain ⟨⟨Rf, hRf⟩, ⟨Mf, hMf⟩⟩ := f.2
  let uk : Fin (2 ^ (Rf + Mf)) → ℚ_[2] := fun k => (k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(Rf : ℤ))
  have hf_eq : f = q50 (f.1 none) +
      ∑ k : Fin (2 ^ (Rf + Mf)), (f.1 (some (uk k)) - f.1 none) • q3 (uk k) (Mf : ℤ) := by
    ext z
    cases z with
    | none =>
      change f.1 none = f.1 none + (∑ k : Fin (2 ^ (Rf + Mf)), (f.1 (some (uk k)) - f.1 none) • q3 (uk k) (Mf : ℤ)).1 none
      rw [q8]
      have hz : ∀ k : Fin (2 ^ (Rf + Mf)), ((f.1 (some (uk k)) - f.1 none) • q3 (uk k) (Mf : ℤ)).1 none = 0 :=
        fun k => by simp [q3]
      rw [Finset.sum_eq_zero (fun k _ => hz k), add_zero]
    | some x =>
      change f.1 (some x) = f.1 none +
        (∑ k : Fin (2 ^ (Rf + Mf)), (f.1 (some (uk k)) - f.1 none) • q3 (uk k) (Mf : ℤ)).1 (some x)
      rw [q8]
      have hfeval : ∀ k : Fin (2 ^ (Rf + Mf)),
          ((f.1 (some (uk k)) - f.1 none) • q3 (uk k) (Mf : ℤ)).1 (some x) =
          (f.1 (some (uk k)) - f.1 none) * (if ‖x - uk k‖ ≤ (2 : ℝ) ^ (-(Mf : ℤ)) then 1 else 0) :=
        fun _ => rfl
      simp_rw [hfeval]
      by_cases hxR : ‖x‖ ≤ (2 : ℝ) ^ Rf
      · obtain ⟨k0, hk0, huniq⟩ := q19 Rf Mf x hxR
        rw [Finset.sum_eq_single k0]
        · rw [if_pos hk0, mul_one, hMf x (uk k0) hk0]; ring
        · intro k _ hkne
          have hnot : ¬ ‖x - uk k‖ ≤ (2 : ℝ) ^ (-(Mf : ℤ)) := fun hk => hkne (huniq k hk)
          rw [if_neg hnot, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k0) h
      · have hzero : ∀ k : Fin (2 ^ (Rf + Mf)), ¬ ‖x - uk k‖ ≤ (2 : ℝ) ^ (-(Mf : ℤ)) := by
          intro k hk
          have huk : ‖uk k‖ ≤ (2 : ℝ) ^ Rf := by
            dsimp [uk]
            rw [norm_mul, q4, neg_neg, zpow_natCast]
            calc ‖(k.val : ℚ_[2])‖ * (2 : ℝ) ^ Rf ≤ 1 * (2 : ℝ) ^ Rf :=
                  mul_le_mul_of_nonneg_right (q5 _) (by positivity)
              _ = (2 : ℝ) ^ Rf := one_mul _
          have hlt : ‖uk k‖ < ‖x‖ := huk.trans_lt (not_le.mp hxR)
          have hnorm_sub : ‖x - uk k‖ = ‖x‖ :=
            (q27 (ne_of_gt hlt)).trans (max_eq_left hlt.le)
          rw [hnorm_sub] at hk
          have hle : (2 : ℝ) ^ (-(Mf : ℤ)) ≤ (2 : ℝ) ^ Rf := by
            rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          exact hxR (hk.trans hle)
        have hzero' : ∀ k : Fin (2 ^ (Rf + Mf)),
            (f.1 (some (uk k)) - f.1 none) * (if ‖x - uk k‖ ≤ (2 : ℝ) ^ (-(Mf : ℤ)) then 1 else 0) = 0 :=
          fun k => by rw [if_neg (hzero k), mul_zero]
        rw [Finset.sum_eq_zero (fun k _ => hzero' k), add_zero]
        exact hRf x (le_of_lt (not_le.mp hxR))
  rw [hf_eq]
  exact Wt.add_mem (hconst_le ⟨f.1 none, fun _ => rfl⟩)
    (Wt.sum_mem fun k _ => Wt.smul_mem _ (hind_any (uk k) Mf))

/-! ### Part 7: Explicit integral `I(n)` on `v = [𝟙_{ℤ_2}]` and disproof of `main` -/

private noncomputable def Fn (n : ℕ) : q11 :=
  ⟨fun z => match z with
      | none => 0
      | some x => if ‖x‖ ≤ (2 : ℝ) ^ n then e2 (-x) else 0,
   ⟨⟨n + 1, fun x hx => by
      have hgt : (2 : ℝ) ^ n < ‖x‖ :=
        (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n)).trans_le hx
      simp [not_le.mpr hgt]⟩,
    ⟨0, fun x y hxy => by
      have hxy1 : ‖x - y‖ ≤ 1 := by simpa using hxy
      have hiff : ‖x‖ ≤ (2 : ℝ) ^ n ↔ ‖y‖ ≤ (2 : ℝ) ^ n := by
        have h1n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        constructor
        · intro hx
          have : y = x - (x - y) := by ring
          rw [this]
          exact (q7 _ _).trans (max_le hx (hxy1.trans h1n))
        · intro hy
          have : x = (x - y) + y := by ring
          rw [this]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hxy1.trans h1n) hy)
      have he2 : e2 (-x) = e2 (-y) := by
        have : -x = -(x - y) + (-y) := by ring
        rw [this, q45, q9 (by rw [norm_neg]; exact hxy1), one_mul]
      simp [hiff, he2]⟩⟩⟩

private lemma q37 (n : ℕ) :
    HasUnipotentIntegral e2 πSt (Submodule.mkQ q1 (q3 0 0)) n
      (Submodule.mkQ q1 (Fn n)) := by
  refine ⟨0, fun m _ => ?_⟩
  simp only [Nat.cast_ofNat]
  have hrew : ((2 : ℂ) ^ m)⁻¹ •
      ∑ k : Fin (2 ^ (n + m)),
        e2 (-((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) •
          πSt (unipotent 2 ((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))))
            (Submodule.mkQ q1 (q3 0 0)) =
      Submodule.mkQ q1
        (((2 : ℂ) ^ m)⁻¹ •
          ∑ k : Fin (2 ^ (n + m)),
            e2 (-((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) •
              πLoc (unipotent 2 ((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) (q3 0 0)) := by
    rw [map_smul, map_sum]
    congr 1
  rw [hrew]
  have heq : ((2 : ℂ) ^ m)⁻¹ •
      ∑ k : Fin (2 ^ (n + m)),
        e2 (-((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) •
          πLoc (unipotent 2 ((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) (q3 0 0) = Fn n := by
    ext z
    cases z with
    | none =>
      change ((2 : ℂ) ^ m)⁻¹ * (∑ k : Fin (2 ^ (n + m)),
          e2 (-((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) •
            πLoc (unipotent 2 ((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) (q3 0 0)).1 none = 0
      rw [q8]
      simp [πLoc, q14, q10, q3]
    | some x =>
      change ((2 : ℂ) ^ m)⁻¹ * (∑ k : Fin (2 ^ (n + m)),
          e2 (-((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) •
            πLoc (unipotent 2 ((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) (q3 0 0)).1 (some x) =
        if ‖x‖ ≤ (2 : ℝ) ^ n then e2 (-x) else 0
      rw [q8]
      have hsum_eval : ∀ k : Fin (2 ^ (n + m)),
          (e2 (-((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) •
            πLoc (unipotent 2 ((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) (q3 0 0)).1 (some x) =
          e2 (-((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) *
            (if ‖x + -((k.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))‖ ≤ 1 then (1 : ℂ) else 0) := by
        intro k
        change e2 _ * (q3 0 0).1 (q6 (unipotent 2 _)⁻¹ (some x)) = _
        simp [q14, q2, q3]
      simp_rw [hsum_eval]
      -- Reindex `k : Fin (2 ^ (n + m))` as `(q, r) : Fin (2 ^ n) × Fin (2 ^ m)` via `k = r * 2^n + q`!
      let e : Fin (2 ^ n) × Fin (2 ^ m) ≃ Fin (2 ^ (n + m)) :=
        { toFun := fun qr => ⟨qr.2.val * 2 ^ n + qr.1.val, by
            have h1 := qr.1.isLt
            have h2 := qr.2.isLt
            rw [pow_add]
            nlinarith⟩
          invFun := fun k => (⟨k.val % 2 ^ n, Nat.mod_lt _ (by positivity)⟩,
            ⟨k.val / 2 ^ n, (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm, ← pow_add]; exact k.isLt)⟩)
          left_inv := fun ⟨q, r⟩ => by
            ext
            · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.isLt]
            · change (r.val * 2 ^ n + q.val) / 2 ^ n = r.val
              rw [mul_comm r.val, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt q.isLt, add_zero]
          right_inv := fun k => by
            ext
            simpa [mul_comm] using Nat.div_add_mod k.val (2 ^ n) }
      rw [← Equiv.sum_comp e]
      have hterm : ∀ qr : Fin (2 ^ n) × Fin (2 ^ m),
          e2 (-(((e qr).val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) *
            (if ‖x + -(((e qr).val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))‖ ≤ 1 then (1 : ℂ) else 0) =
          e2 (-((qr.1.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) *
            (if ‖x - (qr.1.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))‖ ≤ 1 then (1 : ℂ) else 0) := by
        intro ⟨q, r⟩
        have hsplit : ((e (q, r)).val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)) =
            (r.val : ℚ_[2]) + (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)) := by
          dsimp [e]
          push_cast
          rw [add_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
          simp
        rw [hsplit]
        have hr1 : ‖(r.val : ℚ_[2])‖ ≤ 1 := q5 r.val
        have he2_eq : e2 (-((r.val : ℚ_[2]) + (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) =
            e2 (-((q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) := by
          rw [neg_add, q45, q9 (by simpa using hr1), one_mul]
        have hiff : ‖x + -((r.val : ℚ_[2]) + (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))‖ ≤ 1 ↔
            ‖x - (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))‖ ≤ 1 := by
          have heq1 : x + -((r.val : ℚ_[2]) + (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))) =
              (x - (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))) - (r.val : ℚ_[2]) := by ring
          rw [heq1]
          constructor
          · intro h
            have : x - (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)) =
                ((x - (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))) - (r.val : ℚ_[2])) + (r.val : ℚ_[2]) := by ring
            rw [this]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h hr1)
          · intro h
            exact (q7 _ _).trans (max_le h hr1)
        rw [he2_eq, if_congr hiff rfl rfl]
      rw [Finset.sum_congr rfl (fun qr _ => hterm qr), Fintype.sum_prod_type]
      have hinner : ∀ q : Fin (2 ^ n),
          ∑ _r : Fin (2 ^ m),
            e2 (-((q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) *
              (if ‖x - (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))‖ ≤ 1 then (1 : ℂ) else 0) =
          ((2 : ℂ) ^ m) *
            (e2 (-((q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) *
              (if ‖x - (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))‖ ≤ 1 then (1 : ℂ) else 0)) := by
        intro q
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_cast
      rw [Finset.sum_congr rfl (fun q _ => hinner q), ← Finset.mul_sum, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0)), one_mul]
      by_cases hxn : ‖x‖ ≤ (2 : ℝ) ^ n
      · simp only [hxn, ↓reduceIte]
        obtain ⟨q0, hq0, huniq⟩ := q19 n 0 x hxn
        simp only [Nat.cast_zero, neg_zero, zpow_zero] at hq0 huniq
        let q0' : Fin (2 ^ n) := ⟨q0.val, by simpa using q0.isLt⟩
        rw [Finset.sum_eq_single q0']
        · rw [if_pos hq0, mul_one]
          have : -x = -(x - (q0'.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))) +
              -((q0'.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))) := by ring
          have he1 : e2 (-(x - (q0'.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ)))) = 1 :=
            q9 (by rw [norm_neg]; exact hq0)
          rw [this, q45, he1, one_mul]
        · intro q _ hqne
          have hnot : ¬ ‖x - (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))‖ ≤ 1 := by
            intro h
            have hqeq : (⟨q.val, by simpa using q.isLt⟩ : Fin (2 ^ (n + 0))) = q0 := huniq _ h
            exact hqne (Fin.ext (congrArg Fin.val hqeq))
          rw [if_neg hnot, mul_zero]
        · intro h; exact absurd (Finset.mem_univ q0') h
      · simp only [hxn, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ => ?_
        have hq_norm : ‖(q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))‖ ≤ (2 : ℝ) ^ n := by
          rw [norm_mul, q4, neg_neg, zpow_natCast]
          calc ‖(q.val : ℚ_[2])‖ * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
                mul_le_mul_of_nonneg_right (q5 _) (by positivity)
            _ = (2 : ℝ) ^ n := one_mul _
        have hlt : ‖(q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))‖ < ‖x‖ :=
          hq_norm.trans_lt (not_le.mp hxn)
        have hgt1 : 1 < ‖x - (q.val : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(n : ℤ))‖ := by
          rw [q27 (ne_of_gt hlt), max_eq_left hlt.le]
          exact (one_le_pow₀ (by norm_num)).trans_lt (not_le.mp hxn)
        rw [if_neg (not_le.mpr hgt1), mul_zero]
  exact congrArg (Submodule.mkQ q1) heq

private lemma q65 (n : ℕ) :
    Submodule.mkQ q1 (Fn n) ≠ Submodule.mkQ q1 (Fn (n + 1)) := by
  intro heq
  have hmem : Fn (n + 1) - Fn n ∈ q1 :=
    (Submodule.Quotient.eq q1).mp heq.symm
  obtain ⟨c, hc⟩ := hmem
  have hc0 : c = 0 := by
    have hnone := hc none
    simpa [Fn] using hnone.symm
  let x0 : ℚ_[2] := (2 : ℚ_[2]) ^ (-((n + 1 : ℕ) : ℤ))
  have hx0_norm : ‖x0‖ = (2 : ℝ) ^ (n + 1) := by
    dsimp [x0]
    rw [q4, neg_neg, ← Nat.cast_succ, zpow_natCast]
  have hpt := hc (some x0)
  rw [hc0] at hpt
  change (Fn (n + 1)).1 (some x0) - (Fn n).1 (some x0) = 0 at hpt
  have hlt : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n)
  simp only [Fn, hx0_norm, le_refl, ↓reduceIte, not_le.mpr hlt, sub_zero] at hpt
  have hnorm1 : ‖e2 (-x0)‖ = 1 := q60 (-x0)
  rw [hpt, norm_zero] at hnorm1
  exact zero_ne_one hnorm1

end Mo286022Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286022.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  specialize hmain 2 Mo286022Proof.e2
    Mo286022Proof.q58
    Mo286022Proof.q45
    Mo286022Proof.q60
    Mo286022Proof.q52
    Mo286022Proof.St
    Mo286022Proof.πSt
    Mo286022Proof.q51
    Mo286022Proof.q48
    Mo286022Proof.q36
    (Submodule.mkQ Mo286022Proof.q1 (Mo286022Proof.q3 0 0))
    (fun n => Submodule.mkQ Mo286022Proof.q1 (Mo286022Proof.Fn n))
    (fun n _ => Mo286022Proof.q37 n)
  obtain ⟨N, -, hstab⟩ := hmain
  exact Mo286022Proof.q65 (N + 1) (hstab (N + 1) (Nat.lt_succ_self N))
