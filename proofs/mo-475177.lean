import OMAStatements.S_mo_475177

open OMA.S_mo_475177 PowerSeries
namespace OMA

lemma finiteUnit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
lemma finiteHilb : ∀ a x y z : ZMod 8, a.val % 2 = 1 →
    (x = 1 ∨ y = 1 ∨ z = 1) → z^2 = a*x^2+2*y^2 → a = 1 ∨ a = 7 := by decide
lemma finiteExp : ∀ a : ZMod 16, a.val % 2 = 1 →
    a^2 - 1 = 8 * (((a.val % 8 / 4 : ℕ) : ZMod 16) - ((a.val % 4 / 2 : ℕ) : ZMod 16)) := by decide
lemma finiteBits : ∀ a : ZMod 8, a.val % 2 = 1 →
    (((a.val / 4 : ℕ) : ZMod 2) - ((a.val % 4 / 2 : ℕ) : ZMod 2) = 0 ↔ a = 1 ∨ a = 7) := by decide
lemma sevenAdd : (7 : ZMod 8) + 2 = 1 := by decide
lemma negTwo : ∀ a : ZMod 2, -a = a := by decide

lemma mapExpand {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : PowerSeries R) :
    PowerSeries.map f (expand 2 (by decide) g) = expand 2 (by decide) (PowerSeries.map f g) := by
  ext n
  by_cases h : 2 ∣ n <;> simp [coeff_expand, h]

lemma modExpand (g : PowerSeries (ZMod 2)) : g^2 = expand 2 (by decide) g := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
    apply RingHom.ext
    exact (by decide : ∀ x : ZMod 2, x^2 = x)
  have h := (MvPowerSeries.map_frobenius_expand 2 (by decide) (f := g)).symm
  rw [hf, MvPowerSeries.map_id] at h
  exact h

lemma mulTwo {R : Type*} [CommSemiring R] (a b : PowerSeries R) :
    coeff 2 (a*b) = constantCoeff a * coeff 2 b + coeff 1 a * coeff 1 b + coeff 2 a * constantCoeff b := by
  rw [coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff, add_assoc]

lemma hasZero {R : Type*} [CommRing R] (q : PowerSeries R) (h : constantCoeff q = 0) : HasSubst q := by
  refine ⟨1, ?_⟩
  rw [pow_one]
  exact h

lemma substCoeff {R : Type*} [CommRing R] (q f : PowerSeries R) (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (subst q f) = ∑ j ∈ Finset.range (n+1), coeff j f * coeff n (q^j) := by
  rw [coeff_subst' (hasZero q hq), finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
  · simp [smul_eq_mul]
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! hk
    have hdiv : q = (PowerSeries.mk fun p => coeff (p+1) q) * X := by
      simpa [hq] using sub_const_eq_shift_mul_X q
    have hz : coeff n (q^j) = 0 := by
      rw [hdiv, mul_pow, coeff_mul_X_pow', if_neg (by omega)]
    exact hj (by simp [hz])

variable [Fact (Nat.Prime 2)]
noncomputable abbrev inc : PadicInt 2 →+* Padic 2 := PadicInt.Coe.ringHom
noncomputable abbrev red (n : ℕ) : PadicInt 2 →+* ZMod (2 ^ n) := PadicInt.toZModPow n

lemma modDvd (n : ℕ) (x : PadicInt 2) : red n x = 0 ↔ (2 : PadicInt 2)^n ∣ x := by
  change x ∈ RingHom.ker (red n) ↔ _
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rfl

lemma modOne (x : PadicInt 2) : red 1 x = PadicInt.toZMod x := by
  have h (y : PadicInt 2) : red 1 y = 0 ↔ PadicInt.toZMod y = 0 := by
    rw [modDvd]
    simp only [pow_one]
    change (((2 : ℕ) : PadicInt 2) ∣ y) ↔ _
    rw [← PadicInt.zmodRepr_eq_zero_iff_dvd]
    simpa only [PadicInt.val_toZMod_eq_zmodRepr] using (ZMod.val_eq_zero (a := PadicInt.toZMod y))
  have hv : ((PadicInt.toZMod x).val : ZMod 2) = PadicInt.toZMod x := ZMod.natCast_zmod_val _
  have hu : red 1 (x - (PadicInt.toZMod x).val) = 0 := by
    apply (h _).mpr
    rw [map_sub, map_natCast, hv, sub_self]
  rwa [map_sub, map_natCast, hv, sub_eq_zero] at hu

lemma modUnit (u : (PadicInt 2)ˣ) : red 1 u.val = 1 :=
  finiteUnit _ (u.map (red 1).toMonoidHom).ne_zero

lemma modCompat (n m : ℕ) (h : m ≤ n) (x : PadicInt 2) : (red m x).val = (red n x).val % 2^m := by
  have h' := PadicInt.cast_toZModPow m n h x
  have hm : NeZero (2 ^ m : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  have hn : NeZero (2 ^ n : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  rw [← h', ZMod.cast_eq_val, ZMod.val_natCast]

noncomputable def bit (x : PadicInt 2) (n : ℕ) : ℕ := (red (n+1) x).val / 2^n

lemma bitOdd (u : (PadicInt 2)ˣ) (n : ℕ) (hn : 1 ≤ n) : (red n u.val).val % 2 = 1 := by
  have h := modCompat n 1 hn u.val
  rw [modUnit] at h
  exact h.symm

lemma bitLt (x : PadicInt 2) (n : ℕ) : bit x n < 2 := by
  have h : NeZero (2^(n+1) : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by simpa only [pow_succ, Nat.mul_comm] using ZMod.val_lt (red (n+1) x))

lemma divideDiff (g : PowerSeries (PadicInt 2)) : ∃ q : PowerSeries (PadicInt 2),
    g^2 - expand 2 (by decide) g = C 2 * q := by
  have hm : PowerSeries.map (red 1) (g^2 - expand 2 (by decide) g) = 0 := by
    rw [map_sub, map_pow, mapExpand, modExpand, sub_self]
  have hd (n : ℕ) : (2 : PadicInt 2) ∣ coeff n (g^2 - expand 2 (by decide) g) := by
    have hn := congrArg (coeff n) hm
    simp only [coeff_map, map_zero] at hn
    simpa only [pow_one] using (modDvd 1 _).mp hn
  choose a ha using hd
  refine ⟨PowerSeries.mk a, ?_⟩
  ext n
  simpa [coeff_C_mul] using ha n

lemma constructQ (u : (PadicInt 2)ˣ) :
    ∃ q : PowerSeries (PadicInt 2), constantCoeff q = 0 ∧ coeff 1 q = bit u.val 1 ∧ coeff 2 q = bit u.val 2 ∧
      1 + C 2 * PowerSeries.map inc q = digitSeries u.val ^ 2 * ((expand 2 (by decide)) (digitSeries u.val))⁻¹ := by
  let f : PowerSeries (PadicInt 2) := PowerSeries.mk fun n => (bit u.val n : PadicInt 2)
  let d := expand 2 (by decide) f
  have hf (n : ℕ) : coeff n f = bit u.val n := coeff_mk _ _
  have hf0 : constantCoeff f = 1 := by
    rw [← coeff_zero_eq_constantCoeff, hf]
    have h : bit u.val 0 = 1 := by
      unfold bit
      rw [show 0+1=1 from rfl, modUnit]
      simp only [pow_zero, Nat.div_one, ZMod.val_one]
      done
    rw [h, Nat.cast_one]
  have hd0 : constantCoeff d = 1 := by simp [d, hf0]
  have hd1 : coeff 1 d = 0 := coeff_expand_of_not_dvd 2 (by decide) f (by decide)
  have hd2 : coeff 2 d = coeff 1 f := coeff_expand_mul 2 (by decide) f 1
  obtain ⟨a, ha⟩ := divideDiff f
  change f^2 - d = C 2 * a at ha
  let q := a * invOfUnit d 1
  have hdi : invOfUnit d 1 * d = 1 := invOfUnit_mul d 1 (by simpa using hd0)
  have hq : (1 + C 2 * q) * d = f^2 := by
    calc
      _ = d + (C 2 * a) * (invOfUnit d 1 * d) := by dsimp [q]; ring
      _ = _ := by rw [hdi, mul_one, ← ha]; ring
  have hfmap : PowerSeries.map inc f = digitSeries u.val := by
    ext n
    rw [coeff_map, hf, map_natCast, digitSeries, coeff_mk]
    rfl
  have hqmap := congrArg (PowerSeries.map inc) hq
  simp only [map_mul, map_add, map_one, map_pow, map_ofNat, d, mapExpand, hfmap] at hqmap
  have hc : constantCoeff ((expand 2 (by decide)) (digitSeries u.val)) = 1 := by
    rw [← hfmap, ← mapExpand, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hd0, map_one]
  have hn : (2 : PadicInt 2) ≠ 0 := by norm_num
  have hq0 : constantCoeff q = 0 := by
    have h := congrArg (constantCoeff (R := PadicInt 2)) hq
    simp only [map_mul, map_add, map_one, map_pow, hd0, hf0, constantCoeff_C, mul_one, one_pow] at h
    apply mul_left_cancel₀ hn
    linear_combination h
  have hq1 : coeff 1 q = coeff 1 f := by
    have h := congrArg (coeff 1) hq
    simpa [coeff_one_mul, coeff_one_pow, hd0, hd1, hf0, coeff_C_mul, map_add] using h
  have hq2 : coeff 2 q = coeff 2 f := by
    have hbit : coeff 1 f * coeff 1 f = coeff 1 f := by
      rw [hf]
      have hb := bitLt u.val 1
      interval_cases bit u.val 1 <;> simp
    have h := congrArg (coeff 2) hq
    simp [pow_two, mulTwo, hd0, hd1, hd2, hf0, coeff_C_mul, map_add, hbit, hq0] at h
    apply mul_left_cancel₀ hn
    linear_combination h
  exact ⟨q, hq0, hq1.trans (hf 1), hq2.trans (hf 2), (eq_mul_inv_iff_mul_eq (by simp [hc])).mpr hqmap⟩

lemma smallNorm (n : ℕ) (hn : n ≠ 0) : ‖((2 : Padic 2) ^ (n-1)) / (n : Padic 2)‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn))]
  by_contra! h
  have hnorm : ‖(2 : Padic 2) ^ (n-1)‖ = (2 : ℝ) ^ (-(↑(n-1 : ℕ) : ℤ)) := Padic.norm_p_pow _
  rw [hnorm] at h
  have hh : ‖(n : PadicInt 2)‖ < (2 : ℝ) ^ (-(↑n : ℤ) + 1) := by
    have hi : -(↑(n-1 : ℕ) : ℤ) = -(↑n : ℤ) + 1 := by omega
    rw [hi] at h
    simpa only [← PadicInt.padic_norm_e_of_padicInt, PadicInt.coe_natCast] using h
  have hh' := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one (n : PadicInt 2) (-(n : ℤ))).2 hh
  have hd : (2^n : ℕ) ∣ n := by
    have hh'' : ‖((n : ℤ) : PadicInt 2)‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) := by exact_mod_cast hh'
    exact_mod_cast (PadicInt.norm_int_le_pow_iff_dvd.mp hh'')
  exact (not_le_of_gt (Nat.lt_two_pow_self (n := n))) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)

noncomputable def alpha (n : ℕ) : Padic 2 := coeff n (PowerSeries.log (Padic 2)) * (2 : Padic 2)^n / 2
noncomputable def alphaInt (n : ℕ) : PadicInt 2 := ⟨alpha n, by
  by_cases hn : n = 0
  · subst n
    simp [alpha]
  rw [alpha, coeff_log, if_neg hn]
  push_cast
  have he : ((2 : Padic 2)^n) = 2^(n-1) * 2 := by
    conv_lhs => rw [show n = n-1+1 by omega, pow_succ]
  rw [he]
  calc
    _ = ‖(-1 : Padic 2)^(n+1) * ((2 : Padic 2)^(n-1) / n)‖ := by congr 1; ring
    _ ≤ 1 := by simpa [norm_mul, norm_pow] using smallNorm n hn⟩
noncomputable def logCore : PowerSeries (PadicInt 2) := PowerSeries.mk alphaInt

lemma coreCoeff (n : ℕ) : inc (coeff n logCore) = alpha n := by rw [logCore, coeff_mk]; rfl

lemma logLift (q : PowerSeries (PadicInt 2)) (hq : constantCoeff q = 0) :
    PowerSeries.map inc (subst q logCore) =
      C ((2 : Padic 2)⁻¹) * logOf (1 + C 2 * PowerSeries.map inc q) := by
  have hx : constantCoeff (PowerSeries.map inc q) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hq, map_zero]
  have hy : constantCoeff (C (2 : Padic 2) * PowerSeries.map inc q) = 0 := by simp [hx]
  have hm : PowerSeries.map inc (subst q logCore) = subst (PowerSeries.map inc q) (PowerSeries.map inc logCore) :=
    PowerSeries.map_subst (hasZero q hq) _
  rw [hm, logOf_eq, add_sub_cancel_left]
  ext n
  rw [coeff_C_mul, substCoeff _ _ hx, substCoeff _ _ hy, Finset.mul_sum]
  simp only [coeff_map, coreCoeff, mul_pow, ← (C : Padic 2 →+* _).map_pow, coeff_C_mul]
  apply Finset.sum_congr rfl
  intro k _
  unfold alpha
  ring

lemma coreLow : coeff 0 logCore = 0 ∧ coeff 1 logCore = 1 ∧ coeff 2 logCore = -1 := by
  have hj : Function.Injective (inc : PadicInt 2 → Padic 2) := Subtype.val_injective
  refine ⟨hj ?_, hj ?_, hj ?_⟩ <;> rw [coreCoeff] <;>
    norm_num [alpha, coeff_log, map_neg]

lemma digitLog (u : (PadicInt 2)ˣ) : ∃ g : PowerSeries (PadicInt 2),
    PowerSeries.map inc g = artinHasseLog (digitSeries u.val) ∧ constantCoeff g = 0 ∧
      coeff 2 g = (bit u.val 2 : PadicInt 2) - bit u.val 1 := by
  obtain ⟨q, hq, h1, h2, ha⟩ := constructQ u
  obtain ⟨ha0, ha1, ha2⟩ := coreLow
  refine ⟨subst q logCore, ?_, ?_, ?_⟩
  · rw [logLift q hq, ha]
    rfl
  · rw [← coeff_zero_eq_constantCoeff, substCoeff _ _ hq]
    simp [ha0]
  · rw [substCoeff _ _ hq]
    simp [Finset.sum_range_succ, ha0, ha1, ha2, mulTwo, pow_two, hq, h2]
    rw [h1]
    have hb := bitLt u.val 1
    interval_cases bit u.val 1 <;> simp [sub_eq_add_neg]

lemma integralSum (g : PowerSeries (PadicInt 2)) (h0 : constantCoeff g = 0) :
    ∃ r : PadicInt 2, IsReciprocityResidue (PowerSeries.map inc g) r ∧
      red 1 r = -red 1 (coeff 2 g) := by
  let t (j : ℕ) := -(2 : PadicInt 2)^j * coeff (j+3) g
  have hn : ‖(2 : PadicInt 2)‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p
  have hs : Summable t := by
    apply Summable.of_norm_bounded (g := fun j : ℕ => ((2 : ℝ)⁻¹)^j)
    · apply summable_geometric_of_lt_one <;> norm_num
    · intro j
      simp only [t, norm_mul, norm_pow, norm_neg, hn]
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  let s := ∑' j, t j
  have hc : Continuous (inc : PadicInt 2 → Padic 2) := continuous_subtype_val
  have ht : HasSum (fun j => inc (t j)) (inc s) := hs.hasSum.map inc.toAddMonoidHom hc
  have ht' := ht.mul_left (2 : Padic 2)
  let r := -coeff 2 g + 2*s
  refine ⟨r, ?_, ?_⟩
  · let a (n : ℕ) := rhoCoeff (-(n : ℤ)) * coeff n (PowerSeries.map inc g)
    have htail (j : ℕ) : a (j+3) = 2 * inc (t j) := by
      have hi : -(↑(j+3) : ℤ) ≠ 0 := by omega
      have hj : -(↑(j+3) : ℤ) ≤ -2 := by omega
      have hk : (-(-(↑(j+3) : ℤ)) - 2).toNat = j+1 := by omega
      simp only [a, rhoCoeff, hi, hj, if_false, if_true, hk, coeff_map, t, map_mul, map_neg, map_pow, map_ofNat]
      rw [pow_succ]
      ring
    change HasSum a (inc r)
    have h0' : a 0 = 0 := by simp [a, rhoCoeff, coeff_zero_eq_constantCoeff, h0]
    have h1' : a 1 = 0 := by simp [a, rhoCoeff]
    have h2' : a 2 = -(inc (coeff 2 g)) := by simp [a, rhoCoeff]
    have hh : HasSum (fun j => a (j+3)) (2 * inc s) := by simpa only [htail] using ht'
    have he : 2 * inc s + ∑ i ∈ Finset.range 3, a i = inc r := by
      simp only [r, Finset.sum_range_succ, Finset.sum_range_zero, h0', h1', h2', add_zero, zero_add,
        map_add, map_neg, map_mul, map_ofNat]
      exact add_comm _ _
    rw [← he]
    exact (hasSum_nat_add_iff 3).1 hh
  · have hz : red 1 2 = 0 := (modDvd 1 _).mpr (by simp)
    simp [r, hz]

lemma exponentMod (u : (PadicInt 2)ˣ) : ∃ e : PadicInt 2,
    (e : Padic 2) = ((u.val : Padic 2)^2-1)/8 ∧
    red 1 e = red 1 ((bit u.val 2 : PadicInt 2) - bit u.val 1) := by
  let b : PadicInt 2 := (bit u.val 2 : PadicInt 2) - bit u.val 1
  have hm : red 4 (u.val^2 - 1 - 8*b) = 0 := by
    simp only [map_sub, map_mul, map_pow, map_one, b, bit, map_natCast, map_ofNat]
    rw [modCompat 4 3 (by decide), modCompat 4 2 (by decide)]
    have hh := finiteExp (red 4 u.val) (bitOdd u 4 (by decide))
    rw [hh]
    exact sub_self _
  obtain ⟨v, hv⟩ := (modDvd 4 _).mp hm
  refine ⟨b+2*v, ?_, ?_⟩
  · have h := congrArg inc hv
    simp only [map_sub, map_one, map_mul, map_pow, map_ofNat] at h
    change inc (b+2*v) = (inc u.val ^ 2-1)/8
    rw [map_add, map_mul, map_ofNat, eq_div_iff (by norm_num)]
    linear_combination -h
  · have hz : red 1 2 = 0 := (modDvd 1 _).mpr (by simp)
    change red 1 (b+2*v) = red 1 b
    simp [hz]

lemma modSquare (a : PadicInt 2) (ha : red 3 a = 1) : ∃ z : PadicInt 2, z^2 = a := by
  let F : Polynomial (PadicInt 2) := Polynomial.X^2 - Polynomial.C a
  have he (b : PadicInt 2) : Polynomial.aeval b F = b^2 - a := by simp [F]
  have hd : Polynomial.aeval (1 : PadicInt 2) F.derivative = 2 := by
    simp [F, Polynomial.derivative_pow]
  have h : ‖Polynomial.aeval (1 : PadicInt 2) F‖ < ‖Polynomial.aeval (1 : PadicInt 2) F.derivative‖^2 := by
    rw [he, hd]
    have hm : red 3 (1-a) = 0 := by simp [ha]
    have hh := (modDvd _ _).mp hm
    have hb := (PadicInt.norm_le_pow_iff_mem_span_pow (1-a) 3).mpr
      (Ideal.mem_span_singleton.mpr hh)
    have hn : ‖(2 : PadicInt 2)‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p
    rw [hn]
    norm_num at hb ⊢
    linarith
  obtain ⟨z, hz, _⟩ := hensels_lemma h
  exact ⟨z, sub_eq_zero.mp (he z ▸ hz)⟩

lemma existsScale (x y z : Padic 2) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ t : Padic 2, t ≠ 0 ∧ ‖x‖ ≤ ‖t‖ ∧ ‖y‖ ≤ ‖t‖ ∧ ‖z‖ ≤ ‖t‖ ∧ (x = t ∨ y = t ∨ z = t) := by
  have hz (t : Padic 2) (hx : ‖x‖ ≤ ‖t‖) (hy : ‖y‖ ≤ ‖t‖) (hz : ‖z‖ ≤ ‖t‖) : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero, norm_le_zero_iff] at hx hy hz
    simp [hx,hy,hz] at h
  rcases le_total ‖x‖ ‖y‖ with hxy|hyx <;> rcases le_total (max ‖x‖ ‖y‖) ‖z‖ with hxyz|hzxy
  · rw [max_eq_right hxy] at hxyz
    exact ⟨z, hz z (hxy.trans hxyz) hxyz le_rfl, hxy.trans hxyz, hxyz, le_rfl, Or.inr (Or.inr rfl)⟩
  · rw [max_eq_right hxy] at hzxy
    exact ⟨y, hz y hxy le_rfl hzxy, hxy, le_rfl, hzxy, Or.inr (Or.inl rfl)⟩
  · rw [max_eq_left hyx] at hxyz
    exact ⟨z, hz z hxyz (hyx.trans hxyz) le_rfl, hxyz, hyx.trans hxyz, le_rfl, Or.inr (Or.inr rfl)⟩
  · rw [max_eq_left hyx] at hzxy
    exact ⟨x, hz x le_rfl hyx hzxy, le_rfl, hyx, hzxy, Or.inl rfl⟩

lemma hilbIff (u : (PadicInt 2)ˣ) :
    (∃ x y z : Padic 2, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z^2 = (u.val : Padic 2)*x^2+2*y^2) ↔
      red 3 u.val = 1 ∨ red 3 u.val = 7 := by
  constructor
  · rintro ⟨x,y,z,hn,he⟩
    obtain ⟨t, ht, hx, hy, hz, hor⟩ := existsScale x y z hn
    let sc (v : Padic 2) (hv : ‖v‖ ≤ ‖t‖) : PadicInt 2 :=
      ⟨v/t, by rwa [norm_div, div_le_one (norm_pos_iff.mpr ht)]⟩
    have hone : sc x hx = 1 ∨ sc y hy = 1 ∨ sc z hz = 1 := by
      have h (a : Padic 2) (ha : ‖a‖ ≤ ‖t‖) (hh : a = t) : sc a ha = 1 := by
        apply Subtype.ext
        change a/t = 1
        rw [hh, div_self ht]
      exact hor.imp (h x hx) (Or.imp (h y hy) (h z hz))
    have hs : sc z hz ^ 2 = u.val * sc x hx ^ 2 + 2 * sc y hy ^ 2 := by
      apply Subtype.ext
      change (z/t)^2 = (u.val : Padic 2)*(x/t)^2+2*(y/t)^2
      simp only [div_pow]
      field_simp
      exact he
    have hr := congrArg (red 3) hs
    simp only [map_add, map_mul, map_pow, map_ofNat] at hr
    apply finiteHilb (red 3 u.val) (red 3 (sc x hx)) (red 3 (sc y hy)) (red 3 (sc z hz)) (bitOdd u 3 (by decide)) _ hr
    exact hone.imp (fun h => by rw [h, map_one]) (Or.imp (fun h => by rw [h, map_one]) (fun h => by rw [h, map_one]))
  · rintro (h|h)
    · obtain ⟨z,hz⟩ := modSquare _ h
      refine ⟨1,0,inc z,Or.inl one_ne_zero,?_⟩
      change inc z ^ 2 = inc u.val * 1^2 + 2*0^2
      simpa only [map_pow, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, mul_one, add_zero] using congrArg inc hz
    · have hh : red 3 (u.val+2) = 1 := by rw [map_add,h,map_ofNat]; exact sevenAdd
      obtain ⟨z,hz⟩ := modSquare _ hh
      refine ⟨1,1,inc z,Or.inl one_ne_zero,?_⟩
      change inc z ^ 2 = inc u.val * 1^2 + 2*1^2
      simpa only [map_pow, map_add, map_ofNat, one_pow, mul_one] using congrArg inc hz

lemma bitCriterion (u : (PadicInt 2)ˣ) :
    red 1 ((bit u.val 2 : PadicInt 2) - bit u.val 1) = 0 ↔ red 3 u.val = 1 ∨ red 3 u.val = 7 := by
  simp only [map_sub, map_natCast, bit]
  rw [modCompat 3 2 (by decide)]
  exact finiteBits _ (bitOdd u 3 (by decide))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_475177.main := by
  intro hp u
  classical
  obtain ⟨g, hg, hg0, hg2⟩ := OMA.digitLog u
  obtain ⟨r, hr, hr2⟩ := OMA.integralSum g hg0
  obtain ⟨e, he, he2⟩ := OMA.exponentMod u
  rw [hg] at hr
  rw [hg2, OMA.negTwo] at hr2
  have hre : PadicInt.toZMod r = PadicInt.toZMod e := by
    rw [← OMA.modOne, ← OMA.modOne, hr2, he2]
  refine ⟨r,e,hr,he,?_,by rw [hre]⟩
  unfold hilbertSymbol
  rw [OMA.hilbIff, ← OMA.bitCriterion, ← hr2]
  by_cases hz : OMA.red 1 r = 0
  · simp [hz, ← OMA.modOne]
  · have h1 := OMA.finiteUnit _ hz
    simp only [← OMA.modOne, h1, ZMod.val_one, pow_one]
    rfl
