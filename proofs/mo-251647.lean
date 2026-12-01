import OMAStatements.S_mo_251647
import Mathlib

private def cubic (t : ℝ) : ℝ := t ^ 3 - 3 * t + 1

private lemma three_roots :
    ∃ u v w : ℝ, u ∈ Set.Icc (-2) (-1) ∧ v ∈ Set.Icc 1 2 ∧ w ∈ Set.Icc 0 (1 / 2) ∧
      cubic u = 0 ∧ cubic v = 0 ∧ cubic w = 0 := by
  have hc : Continuous cubic := by
    unfold cubic
    fun_prop
  obtain ⟨u, hu, huz⟩ :=
    intermediate_value_Icc (a := (-2 : ℝ)) (b := -1) (by norm_num) hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (cubic (-2)) (cubic (-1)) by
        norm_num [Set.mem_Icc, cubic])
  obtain ⟨v, hv, hvz⟩ :=
    intermediate_value_Icc (a := (1 : ℝ)) (b := 2) (by norm_num) hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (cubic 1) (cubic 2) by
        norm_num [Set.mem_Icc, cubic])
  obtain ⟨w, hw, hwz⟩ :=
    intermediate_value_Icc' (a := (0 : ℝ)) (b := 1 / 2) (by norm_num) hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (cubic (1 / 2)) (cubic 0) by
        norm_num [Set.mem_Icc, cubic])
  exact ⟨u, v, w, hu, hv, hw, huz, hvz, hwz⟩

private lemma quadratic_factor {t w : ℝ} (ht : cubic t = 0) (hw : cubic w = 0)
    (hne : t ≠ w) : t ^ 2 + w * t + (w ^ 2 - 3) = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
  unfold cubic at ht hw
  linear_combination ht - hw

/-- The norm of the quadratic evaluated at the roots of the cubic. -/
private def cubicNorm {R : Type*} [CommRing R] (a b c : R) : R :=
  c ^ 3 + 6 * a * c ^ 2 + (9 * a ^ 2 + 3 * a * b - 3 * b ^ 2) * c +
    a ^ 3 + 3 * a ^ 2 * b - b ^ 3

private def evalQuadratic (a b c t : ℝ) : ℝ := a * t ^ 2 + b * t + c

private lemma norm_identity (u v w a b c : ℝ) (hs : u + v + w = 0)
    (hp : u * v + v * w + w * u = -3) (hr : u * v * w = -1) :
    evalQuadratic a b c u * evalQuadratic a b c v * evalQuadratic a b c w =
      cubicNorm a b c := by
  let s := u + v + w
  let p := u * v + v * w + w * u
  let r := u * v * w
  calc
    _ = c ^ 3 + c ^ 2 * (a * (s ^ 2 - 2 * p) + b * s) +
        c * (a ^ 2 * (p ^ 2 - 2 * s * r) + a * b * (s * p - 3 * r) + b ^ 2 * p) +
        r * (a ^ 3 * r + a ^ 2 * b * p + a * b ^ 2 * s + b ^ 3) := by
          unfold evalQuadratic s p r
          ring
    _ = _ := by
      change s = 0 at hs
      change p = -3 at hp
      change r = -1 at hr
      rw [hs, hp, hr]
      unfold cubicNorm
      ring

/-- Modulo two the norm vanishes only at the zero triple, so descent gives
the same implication over the integers. -/
private lemma norm_ne_zero {a b c : ℤ} (ha : a ≠ 0) : cubicNorm a b c ≠ 0 := by
  have hmod : ∀ a b c : ZMod 2, cubicNorm a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    decide
  suffices h : ∀ k : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs = k →
      a ≠ 0 → cubicNorm a b c ≠ 0 by
    exact h _ a b c rfl ha
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b c hk ha hz
    have hc : cubicNorm (a : ZMod 2) (b : ZMod 2) (c : ZMod 2) = 0 := by
      have h := congrArg (fun z : ℤ => (z : ZMod 2)) hz
      simpa only [cubicNorm, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, Int.cast_zero] using h
    obtain ⟨ham, hbm, hcm⟩ := hmod _ _ _ hc
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ham
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hbm
    obtain ⟨c', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp hcm
    have ha' : a' ≠ 0 := by
      intro h
      exact ha (by simp [h])
    have hlt : a'.natAbs + b'.natAbs + c'.natAbs < k := by
      simp only [Int.natAbs_mul] at hk
      change 2 * a'.natAbs + 2 * b'.natAbs + 2 * c'.natAbs = k at hk
      have hpos : 0 < a'.natAbs := Int.natAbs_pos.mpr ha'
      omega
    apply ih _ hlt a' b' c' rfl ha'
    have hscale : cubicNorm (2 * a') (2 * b') (2 * c') = 8 * cubicNorm a' b' c' := by
      unfold cubicNorm
      ring
    change cubicNorm (2 * a') (2 * b') (2 * c') = 0 at hz
    rw [hscale] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

private noncomputable def sample (w t : ℝ) (n : ℕ) : ℝ :=
  evalQuadratic n (⌊(n : ℝ) * w⌋ : ℝ) (⌊(n : ℝ) * (w ^ 2 - 3)⌋ : ℝ) t

private noncomputable def roundingError (w t : ℝ) (n : ℕ) : ℝ :=
  Int.fract ((n : ℝ) * w) * t + Int.fract ((n : ℝ) * (w ^ 2 - 3))

private lemma sample_eq (w t : ℝ) (n : ℕ) :
    sample w t n = (n : ℝ) * (t ^ 2 + w * t + (w ^ 2 - 3)) - roundingError w t n := by
  unfold sample evalQuadratic roundingError Int.fract
  ring

private lemma roundingError_bound (w t : ℝ) (n : ℕ) (ht : |t| ≤ 2) :
    |roundingError w t n| ≤ 3 := by
  unfold roundingError
  apply (abs_add_le ..).trans
  simp only [abs_mul, abs_of_nonneg (Int.fract_nonneg ((n : ℝ) * w)),
    abs_of_nonneg (Int.fract_nonneg ((n : ℝ) * (w ^ 2 - 3)))]
  calc
    _ ≤ (1 : ℝ) * 2 + 1 := add_le_add
      (mul_le_mul (Int.fract_lt_one _).le ht (abs_nonneg t) zero_le_one)
      (Int.fract_lt_one _).le
    _ = 3 := by norm_num

private lemma third_difference_bound {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (1 / 2))
    {n m : ℕ} (hd : 1 ≤ |(n : ℝ) - (m : ℝ)|) :
    |sample w w n - sample w w m| ≤ 16 * |(n : ℝ) - (m : ℝ)| := by
  have hwabs : |w| ≤ 2 := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hsq : w ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ hw.1 zero_le_one).2 (show w ≤ 1 by linarith [hw.2])
  have hcoeff : |w ^ 2 + w * w + (w ^ 2 - 3)| ≤ 3 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg w], by nlinarith⟩
  have herr : |roundingError w w n - roundingError w w m| ≤ 6 := by
    calc
      _ ≤ |roundingError w w n| + |roundingError w w m| := abs_sub _ _
      _ ≤ 3 + 3 := add_le_add (roundingError_bound w w n hwabs)
        (roundingError_bound w w m hwabs)
      _ = 6 := by norm_num
  rw [sample_eq w w n, sample_eq w w m]
  rw [show (n : ℝ) * (w ^ 2 + w * w + (w ^ 2 - 3)) - roundingError w w n -
      ((m : ℝ) * (w ^ 2 + w * w + (w ^ 2 - 3)) - roundingError w w m) =
      ((n : ℝ) - (m : ℝ)) * (w ^ 2 + w * w + (w ^ 2 - 3)) -
        (roundingError w w n - roundingError w w m) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  calc
    _ ≤ |(n : ℝ) - (m : ℝ)| * 3 + 6 :=
      add_le_add (mul_le_mul_of_nonneg_left hcoeff (abs_nonneg _)) herr
    _ ≤ _ := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_251647.main := by
  obtain ⟨u, v, w, hu, hv, hw, huz, hvz, hwz⟩ := three_roots
  have huq := quadratic_factor huz hwz (by linarith [hu.2, hw.1])
  have hvq := quadratic_factor hvz hwz (by linarith [hv.1, hw.2])
  have hsum : u + v + w = 0 := by
    have huv : u ≠ v := by linarith [hu.2, hv.1]
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr huv)
    linear_combination huq - hvq
  have huv : u * v = w ^ 2 - 3 := by
    linear_combination u * hsum - huq
  have hpair : u * v + v * w + w * u = -3 := by
    linear_combination huv + w * hsum
  have hprod : u * v * w = -1 := by
    unfold cubic at hwz
    linear_combination w * huv + hwz
  have huabs : |u| ≤ 2 := abs_le.mpr ⟨hu.1, by linarith [hu.2]⟩
  have hvabs : |v| ≤ 2 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
  refine ⟨12, fun n => 4 * sample w u n, fun n => 4 * sample w v n, by norm_num, ?_, ?_⟩
  · intro n
    have hb (t : ℝ) (ht : |t| ≤ 2) (hq : t ^ 2 + w * t + (w ^ 2 - 3) = 0) :
        |4 * sample w t n| ≤ 12 := by
      rw [sample_eq, hq, mul_zero, zero_sub, abs_mul, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      calc
        _ ≤ 4 * 3 := mul_le_mul_of_nonneg_left (roundingError_bound w t n ht) (by norm_num)
        _ = 12 := by norm_num
    exact ⟨hb u huabs huq, hb v hvabs hvq⟩
  · intro n m hnm
    let a : ℤ := (n : ℤ) - (m : ℤ)
    let b : ℤ := ⌊(n : ℝ) * w⌋ - ⌊(m : ℝ) * w⌋
    let c : ℤ := ⌊(n : ℝ) * (w ^ 2 - 3)⌋ - ⌊(m : ℝ) * (w ^ 2 - 3)⌋
    have ha : a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
    have hd : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
      change ((n : ℤ) - (m : ℤ)) ≠ 0 at ha
      exact_mod_cast Int.one_le_abs ha
    have heval (t : ℝ) : sample w t n - sample w t m =
        evalQuadratic (a : ℝ) (b : ℝ) (c : ℝ) t := by
      unfold sample evalQuadratic a b c
      push_cast
      ring
    have hinteger : 1 ≤ |sample w u n - sample w u m| * |sample w v n - sample w v m| *
        |sample w w n - sample w w m| := by
      rw [heval u, heval v, heval w, ← abs_mul, ← abs_mul,
        norm_identity u v w _ _ _ hsum hpair hprod]
      have hcast : ((cubicNorm a b c : ℤ) : ℝ) = cubicNorm (a : ℝ) (b : ℝ) (c : ℝ) := by
        unfold cubicNorm
        push_cast
        rfl
      rw [← hcast]
      exact_mod_cast Int.one_le_abs (norm_ne_zero ha)
    have scale (t : ℝ) : |4 * sample w t n - 4 * sample w t m| =
        4 * |sample w t n - sample w t m| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    change 1 / |(n : ℝ) - (m : ℝ)| ≤
      |4 * sample w u n - 4 * sample w u m| * |4 * sample w v n - 4 * sample w v m|
    rw [scale u, scale v, div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)]
    calc
      1 ≤ |sample w u n - sample w u m| * |sample w v n - sample w v m| *
          |sample w w n - sample w w m| := hinteger
      _ ≤ |sample w u n - sample w u m| * |sample w v n - sample w v m| *
          (16 * |(n : ℝ) - (m : ℝ)|) :=
        mul_le_mul_of_nonneg_left (third_difference_bound hw hd) (by positivity)
      _ = _ := by ring
