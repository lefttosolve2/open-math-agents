import OMAStatements.S_mo_212089

/-
Crux. For every b d t : ℝ, c : ℂ, and u v : Fin 3 → ℂ, let B have rows
(b, c, 0), (star c, d, 0), and (0, 0, 0), and let
A i j = B i j + (t : ℂ) * u i * star (u j) for all i j : Fin 3.
If 0 < b, 0 < b * d - Complex.normSq c, 0 < t, u 2 ≠ 0, and v ≠ 0, then
0 < (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * A i j * v j).re.
-/

open OMA.S_mo_212089
open scoped BigOperators

private def baseBlock (b d : ℝ) (c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(b : ℂ), c, 0; star c, (d : ℂ), 0; 0, 0, 0]

private def blockMetric (b d : ℝ) (c : ℂ) (t : ℝ) (u : Fin 3 → ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => baseBlock b d c i j + (t : ℂ) * u i * star (u j)

private theorem conj_mul_self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

private theorem block_hermitian (b d : ℝ) (c : ℂ) (t : ℝ) (u : Fin 3 → ℂ)
    (i j : Fin 3) : star (blockMetric b d c t u i j) = blockMetric b d c t u j i := by
  fin_cases i <;> fin_cases j <;>
    simp [blockMetric, baseBlock, star_add, star_mul] <;> ring

private theorem block_det (b d : ℝ) (c : ℂ) (t : ℝ) (u : Fin 3 → ℂ) :
    (blockMetric b d c t u).det =
      (((b * d - Complex.normSq c) * t * Complex.normSq (u 2) : ℝ) : ℂ) := by
  simp [Matrix.det_fin_three, blockMetric, baseBlock]
  push_cast
  rw [← conj_mul_self c, ← conj_mul_self (u 2)]
  simp only [Complex.star_def]
  ring

private theorem base_square (b d : ℝ) (c x y : ℂ) :
    (b : ℂ) * (star x * (b : ℂ) * x + star x * c * y +
      star y * star c * x + star y * (d : ℂ) * y) =
      (Complex.normSq ((b : ℂ) * x + c * y) : ℂ) +
        (((b * d - Complex.normSq c) * Complex.normSq y : ℝ) : ℂ) := by
  push_cast
  rw [← conj_mul_self ((b : ℂ) * x + c * y), ← conj_mul_self y, ← conj_mul_self c]
  simp [star_add, star_mul]
  ring

private theorem block_pos (b d : ℝ) (c : ℂ) (t : ℝ) (u : Fin 3 → ℂ)
    (hb : 0 < b) (hdet : 0 < b * d - Complex.normSq c)
    (ht : 0 < t) (hu : u 2 ≠ 0) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    0 < (∑ i : Fin 3, ∑ j : Fin 3,
        star (v i) * blockMetric b d c t u i j * v j).re := by
  let r := star (u 0) * v 0 + star (u 1) * v 1 + star (u 2) * v 2
  have hq : (∑ i : Fin 3, ∑ j : Fin 3,
      star (v i) * blockMetric b d c t u i j * v j) =
      (star (v 0) * (b : ℂ) * v 0 + star (v 0) * c * v 1 +
          star (v 1) * star c * v 0 + star (v 1) * (d : ℂ) * v 1) +
        (t : ℂ) * (star r * r) := by
    simp [Fin.sum_univ_three, blockMetric, baseBlock, r, star_add, star_mul]
    ring
  rw [← mul_pos_iff_of_pos_left hb, hq]
  have hsq := congrArg Complex.re (base_square b d c (v 0) (v 1))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re] at hsq
  rw [conj_mul_self r]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [mul_add, hsq]
  have hfirst := Complex.normSq_nonneg ((b : ℂ) * v 0 + c * v 1)
  have hsecond := mul_nonneg hdet.le (Complex.normSq_nonneg (v 1))
  have hthird := mul_nonneg hb.le (mul_nonneg ht.le (Complex.normSq_nonneg r))
  by_cases hv1 : v 1 = 0
  · by_cases hv0 : v 0 = 0
    · have hv2 : v 2 ≠ 0 := by
        intro hv2
        apply hv
        funext i
        fin_cases i
        · exact hv0
        · exact hv1
        · exact hv2
      have hr : r ≠ 0 := by
        simpa [r, hv0, hv1] using mul_ne_zero (star_ne_zero.mpr hu) hv2
      have hpos := mul_pos hb (mul_pos ht (Complex.normSq_pos.mpr hr))
      linarith
    · have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
      have hpos : 0 < Complex.normSq ((b : ℂ) * v 0 + c * v 1) := by
        simpa [hv1] using Complex.normSq_pos.mpr (mul_ne_zero hb' hv0)
      linarith
  · have hpos := mul_pos hdet (Complex.normSq_pos.mpr hv1)
    linarith


private theorem calabi_positive (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    0 < calabiF' m a s ∧ 0 < calabiF'' m a s := by
  constructor
  · unfold calabiF'
    positivity
  · unfold calabiF''
    positivity

private theorem calabi_deriv (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (calabiF' m a) (calabiF'' m a s) s := by
  have hx : 0 < a + Real.exp s := by positivity
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hpow : 1 / ((m : ℝ) + 1) - 1 = -((m : ℝ) / ((m : ℝ) + 1)) := by
    field_simp [hm.ne']
    <;> ring
  have hcoef : calabiF'' m a s = Real.exp s * (1 / ((m : ℝ) + 1)) *
      (a + Real.exp s) ^ (1 / ((m : ℝ) + 1) - 1) := by
    rw [hpow, Real.rpow_neg hx.le]
    unfold calabiF''
    field_simp [hm.ne', (Real.rpow_pos_of_pos hx _).ne']
  rw [hcoef]
  exact ((Real.hasDerivAt_exp s).const_add a).rpow_const (Or.inl hx.ne')

private theorem calabi_balance (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    calabiF' m a s ^ m * calabiF'' m a s = Real.exp s / ((m : ℝ) + 1) := by
  have hx : 0 < a + Real.exp s := by positivity
  have hp : 0 < (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) := by positivity
  unfold calabiF' calabiF''
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, show 1 / ((m : ℝ) + 1) * (m : ℝ) =
    (m : ℝ) / ((m : ℝ) + 1) by ring]
  have hm : 0 < (m : ℝ) + 1 := by positivity
  field_simp [hp.ne', hm.ne']

private theorem calabi_length (m : ℕ) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ S : ℝ, 0 < S ∧ M < ∫ s in (0 : ℝ)..S, Real.sqrt (calabiF'' m a s) := by
  let C := Real.sqrt (1 / (((m : ℝ) + 1) * (a + 1)))
  have hC : 0 < C := by dsimp [C]; positivity
  have hm : 0 < (m : ℝ) + 1 := by positivity
  let S := (max M 0 + 1) / C
  have hS : 0 < S := div_pos (by linarith [le_max_right M (0 : ℝ)]) hC
  refine ⟨S, hS, ?_⟩
  have hbound (s : ℝ) (hs : 0 ≤ s) : C ≤ Real.sqrt (calabiF'' m a s) := by
    have he : 1 ≤ Real.exp s := by simpa using Real.exp_le_exp.mpr hs
    have hx : 1 ≤ a + Real.exp s := by linarith
    have hp : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one₀ hm).2 (by linarith)
    have hpow : (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≤ a + Real.exp s := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx hp
    have hba : a + Real.exp s ≤ (a + 1) * Real.exp s := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr he)]
    apply Real.sqrt_le_sqrt
    unfold calabiF''
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simpa only [mul_left_comm, mul_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left (hpow.trans hba) hm.le
  have hcont : Continuous (fun s => Real.sqrt (calabiF'' m a s)) := by
    apply Real.continuous_sqrt.comp
    unfold calabiF''
    exact Real.continuous_exp.div (continuous_const.mul
      ((continuous_const.add Real.continuous_exp).rpow_const
        (fun s => Or.inl (show a + Real.exp s ≠ 0 by positivity)))) (by
      intro s
      positivity)
  have hconst : IntervalIntegrable (fun _ : ℝ => C) MeasureTheory.volume 0 S :=
    continuous_const.intervalIntegrable 0 S
  have hle := intervalIntegral.integral_mono_on hS.le hconst
    (hcont.intervalIntegrable 0 S) (fun s hs => hbound s hs.1)
  rw [intervalIntegral.integral_const] at hle
  simp only [sub_zero, smul_eq_mul] at hle
  calc
    M < max M 0 + 1 := by linarith [le_max_left M (0 : ℝ)]
    _ = S * C := (div_mul_cancel₀ _ hC.ne').symm
    _ ≤ _ := hle


theorem OMA.solution : type_of% @OMA.S_mo_212089.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m a _ ha
    refine ⟨calabi_positive m ha, calabi_deriv m ha, ?_, calabi_length m ha⟩
    intro s
    rw [calabi_balance m ha, Real.exp_neg, div_mul_eq_mul_div,
      mul_inv_cancel₀ (Real.exp_pos s).ne']
  · intro a z₁ z₂ w ha hw
    let ρ := 1 + Complex.normSq z₁ + Complex.normSq z₂
    let s := Real.log (ρ ^ 3 * Complex.normSq w)
    let f := calabiF' 2 a s
    let t := calabiF'' 2 a s
    let k := 3 * f / ρ ^ 2
    let c : ℂ := -(k : ℂ) * star z₁ * z₂
    let b := k * (ρ - Complex.normSq z₁)
    let d := k * (ρ - Complex.normSq z₂)
    let u : Fin 3 → ℂ := ![3 * star z₁ / (ρ : ℂ), 3 * star z₂ / (ρ : ℂ), w⁻¹]
    have hρ : 0 < ρ := by
      dsimp [ρ]
      linarith [Complex.normSq_nonneg z₁, Complex.normSq_nonneg z₂]
    have hw' : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    have hf : 0 < f := (calabi_positive 2 ha s).1
    have ht : 0 < t := (calabi_positive 2 ha s).2
    have hk : 0 < k := by dsimp [k]; positivity
    have hb : 0 < b := by
      dsimp [b]
      apply mul_pos hk
      dsimp [ρ]
      linarith [Complex.normSq_nonneg z₂]
    have hu : u 2 ≠ 0 := by simpa [u] using inv_ne_zero hw
    have hbC : (b : ℂ) = 3 * (f : ℂ) * ((ρ : ℂ) - star z₁ * z₁) / (ρ : ℂ) ^ 2 := by
      rw [conj_mul_self]
      dsimp [b, k]
      push_cast
      ring
    have hdC : (d : ℂ) = 3 * (f : ℂ) * ((ρ : ℂ) - star z₂ * z₂) / (ρ : ℂ) ^ 2 := by
      rw [conj_mul_self]
      dsimp [d, k]
      push_cast
      ring
    have hcC : c = 3 * (f : ℂ) * (-(star z₁ * z₂)) / (ρ : ℂ) ^ 2 := by
      dsimp [c, k]
      push_cast
      ring
    have hcStar : star c = 3 * (f : ℂ) * (-(star z₂ * z₁)) / (ρ : ℂ) ^ 2 := by
      rw [hcC]
      simp [star_div₀, star_mul, star_sub, star_pow]
      ring
    have hm : localCP2Metric a z₁ z₂ w = blockMetric b d c t u := by
      change (Matrix.of fun (i j : Fin 3) =>
        (match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 3 * (f : ℂ) * ((ρ : ℂ) - star z₁ * z₁) / (ρ : ℂ) ^ 2
        | ⟨0, _⟩, ⟨1, _⟩ => 3 * (f : ℂ) * (-(star z₁ * z₂)) / (ρ : ℂ) ^ 2
        | ⟨1, _⟩, ⟨0, _⟩ => 3 * (f : ℂ) * (-(star z₂ * z₁)) / (ρ : ℂ) ^ 2
        | ⟨1, _⟩, ⟨1, _⟩ => 3 * (f : ℂ) * ((ρ : ℂ) - star z₂ * z₂) / (ρ : ℂ) ^ 2
        | _, _ => 0) + (t : ℂ) * u i * star (u j)) = _
      rw [← hbC, ← hcC, ← hcStar, ← hdC]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    have hc : Complex.normSq c = k ^ 2 * Complex.normSq z₁ * Complex.normSq z₂ := by
      simp [c, Complex.normSq_mul, Complex.star_def, Complex.normSq_ofReal, pow_two]
    have hdet : b * d - Complex.normSq c = k ^ 2 * ρ := by
      rw [hc]
      dsimp [b, d, ρ]
      ring
    rw [hm]
    refine ⟨block_hermitian b d c t u, ?_, block_pos b d c t u hb ?_ ht hu⟩
    · have he : Real.exp s = ρ ^ 3 * Complex.normSq w := by
        exact Real.exp_log (by positivity)
      have hbalance : f ^ 2 * t = ρ ^ 3 * Complex.normSq w / 3 := by
        have h := calabi_balance 2 ha s
        norm_num [he] at h
        exact h
      have huNorm : Complex.normSq (u 2) = (Complex.normSq w)⁻¹ := by
        simp [u, Complex.normSq_inv]
      have hvalue : (k ^ 2 * ρ) * t * (Complex.normSq w)⁻¹ = 3 := by
        calc
          _ = 9 * (f ^ 2 * t) / (ρ ^ 3 * Complex.normSq w) := by
            dsimp [k]
            field_simp [hρ.ne', hw'.ne'] <;> ring
          _ = 3 := by
            rw [hbalance]
            field_simp [hρ.ne', hw'.ne'] <;> ring
      rw [block_det, hdet, huNorm, hvalue]
      norm_num
    · rw [hdet]
      positivity
  · intro a z₁ z₂ w ha hw
    let ρ₁ := 1 + Complex.normSq z₁
    let ρ₂ := 1 + Complex.normSq z₂
    let s := Real.log (ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w)
    let f := calabiF' 2 a s
    let t := calabiF'' 2 a s
    let b := 2 * f / ρ₁ ^ 2
    let d := 2 * f / ρ₂ ^ 2
    let u : Fin 3 → ℂ := ![2 * star z₁ / (ρ₁ : ℂ), 2 * star z₂ / (ρ₂ : ℂ), w⁻¹]
    have hρ₁ : 0 < ρ₁ := by dsimp [ρ₁]; linarith [Complex.normSq_nonneg z₁]
    have hρ₂ : 0 < ρ₂ := by dsimp [ρ₂]; linarith [Complex.normSq_nonneg z₂]
    have hw' : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    have hf : 0 < f := (calabi_positive 2 ha s).1
    have ht : 0 < t := (calabi_positive 2 ha s).2
    have hb : 0 < b := by dsimp [b]; positivity
    have hd : 0 < d := by dsimp [d]; positivity
    have hu : u 2 ≠ 0 := by simpa [u] using inv_ne_zero hw
    have hbC : (b : ℂ) = 2 * (f : ℂ) / (ρ₁ : ℂ) ^ 2 := by
      dsimp [b]
      push_cast
      rfl
    have hdC : (d : ℂ) = 2 * (f : ℂ) / (ρ₂ : ℂ) ^ 2 := by
      dsimp [d]
      push_cast
      rfl
    have hm : localCP1CP1Metric a z₁ z₂ w = blockMetric b d 0 t u := by
      change (Matrix.of fun (i j : Fin 3) =>
        (match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 2 * (f : ℂ) / (ρ₁ : ℂ) ^ 2
        | ⟨1, _⟩, ⟨1, _⟩ => 2 * (f : ℂ) / (ρ₂ : ℂ) ^ 2
        | _, _ => 0) + (t : ℂ) * u i * star (u j)) = _
      rw [← hbC, ← hdC]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> try rfl
      change 0 + (t : ℂ) * u 1 * star (u 0) =
        star (0 : ℂ) + (t : ℂ) * u 1 * star (u 0)
      rw [star_zero]
    rw [hm]
    refine ⟨block_hermitian b d 0 t u, ?_, block_pos b d 0 t u hb ?_ ht hu⟩
    · have he : Real.exp s = ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w := by
        exact Real.exp_log (by positivity)
      have hbalance : f ^ 2 * t = ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w / 3 := by
        have h := calabi_balance 2 ha s
        norm_num [he] at h
        exact h
      have huNorm : Complex.normSq (u 2) = (Complex.normSq w)⁻¹ := by
        simp [u, Complex.normSq_inv]
      have hvalue : b * d * t * (Complex.normSq w)⁻¹ = (4 / 3 : ℝ) := by
        calc
          _ = 4 * (f ^ 2 * t) / (ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w) := by
            dsimp [b, d]
            field_simp [hρ₁.ne', hρ₂.ne', hw'.ne'] <;> ring
          _ = 4 / 3 := by
            rw [hbalance]
            field_simp [hρ₁.ne', hρ₂.ne', hw'.ne'] <;> ring
      rw [block_det, Complex.normSq_zero, sub_zero, huNorm, hvalue]
      norm_num
    · simpa using mul_pos hb hd

