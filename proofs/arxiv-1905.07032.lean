import OMAStatements.S_arxiv_1905_07032

noncomputable section
open Polynomial Set
open OMA.S_arxiv_1905_07032

private def hi (i j : ℕ) : ℚ[X] :=
  C ((i + j : ℕ) : ℚ)⁻¹ * (1 - X ^ (2 * (i + j)))

private def low (a i j : ℕ) : ℚ[X] :=
  C ((j - i : ℕ) : ℚ)⁻¹ * X ^ (2 * (i - a)) * (1 - X ^ (2 * (j - i)))

private theorem hi_at_zero {i j : ℕ} (h : 0 < i + j) :
    (hi i j).eval 0 = ((i + j : ℕ) : ℚ)⁻¹ := by
  simp [hi, show 2 * (i + j) ≠ 0 by omega]

private theorem low_at_zero_same {i j : ℕ} (h : i < j) :
    (low i i j).eval 0 = ((j - i : ℕ) : ℚ)⁻¹ := by
  simp [low, show 2 * (j - i) ≠ 0 by omega]

private theorem low_at_zero_of_lt {a i j : ℕ} (h : a < i) :
    (low a i j).eval 0 = 0 := by
  simp [low, show 2 * (i - a) ≠ 0 by omega]

private def cp (a i j : ℕ) : ℚ[X] := hi i j + X ^ (2*a) * low a i j
private def sp (a i j : ℕ) : ℚ[X] := X ^ (2*a) * low a i j - hi i j

private theorem cp_ne_zero {a i j : ℕ} (ha : 0 < a) (h : i < j) :
    cp a i j ≠ 0 := by
  intro hz
  have hv := congrArg (Polynomial.eval (0 : ℚ)) hz
  have hcast : ((i+j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show i+j ≠ 0 by omega)
  have hp : 0 < (i : ℚ) + j := by exact_mod_cast (show 0 < i+j by omega)
  exact hp.ne' (by simpa [cp, hi_at_zero (show 0 < i+j by omega), show 2*a ≠ 0 by omega, hcast] using hv)

private theorem sp_ne_zero {a i j : ℕ} (ha : 0 < a) (h : i < j) :
    sp a i j ≠ 0 := by
  intro hz
  have hv := congrArg (Polynomial.eval (0 : ℚ)) hz
  have hcast : ((i+j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show i+j ≠ 0 by omega)
  have hp : 0 < (i : ℚ) + j := by exact_mod_cast (show 0 < i+j by omega)
  exact hp.ne' (by simpa [sp, hi_at_zero (show 0 < i+j by omega), show 2*a ≠ 0 by omega, hcast] using hv)

private def obstruction (a b c d : ℕ) : ℚ[X] :=
  cp a a b * cp a c d * sp a a d * sp a b c -
    cp a a d * cp a b c * sp a a b * sp a c d

private theorem obstruction_ne_zero {a b c d : ℕ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) : obstruction a b c d ≠ 0 := by
  let p : ℚ[X] := X ^ (2 * a)
  let A := sp a a b
  let B := sp a c d
  let C := sp a a d
  let D := sp a b c
  let R := low a a b
  let S := low a c d
  let T := low a a d
  let U := low a b c
  let q := (p * 2 * R * S - A * S - B * R) * C * D -
    (p * 2 * T * U - C * U - D * T) * A * B
  have hfac : obstruction a b c d = 2 * p * q := by
    dsimp [obstruction, p, q, A, B, C, D, R, S, T, U, cp, sp]
    ring
  intro hh
  have hq : q = 0 := by
    have hp : p ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    exact (mul_eq_zero.mp (hfac ▸ hh)).resolve_left (mul_ne_zero (by norm_num) hp)
  have he := congrArg (Polynomial.eval (0 : ℚ)) hq
  have pz : p.eval 0 = 0 := by simp [p, show 2*a ≠ 0 by omega]
  have hA := hi_at_zero (show 0 < a+b by omega)
  have hB := hi_at_zero (show 0 < c+d by omega)
  have hC := hi_at_zero (show 0 < a+d by omega)
  have hD := hi_at_zero (show 0 < b+c by omega)
  simp [q, p, A, B, C, D, R, S, T, U, sp, show 2*a ≠ 0 by omega,
    low_at_zero_of_lt (hab.trans hbc), low_at_zero_of_lt hab,
    low_at_zero_same hab, low_at_zero_same (hab.trans (hbc.trans hcd)),
    hA, hB, hC, hD] at he
  push_cast [Nat.cast_sub (show a ≤ b by omega), Nat.cast_sub (show a ≤ d by omega)] at he
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  have hbc' : (b : ℚ) < c := by exact_mod_cast hbc
  have hcd' : (c : ℚ) < d := by exact_mod_cast hcd
  have hb' : (0 : ℚ) < b := ha'.trans hab'
  have hc' : (0 : ℚ) < c := hb'.trans hbc'
  have hd' : (0 : ℚ) < d := hc'.trans hcd'
  field_simp [show (b : ℚ)-a ≠ 0 by linarith, show (d : ℚ)-a ≠ 0 by linarith,
    show (a : ℚ)+b ≠ 0 by positivity, show (a : ℚ)+d ≠ 0 by positivity,
    show (b : ℚ)+c ≠ 0 by positivity, show (c : ℚ)+d ≠ 0 by positivity] at he
  nlinarith [mul_pos ha' (show (0 : ℚ) < d-b by linarith)]

open MeasureTheory
open scoped Interval

private def phase (t : ℝ) : ℂ := Complex.exp (-(t : ℂ) * Complex.I)

private theorem phase_ne_zero (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

private theorem exists_phase :
    ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧ ¬ IsAlgebraic ℚ (phase t) := by
  by_contra! h
  let f : Ioo (0 : ℝ) Real.pi → ℂ := fun t => phase t
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hex : -(x.val : ℂ) * Complex.I = -(y.val : ℂ) * Complex.I :=
      Complex.exp_inj_of_neg_pi_lt_of_le_pi
        (by simp; linarith [x.property.2]) (by simp; linarith [x.property.1, Real.pi_pos])
        (by simp; linarith [y.property.2]) (by simp; linarith [y.property.1, Real.pi_pos]) hxy
    have him := congrArg Complex.im hex
    simpa using him
  have hc : (Ioo (0 : ℝ) Real.pi).Countable := by
    change Countable (Ioo (0 : ℝ) Real.pi)
    have hall : (Set.univ : Set (Ioo (0 : ℝ) Real.pi)) ⊆
        f ⁻¹' {z | IsAlgebraic ℚ z} := fun x _ => h x.val x.property.1 x.property.2
    have hz := ((Algebraic.countable ℚ ℂ).preimage hf).mono hall
    exact Set.countable_univ_iff.mp hz
  exact (not_le_of_gt Real.pi_pos) (Cardinal.Real.Ioo_countable_iff.mp hc)

private theorem phase_pow (t : ℝ) (n : ℕ) :
    phase t ^ n = Complex.exp (-(n : ℂ) * t * Complex.I) := by
  rw [phase, ← Complex.exp_nat_mul]
  congr 1
  ring

private theorem scaled_sin (t : ℝ) {s k : ℕ} (hk : k ≤ s) :
    2 * Complex.I * phase t ^ s * Complex.sin ((k : ℂ) * t) =
    phase t ^ (s-k) - phase t ^ (s+k) := by
  have h₁ : phase t ^ s * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) = phase t ^ (s-k) := by
    rw [phase_pow, phase_pow, ← Complex.exp_add]
    congr 1
    push_cast [Nat.cast_sub hk]
    ring
  have h₂ : phase t ^ s * Complex.exp (-((k : ℂ) * (t : ℂ)) * Complex.I) = phase t ^ (s+k) := by
    rw [phase_pow, phase_pow, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← h₁, ← h₂, Complex.sin]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (phase t ^ s *
    (Complex.exp (-(↑k * ↑t) * Complex.I) - Complex.exp (↑k * ↑t * Complex.I))) * hI

private def scale (t : ℝ) (i j : ℕ) : ℂ := 2 * Complex.I * phase t ^ (i+j)
private def H (t : ℝ) (i j : ℕ) : ℂ := Complex.sin ((i+j : ℕ) * (t : ℂ)) / (i+j : ℕ)
private def L (t : ℝ) (i j : ℕ) : ℂ := Complex.sin ((j-i : ℕ) * (t : ℂ)) / (j-i : ℕ)

private theorem rat_map (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) := rfl

private theorem hi_eval (t : ℝ) (i j : ℕ) :
    aeval (phase t) (hi i j) = scale t i j * H t i j := by
  simp only [hi, map_mul, aeval_C, map_sub, map_one, map_pow, aeval_X, rat_map,
    Rat.cast_inv, Rat.cast_natCast, scale, H]
  rw [← mul_div_assoc, scaled_sin t (le_refl (i+j))]
  simp [show 2 * (i+j) = (i+j)+(i+j) by omega, div_eq_mul_inv, mul_comm]

private theorem low_eval (t : ℝ) {a i j : ℕ} (hai : a ≤ i) (hij : i ≤ j) :
    aeval (phase t) (X^(2*a) * low a i j) = scale t i j * L t i j := by
  simp only [low, map_mul, aeval_C, map_sub, map_one, map_pow, aeval_X, rat_map,
    Rat.cast_inv, Rat.cast_natCast, scale, L]
  rw [← mul_div_assoc, scaled_sin t (show j-i ≤ i+j by omega)]
  have h₁ : 2*a + 2*(i-a) = 2*i := by omega
  have h₂ : 2*i + 2*(j-i) = i+j+(j-i) := by omega
  have h₃ : 2*i = i+j-(j-i) := by omega
  rw [← h₂, ← h₃, pow_add, ← h₁, pow_add]
  ring

private theorem cp_eval (t : ℝ) {a i j : ℕ} (hai : a ≤ i) (hij : i ≤ j) :
    aeval (phase t) (cp a i j) = scale t i j * (H t i j + L t i j) := by
  simp only [cp, map_add, hi_eval, low_eval t hai hij, mul_add]

private theorem sp_eval (t : ℝ) {a i j : ℕ} (hai : a ≤ i) (hij : i ≤ j) :
    aeval (phase t) (sp a i j) = scale t i j * (L t i j - H t i j) := by
  simp only [sp, map_sub, hi_eval, low_eval t hai hij, mul_sub]

private theorem pair_gram_ne_zero {t : ℝ} (ht : ¬IsAlgebraic ℚ (phase t))
    {i j : ℕ} (hi : 0 < i) (hij : i < j) :
    H t i j + L t i j ≠ 0 ∧ L t i j - H t i j ≠ 0 := by
  constructor <;> intro hz
  · apply ht
    exact ⟨cp i i j, cp_ne_zero hi hij, by rw [cp_eval t le_rfl hij.le, hz, mul_zero]⟩
  · apply ht
    exact ⟨sp i i j, sp_ne_zero hi hij, by rw [sp_eval t le_rfl hij.le, hz, mul_zero]⟩

private theorem gram_products_ne {t : ℝ} (ht : ¬IsAlgebraic ℚ (phase t))
    {a b c d : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (H t a b + L t a b) * (H t c d + L t c d) * (L t a d - H t a d) * (L t b c - H t b c) ≠
    (H t a d + L t a d) * (H t b c + L t b c) * (L t a b - H t a b) * (L t c d - H t c d) := by
  intro he
  apply ht
  refine ⟨obstruction a b c d, obstruction_ne_zero ha hab hbc hcd, ?_⟩
  have hac := hab.trans hbc
  have had := hac.trans hcd
  simp only [obstruction, map_sub, map_mul, cp_eval t le_rfl hab.le,
    cp_eval t hac.le hcd.le, cp_eval t le_rfl had.le, cp_eval t hab.le hbc.le,
    sp_eval t le_rfl had.le, sp_eval t hab.le hbc.le, sp_eval t le_rfl hab.le, sp_eval t hac.le hcd.le]
  linear_combination (scale t a b * scale t c d * scale t a d * scale t b c) * he

private theorem no_zero_first (A B : Fin 4 → ℂ) (C S : Fin 4 → Fin 4 → ℂ)
    (hvec : ∀ i, A i ≠ 0 ∨ B i ≠ 0)
    (hC : ∀ i j, i ≠ j → C i j ≠ 0) (hS : ∀ i j, i ≠ j → S i j ≠ 0)
    (hOrth : ∀ i j, i ≠ j → A i * star (A j) * C i j + B i * star (B j) * S i j = 0)
    (i : Fin 4) : A i ≠ 0 := by
  intro hAi
  have hBi := (hvec i).resolve_left (not_not_intro hAi)
  have hz (j : Fin 4) (hij : i ≠ j) : B j = 0 := by
    have ho := hOrth i j hij
    rw [hAi, zero_mul, zero_mul, zero_add] at ho
    have hs := (mul_eq_zero.mp ho).resolve_right (hS i j hij)
    exact star_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hBi)
  have hag (j : Fin 4) (hij : i ≠ j) : A j ≠ 0 :=
    (hvec j).resolve_right (not_not_intro (hz j hij))
  let j : Fin 4 := i+1
  let k : Fin 4 := i+2
  have hj : i ≠ j := by fin_cases i <;> decide
  have hk : i ≠ k := by fin_cases i <;> decide
  have hjk : j ≠ k := by fin_cases i <;> decide
  have ho := hOrth j k hjk
  rw [hz j hj, zero_mul, zero_mul, add_zero] at ho
  exact (mul_ne_zero (mul_ne_zero (hag j hj) (star_ne_zero.mpr (hag k hk))) (hC j k hjk)) ho

private theorem paired_gram_eq (A B : Fin 4 → ℂ) (C S : Fin 4 → Fin 4 → ℂ)
    (hvec : ∀ i, A i ≠ 0 ∨ B i ≠ 0)
    (hC : ∀ i j, i ≠ j → C i j ≠ 0) (hS : ∀ i j, i ≠ j → S i j ≠ 0)
    (hOrth : ∀ i j, i ≠ j → A i * star (A j) * C i j + B i * star (B j) * S i j = 0) :
    C 0 1 * C 2 3 * S 0 3 * S 2 1 = C 0 3 * C 2 1 * S 0 1 * S 2 3 := by
  have hA := no_zero_first A B C S hvec hC hS hOrth
  have hb := hOrth 0 1 (by decide)
  have hc := hOrth 2 3 (by decide)
  have hd := hOrth 0 3 (by decide)
  have he := hOrth 2 1 (by decide)
  have hh :
      (A 0 * star (A 1) * A 2 * star (A 3)) *
      (C 0 1 * C 2 3 * S 0 3 * S 2 1 - C 0 3 * C 2 1 * S 0 1 * S 2 3) = 0 := by
    linear_combination
      (A 2 * star (A 3) * C 2 3 * hb - B 0 * star (B 1) * S 0 1 * hc) * (S 0 3 * S 2 1) -
      (A 2 * star (A 1) * C 2 1 * hd - B 0 * star (B 3) * S 0 3 * he) * (S 0 1 * S 2 3)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hA 0) (star_ne_zero.mpr (hA 1))) (hA 2))
      (star_ne_zero.mpr (hA 3))))

private theorem cosN_cont (n : ℕ) : Continuous (cosN n) := by unfold cosN; fun_prop
private theorem sinN_cont (n : ℕ) : Continuous (sinN n) := by unfold sinN; fun_prop

private theorem cosN_refl (n : ℕ) (x : ℝ) : cosN n (-x) = cosN n x := by simp [cosN]
private theorem sinN_refl (n : ℕ) (x : ℝ) : sinN n (-x) = -sinN n x := by simp [sinN]

private theorem int_cosN (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (∫ x in -t..t, cosN n x) = (2 : ℂ) * Complex.sin ((n : ℂ) * t) / (n : ℂ) := by
  unfold cosN
  rw [integral_cos_mul_complex (by exact_mod_cast hn)]
  push_cast
  rw [mul_neg, Complex.sin_neg]
  ring

private theorem int_odd (t : ℝ) {f : ℝ → ℂ} (hf : ∀ x, f (-x) = -f x) :
    (∫ x in -t..t, f x) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -t) (b := t) f
  simp only [hf, neg_neg, intervalIntegral.integral_neg] at h
  linear_combination (-1/2 : ℂ) * h

private theorem int_cc (t : ℝ) {i j : ℕ} (hij : i < j) :
    (∫ x in -t..t, cosN i x * cosN j x) = H t i j + L t i j := by
  have hmul (x : ℝ) :
      2 * (cosN i x * cosN j x) = cosN (i+j) x + cosN (j-i) x := by
    unfold cosN
    push_cast [Nat.cast_sub hij.le]
    rw [add_mul, sub_mul, Complex.cos_add, Complex.cos_sub]
    ring
  have h := congrArg (fun f : ℝ → ℂ => ∫ x in -t..t, f x) (funext hmul)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((cosN_cont _).intervalIntegrable _ _)
      ((cosN_cont _).intervalIntegrable _ _), int_cosN t (by omega), int_cosN t (by omega)] at h
  unfold H L
  linear_combination (1/2 : ℂ) * h

private theorem int_ss (t : ℝ) {i j : ℕ} (hij : i < j) :
    (∫ x in -t..t, sinN i x * sinN j x) = L t i j - H t i j := by
  have hmul (x : ℝ) :
      2 * (sinN i x * sinN j x) = cosN (j-i) x - cosN (i+j) x := by
    unfold cosN sinN
    push_cast [Nat.cast_sub hij.le]
    rw [add_mul, sub_mul, Complex.cos_add, Complex.cos_sub]
    ring
  have h := congrArg (fun f : ℝ → ℂ => ∫ x in -t..t, f x) (funext hmul)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((cosN_cont _).intervalIntegrable _ _)
      ((cosN_cont _).intervalIntegrable _ _), int_cosN t (by omega), int_cosN t (by omega)] at h
  unfold H L
  linear_combination (1/2 : ℂ) * h

private theorem trig_cont (n : ℕ) (A B : ℂ) : Continuous (trig n A B) :=
  (continuous_const.mul (cosN_cont n)).add (continuous_const.mul (sinN_cont n))

private def gram (t : ℝ) (f g : ℝ → ℂ) : ℂ := ∫ x in -t..t, f x * star (g x)

private theorem star_cos (n : ℕ) (x : ℝ) : star (cosN n x) = cosN n x := by
  unfold cosN
  rw [show ((n : ℂ) * (x : ℂ)) = ((n * x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos]
  exact Complex.conj_ofReal _

private theorem star_sin (n : ℕ) (x : ℝ) : star (sinN n x) = sinN n x := by
  unfold sinN
  rw [show ((n : ℂ) * (x : ℂ)) = ((n * x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
  exact Complex.conj_ofReal _

private theorem gram_lt (t : ℝ) {i j : ℕ} (hij : i < j) (A B C D : ℂ) :
    gram t (trig i A B) (trig j C D) =
      A * star C * (H t i j + L t i j) + B * star D * (L t i j - H t i j) := by
  have hf (x : ℝ) : trig i A B x * star (trig j C D x) =
      (A * star C * (cosN i x * cosN j x) + A * star D * (cosN i x * sinN j x)) +
      (B * star C * (sinN i x * cosN j x) + B * star D * (sinN i x * sinN j x)) := by
    simp only [trig, star_add, star_mul, star_cos, star_sin]
    ring
  unfold gram
  simp_rw [hf]
  let f₁ : ℝ → ℂ := fun x => A * star C * (cosN i x * cosN j x)
  let f₂ : ℝ → ℂ := fun x => A * star D * (cosN i x * sinN j x)
  let f₃ : ℝ → ℂ := fun x => B * star C * (sinN i x * cosN j x)
  let f₄ : ℝ → ℂ := fun x => B * star D * (sinN i x * sinN j x)
  have h₁ : Continuous f₁ := continuous_const.mul (Continuous.mul (cosN_cont i) (cosN_cont j))
  have h₂ : Continuous f₂ := continuous_const.mul (Continuous.mul (cosN_cont i) (sinN_cont j))
  have h₃ : Continuous f₃ := continuous_const.mul (Continuous.mul (sinN_cont i) (cosN_cont j))
  have h₄ : Continuous f₄ := continuous_const.mul (Continuous.mul (sinN_cont i) (sinN_cont j))
  change (∫ x in -t..t, (f₁ x + f₂ x) + (f₃ x + f₄ x)) = _
  have h₁₂ : Continuous (fun x => f₁ x + f₂ x) := h₁.add h₂
  have h₃₄ : Continuous (fun x => f₃ x + f₄ x) := h₃.add h₄
  rw [intervalIntegral.integral_add (h₁₂.intervalIntegrable _ _) (h₃₄.intervalIntegrable _ _),
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_add (h₃.intervalIntegrable _ _) (h₄.intervalIntegrable _ _)]
  dsimp only [f₁, f₂, f₃, f₄]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [int_cc t hij, int_ss t hij,
    int_odd t (f := fun x => cosN i x * sinN j x) (by simp [cosN_refl, sinN_refl]),
    int_odd t (f := fun x => sinN i x * cosN j x) (by simp [cosN_refl, sinN_refl])]
  simp

private theorem star_sin_div (x : ℝ) (n : ℕ) :
    star (Complex.sin ((n : ℂ) * x) / (n : ℂ)) =
    Complex.sin ((n : ℂ) * x) / (n : ℂ) := by
  rw [show Complex.sin ((n : ℂ) * x) / (n : ℂ) =
      ((Real.sin ((n : ℝ) * x) / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.conj_ofReal _

private theorem no_four {t : ℝ} (ht : ¬IsAlgebraic ℚ (phase t)) (n : Fin 4 → ℕ)
    (hn : StrictMono n) (hpos : 0 < n 0) (A B : Fin 4 → ℂ)
    (hvec : ∀ i, A i ≠ 0 ∨ B i ≠ 0)
    (hOrth : ∀ i j, i ≠ j → gram t (trig (n i) (A i) (B i)) (trig (n j) (A j) (B j)) = 0) :
    False := by
  let C (i j : Fin 4) := H t (min (n i) (n j)) (max (n i) (n j)) +
    L t (min (n i) (n j)) (max (n i) (n j))
  let S (i j : Fin 4) := L t (min (n i) (n j)) (max (n i) (n j)) -
    H t (min (n i) (n j)) (max (n i) (n j))
  have hall (i : Fin 4) : 0 < n i := hpos.trans_le (hn.monotone (Fin.zero_le _))
  have hnon (i j : Fin 4) (h : i ≠ j) : C i j ≠ 0 ∧ S i j ≠ 0 := by
    apply pair_gram_ne_zero ht
    · exact lt_min (hall i) (hall j)
    · rcases lt_or_gt_of_ne h with hh | hh
      · simpa [min_eq_left (hn hh).le, max_eq_right (hn hh).le] using hn hh
      · simpa [min_eq_right (hn hh).le, max_eq_left (hn hh).le] using hn hh
  have hsm (i j : Fin 4) (hij : i ≠ j) :
      A i * star (A j) * C i j + B i * star (B j) * S i j = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · have ho := hOrth i j hij
      rw [gram_lt t (hn h)] at ho
      simpa [C, S, min_eq_left (hn h).le, max_eq_right (hn h).le] using ho
    · have ho := hOrth j i hij.symm
      rw [gram_lt t (hn h)] at ho
      have hs := congrArg star ho
      simp only [star_add, star_mul, star_star, star_zero, star_sub, H, L, star_sin_div] at hs
      simp only [C, S, min_eq_right (hn h).le, max_eq_left (hn h).le, H, L]
      linear_combination hs
  have he := paired_gram_eq A B C S hvec (fun i j h => (hnon i j h).1)
    (fun i j h => (hnon i j h).2) hsm
  have hab : n 0 < n 1 := hn (by decide)
  have hbc : n 1 < n 2 := hn (by decide)
  have hcd : n 2 < n 3 := hn (by decide)
  have had := hab.trans (hbc.trans hcd)
  apply gram_products_ne ht hpos hab hbc hcd
  simpa [C, S, min_eq_left hab.le, max_eq_right hab.le, min_eq_left had.le, max_eq_right had.le,
    min_eq_left hcd.le, max_eq_right hcd.le, min_eq_right hbc.le, max_eq_left hbc.le] using he

private theorem independent_of_gram (t : ℝ) {f : ℕ → ℝ → ℂ}
    (hc : ∀ i, Continuous (f i)) (hg : ∀ i j, gram t (f i) (f j) = if i = j then 1 else 0) :
    LinearIndependent ℂ f := by
  rw [linearIndependent_iff']
  intro s g hv j hj
  have hz (x : ℝ) : ∑ i ∈ s, g i * (f i x * star (f j x)) = 0 := by
    have hh := congrFun hv x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
    calc
      _ = (∑ i ∈ s, g i * f i x) * star (f j x) := by
        rw [Finset.sum_mul]
        simp only [mul_assoc]
      _ = 0 := by rw [hh, zero_mul]
  have hh := congrArg (fun u : ℝ → ℂ => ∫ x in -t..t, u x) (funext hz)
  change (∫ x in -t..t, ∑ i ∈ s, g i * (f i x * star (f j x))) = (∫ _ in -t..t, (0 : ℂ)) at hh
  rw [intervalIntegral.integral_finsetSum] at hh
  · simp_rw [intervalIntegral.integral_const_mul] at hh
    change (∑ i ∈ s, g i * gram t (f i) (f j)) = _ at hh
    simp only [hg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hj,
      intervalIntegral.integral_zero] at hh
    exact hh
  · intro i _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((hc i).mul (continuous_star.comp (hc j)))

private theorem finite_frequencies {t : ℝ} (ht : ¬IsAlgebraic ℚ (phase t))
    (k : ℕ → ℕ) (A B : ℕ → ℂ)
    (hg : ∀ i j, gram t (trig (k i) (A i) (B i)) (trig (k j) (A j) (B j)) =
      if i = j then 1 else 0) : (range k).Finite := by
  classical
  by_contra! hn
  have hi : (range k \ {0}).Infinite := by
    intro hf
    apply hn
    exact (hf.union (finite_singleton 0)).subset (by grind)
  obtain ⟨a, ha, ha0⟩ := hi.exists_gt 0
  obtain ⟨b, hb, hab⟩ := hi.exists_gt a
  obtain ⟨c, hc, hbc⟩ := hi.exists_gt b
  obtain ⟨d, hd, hcd⟩ := hi.exists_gt c
  obtain ⟨ia, rfl⟩ := ha.1
  obtain ⟨ib, rfl⟩ := hb.1
  obtain ⟨ic, rfl⟩ := hc.1
  obtain ⟨id, rfl⟩ := hd.1
  let p : Fin 4 → ℕ := ![ia,ib,ic,id]
  have hs : StrictMono (k ∘ p) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [p, Matrix.cons_val_zero] <;> omega
  apply no_four ht (k ∘ p) hs ha0 (A ∘ p) (B ∘ p)
  · intro i
    by_contra! hn
    have hh := hg (p i) (p i)
    simp at hn
    simp [trig, hn.1, hn.2, gram] at hh
  · intro i j hij
    have hne : p i ≠ p j := fun he => hij (hs.injective (congrArg k he))
    simpa [Function.comp_def, hne] using hg (p i) (p j)

private theorem no_orthonormal_sequence_at (t : ℝ) (htran : ¬ IsAlgebraic ℚ (phase t)) :
      ¬ ∃ (k : ℕ → ℕ) (A B : ℕ → ℂ),
        ∀ i j, gram t (trig (k i) (A i) (B i)) (trig (k j) (A j) (B j)) =
          if i = j then 1 else 0 := by
  rintro ⟨k, A, B, hg⟩
  have hf := finite_frequencies htran k A B hg
  let s := (cosN '' range k) ∪ (sinN '' range k)
  let v := Submodule.span ℂ s
  have : Module.Finite ℂ v := Module.Finite.span_of_finite _ ((hf.image _).union (hf.image _))
  have hmem (i : ℕ) : trig (k i) (A i) (B i) ∈ v := by
    have hcos : cosN (k i) ∈ v :=
      Submodule.subset_span (Or.inl (mem_image_of_mem _ (mem_range_self i)))
    have hsin : sinN (k i) ∈ v :=
      Submodule.subset_span (Or.inr (mem_image_of_mem _ (mem_range_self i)))
    exact v.add_mem (v.smul_mem (A i) hcos) (v.smul_mem (B i) hsin)
  let w (i : ℕ) : v := ⟨trig (k i) (A i) (B i), hmem i⟩
  have hw : LinearIndependent ℂ w :=
    LinearIndependent.of_comp v.subtype (independent_of_gram t
        (f := fun i => trig (k i) (A i) (B i)) (fun _ => trig_cont _ _ _) hg)
  let : Finite ℕ := hw.finite
  exact _root_.not_finite ℕ

open scoped InnerProductSpace

private theorem arc_finite (t : ℝ) : IsFiniteMeasure (arcMeasure t) := by
  apply isFiniteMeasure_restrict.mpr
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

private theorem wave_mem (t : ℝ) (n : ℕ) (A B : ℂ) :
    MemLp (trig n A B) 2 (arcMeasure t) := by
  let : IsFiniteMeasure (arcMeasure t) := arc_finite t
  refine MemLp.of_bound (trig_cont n A B).aestronglyMeasurable (‖A‖ + ‖B‖)
    (Filter.Eventually.of_forall fun x => ?_)
  have harg : ((n : ℂ) * (x : ℂ)) = ((n * x : ℝ) : ℂ) := by push_cast; rfl
  have hC : ‖cosN n x‖ ≤ 1 := by
    rw [cosN, harg, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hS : ‖sinN n x‖ ≤ 1 := by
    rw [sinN, harg, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  unfold trig
  calc
    _ ≤ ‖A * cosN n x‖ + ‖B * sinN n x‖ := norm_add_le _ _
    _ ≤ ‖A‖ + ‖B‖ := by
      rw [norm_mul, norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left hC (norm_nonneg A),
        mul_le_mul_of_nonneg_left hS (norm_nonneg B)]

noncomputable def wave (t : ℝ) (n : ℕ) (A B : ℂ) : Arc t :=
  (wave_mem t n A B).toLp _

private theorem gram_wave (t : ℝ) (ht : 0 < t) (n m : ℕ) (A B C D : ℂ) :
    gram t (trig n A B) (trig m C D) = ⟪wave t m C D, wave t n A B⟫_ℂ := by
  rw [gram, intervalIntegral.integral_of_le (by linarith), L2.inner_def]
  refine integral_congr_ae (((wave_mem t n A B).coeFn_toLp.and
    (wave_mem t m C D).coeFn_toLp).mono fun x hx => ?_)
  change _ = ⟪wave t m C D x, wave t n A B x⟫_ℂ
  unfold wave
  rw [hx.1, hx.2]
  rfl

private def cut (t : ℝ) (n : ℕ) : ℝ := t - t / ((n : ℝ)+1)

private theorem cut_strict {t : ℝ} (ht : 0 < t) : StrictMono (cut t) := by
  intro i j hij
  have hl : (i : ℝ) < j := by exact_mod_cast hij
  have hn : (0 : ℝ) < i+1 := by positivity
  unfold cut
  linarith [div_lt_div_of_pos_left ht hn (show (i : ℝ)+1 < j+1 by linarith)]

private theorem cut_lt {t : ℝ} (ht : 0 < t) (i : ℕ) : cut t i < t := by
  unfold cut
  linarith [div_pos ht (show 0 < (i : ℝ)+1 by positivity)]

private theorem arc_infinite {t : ℝ} (ht : 0 < t) : ¬ Module.Finite ℂ (Arc t) := by
  intro hf
  let : Module.Finite ℂ (Arc t) := hf
  let : IsFiniteMeasure (arcMeasure t) := arc_finite t
  let s (n : ℕ) := Ioc (cut t n) (cut t (n+1))
  let e (i : ℕ) : Arc t := indicatorConstLp 2 measurableSet_Ioc
    (measure_ne_top (arcMeasure t) (s i)) (1 : ℂ)
  have hs (i : ℕ) : s i ⊆ Ioc (-t) t := by
    apply Ioc_subset_Ioc
    have h0 : cut t 0 = 0 := by simp [cut]
    have h := (cut_strict ht).monotone (Nat.zero_le i)
    rw [h0] at h
    exact (neg_nonpos.mpr ht.le).trans h
    exact (cut_lt ht (i+1)).le
  have he (i j : ℕ) : ⟪e i, e j⟫_ℂ = ((arcMeasure t).real (s i ∩ s j) : ℂ) := by
    exact L2.inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc
  have hn (i : ℕ) : e i ≠ 0 := by
    intro hz
    have h := he i i
    rw [hz, inner_zero_left, inter_self, Measure.real, arcMeasure,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr (hs i), Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ((cut_strict ht).monotone (Nat.le_succ i)))] at h
    have hh : cut t (i+1) - cut t i > 0 := sub_pos.mpr (cut_strict ht (Nat.lt_succ_self i))
    exact (Complex.ofReal_ne_zero.mpr hh.ne') h.symm
  have hdis (i j : ℕ) (hij : i < j) : Disjoint (s i) (s j) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact not_lt_of_ge (hx.2.trans ((cut_strict ht).monotone (by omega))) hy.1
  have ho : Pairwise fun i j => ⟪e i, e j⟫_ℂ = 0 := by
    intro i j hij
    have hh : Disjoint (s i) (s j) := (lt_or_gt_of_ne hij).elim (hdis i j)
      (fun hj => (hdis j i hj).symm)
    rw [he, Set.disjoint_iff_inter_eq_empty.mp hh]
    simp [Measure.real]
  let : Finite ℕ := (linearIndependent_of_ne_zero_of_inner_eq_zero hn ho).finite
  exact _root_.not_finite ℕ

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07032.main := by
  obtain ⟨t, ht, ht', htran⟩ := exists_phase
  refine ⟨t, ht, ht', ?_⟩
  rintro ⟨ι, b, hb⟩
  have : Infinite ι := by
    by_contra! h
    let : Finite ι := h
    let : Fintype ι := Fintype.ofFinite ι
    exact arc_infinite ht (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  let e := Infinite.natEmbedding ι
  choose k A B h using hb
  have hw (i : ι) : b i = wave t (k i) (A i) (B i) :=
    Lp.ext ((h i).trans ((wave_mem t (k i) (A i) (B i)).coeFn_toLp.symm))
  have ho := orthonormal_iff_ite.mp (b.orthonormal.comp e e.injective)
  apply (no_orthonormal_sequence_at t htran) ⟨k ∘ e, A ∘ e, B ∘ e, ?_⟩
  intro i j
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, Function.comp_apply, gram_wave t ht, ← hw (e j), ← hw (e i)]
  simpa [Function.comp_def, eq_comm] using ho j i
