import OMAStatements.S_mo_266630
import Mathlib

namespace OMA.W267

lemma norm_ne_zero (d : ℕ) (hd : ¬ IsSquare d) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ((a : ℝ) ^ 2 - d * (b : ℝ) ^ 2) ≠ 0 := by
  intro h
  have hirr : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.mpr hd
  by_cases hb : b = 0
  · subst hb
    rcases hab with ha | ha
    · apply ha
      have : (a : ℝ) ^ 2 = 0 := by simpa using h
      exact_mod_cast pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · exact ha rfl
  · have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hs : Real.sqrt d = |(a : ℝ)| / |(b : ℝ)| := by
      rw [eq_div_iff (abs_ne_zero.mpr hbR)]
      have h1 : (Real.sqrt d * |(b : ℝ)|) ^ 2 = |(a : ℝ)| ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs, sq_abs]; linarith
      have h2 : 0 ≤ Real.sqrt d * |(b : ℝ)| := by positivity
      exact (pow_left_inj₀ h2 (abs_nonneg _) two_ne_zero).mp h1
    apply hirr
    refine ⟨(|a| : ℚ) / |b|, ?_⟩
    rw [hs]; push_cast; rfl

noncomputable def f : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (3 * (f n).1 + 4 * (f n).2, 2 * (f n).1 + 3 * (f n).2)

lemma f_norm (n : ℕ) : ((f n).1 : ℝ) ^ 2 - 2 * ((f n).2 : ℝ) ^ 2 = 1 := by
  induction n with
  | zero => simp [f]
  | succ n ih => simp only [f]; push_cast; nlinarith [ih]

lemma f_minus (n : ℕ) : OMA.S_mo_266630.minusForm 2 (f n) = (3 - 2 * Real.sqrt 2) ^ n := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n with
  | zero => simp [f, OMA.S_mo_266630.minusForm]
  | succ n ih =>
    simp only [OMA.S_mo_266630.minusForm, f] at ih ⊢
    push_cast at ih ⊢
    rw [pow_succ, ← ih]
    linear_combination (-2 * (f n).2 : ℝ) * hs

lemma f_plus (n : ℕ) : OMA.S_mo_266630.plusForm 2 (f n) = (3 + 2 * Real.sqrt 2) ^ n := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n with
  | zero => simp [f, OMA.S_mo_266630.plusForm]
  | succ n ih =>
    simp only [OMA.S_mo_266630.plusForm, f] at ih ⊢
    push_cast at ih ⊢
    rw [pow_succ, ← ih]
    linear_combination (-2 * (f n).2 : ℝ) * hs

lemma s_bounds : 1.4 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.5 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

lemma f_adm (k : ℕ) (hk : 2 ≤ k) : OMA.S_mo_266630.admissible 2 4 3 (f k) := by
  obtain ⟨h1, h2⟩ := s_bounds
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have := f_norm k; push_cast; rw [this]; norm_num
  · rw [f_minus, h4]
    have hr0 : 0 < 3 - 2 * Real.sqrt 2 := by linarith
    have hr1 : 3 - 2 * Real.sqrt 2 < 1 := by linarith
    rw [abs_of_pos (pow_pos hr0 k)]
    have : (3 - 2 * Real.sqrt 2) ^ k ≤ (3 - 2 * Real.sqrt 2) ^ 1 :=
      pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    rw [pow_one] at this
    linarith
  · rw [f_plus, h4]
    have hr : 1 ≤ 3 + 2 * Real.sqrt 2 := by linarith
    rw [abs_of_pos (by positivity)]
    have : (3 + 2 * Real.sqrt 2) ^ 2 ≤ (3 + 2 * Real.sqrt 2) ^ k :=
      pow_le_pow_right₀ hr (by omega)
    nlinarith

end OMA.W267

theorem OMA.solution : type_of% @OMA.S_mo_266630.main := by
  refine ⟨?_, ?_⟩
  · intro d B T p q hd hB hT hp hq hpq
    obtain ⟨_, hpu, _⟩ := hp
    obtain ⟨_, hqu, _⟩ := hq
    simp only [OMA.S_mo_266630.minusForm] at hpu hqu
    set s := Real.sqrt (d : ℝ) with hs_def
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = d := Real.sq_sqrt (by positivity)
    have hB0 : 0 < Real.sqrt B := Real.sqrt_pos.mpr (by linarith)
    have hT0 : 0 < T := by linarith
    set a : ℤ := p.1 - q.1 with ha
    set b : ℤ := p.2 - q.2 with hb
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hpq
      exact Prod.ext (by omega) (by omega)
    have hn := OMA.W267.norm_ne_zero d hd a b hab
    set N : ℤ := a ^ 2 - d * b ^ 2 with hN
    have hNR : ((a : ℝ) ^ 2 - d * (b : ℝ) ^ 2) = (N : ℝ) := by rw [hN]; push_cast; ring
    have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by
      rw [hNR] at hn
      have : N ≠ 0 := by exact_mod_cast hn
      have : (1 : ℤ) ≤ |N| := Int.one_le_abs this
      exact_mod_cast this
    have haR : (a : ℝ) = p.1 - q.1 := by rw [ha]; push_cast; ring
    have hbR : (b : ℝ) = p.2 - q.2 := by rw [hb]; push_cast; ring
    have hprod : ((a : ℝ) - s * b) * ((a : ℝ) + s * b) = N := by
      rw [← hNR, ← hss]; ring
    have hdu : |(a : ℝ) - s * b| < 2 * Real.sqrt B / T := by
      have : (a : ℝ) - s * b = ((p.1 : ℝ) - s * p.2) - ((q.1 : ℝ) - s * q.2) := by
        rw [haR, hbR]; ring
      rw [this]
      calc _ ≤ |(p.1 : ℝ) - s * p.2| + |(q.1 : ℝ) - s * q.2| := abs_sub _ _
        _ < Real.sqrt B / T + Real.sqrt B / T := add_lt_add hpu hqu
        _ = _ := by ring
    have h1 : 1 ≤ |(a : ℝ) - s * b| * |(a : ℝ) + s * b| := by
      rw [← abs_mul, hprod]; exact hN1
    have hdv : |(a : ℝ) + s * b| ≤ (1 + s) * max |(p.1 : ℝ) - q.1| |(p.2 : ℝ) - q.2| := by
      rw [← haR, ← hbR]
      calc |(a : ℝ) + s * b| ≤ |(a : ℝ)| + |s * b| := abs_add_le _ _
        _ = |(a : ℝ)| + s * |(b : ℝ)| := by rw [abs_mul, abs_of_nonneg hs0]
        _ ≤ max |(a : ℝ)| |(b : ℝ)| + s * max |(a : ℝ)| |(b : ℝ)| := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = _ := by ring
    rw [div_lt_iff₀ (by positivity)]
    have hdu' : T * |(a : ℝ) - s * b| < 2 * Real.sqrt B := by
      rw [lt_div_iff₀ hT0] at hdu; linarith
    have hv0 : 0 ≤ |(a : ℝ) + s * b| := abs_nonneg _
    have : T < 2 * Real.sqrt B * |(a : ℝ) + s * b| := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hT0.le, mul_lt_mul_of_pos_right hdu'
        (show 0 < |(a : ℝ) + s * b| by
          by_contra hc; push Not at hc
          have : |(a : ℝ) + s * b| = 0 := le_antisymm hc hv0
          rw [this, mul_zero] at h1; linarith)]
    calc T < 2 * Real.sqrt B * |(a : ℝ) + s * b| := this
      _ ≤ 2 * Real.sqrt B * ((1 + s) * max |(p.1 : ℝ) - q.1| |(p.2 : ℝ) - q.2|) := by gcongr
      _ = _ := by ring
  · intro ε hε
    obtain ⟨h1, h2⟩ := OMA.W267.s_bounds
    have hr0 : 0 < 3 - 2 * Real.sqrt 2 := by linarith
    have hr1 : 3 - 2 * Real.sqrt 2 < 1 := by linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hr1
    set r := 3 - 2 * Real.sqrt 2 with hr
    have hlt : r ^ (n + 3) < r ^ (n + 2) := pow_lt_pow_right_of_lt_one₀ hr0 hr1 (by omega)
    refine ⟨OMA.W267.f (n + 2), OMA.W267.f (n + 3), ?_, OMA.W267.f_adm _ (by omega),
      OMA.W267.f_adm _ (by omega), ?_⟩
    · intro h
      have := congrArg (OMA.S_mo_266630.minusForm 2) h
      rw [OMA.W267.f_minus, OMA.W267.f_minus] at this
      linarith
    · rw [OMA.W267.f_minus, OMA.W267.f_minus, abs_of_pos (by linarith)]
      have : r ^ (n + 2) ≤ r ^ n := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
      have : 0 < r ^ (n + 3) := pow_pos hr0 _
      linarith
