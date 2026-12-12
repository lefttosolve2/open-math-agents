import OMAStatements.S_mo_394033

/-!
Lozio. Source https://mathoverflow.net/questions/394033 by Jullienne Franz.

For f = xy log(x²+y²) the unmixed second derivatives are bounded.
The unbounded mixed derivative enters each diagonal flux derivative
multiplied by both first derivatives, which vanish at the singularity.
-/

open OMA.S_mo_394033 Real Filter Topology
namespace Graph394033
noncomputable section

def D (x y : ℝ) := x^2 + y^2
def F (x y : ℝ) := x * y * log (D x y)
def U (x y : ℝ) := y * (log (D x y) + 2*x^2 / D x y)
def P (x y : ℝ) := 2*x*y / D x y * (3 - 2*x^2 / D x y)
def R (x y : ℝ) := log (D x y) + 2 - (2*x*y / D x y)^2

lemma swapD (x y : ℝ) : D y x = D x y := add_comm _ _

lemma derivD (x y : ℝ) : HasDerivAt (fun z => D z y) (2*x) x := by
  convert ((hasDerivAt_id' x).pow 2).add_const (y^2) using 1 <;> try rfl
  norm_num

lemma derivF (x y : ℝ) : HasDerivAt (fun z => F z y) (U x y) x := by
  by_cases hy : y = 0
  · simp [hy, F, U, hasDerivAt_const]
  have h : D x y ≠ 0 := by unfold D; positivity
  convert ((hasDerivAt_id' x).mul_const y).mul ((derivD x y).log h) using 1 <;> try rfl
  unfold U
  field_simp

lemma derivU (x y : ℝ) (h : 0 < D x y) :
    HasDerivAt (fun z => U z y) (P x y) x ∧
    HasDerivAt (fun z => U y z) (R x y) x := by
  have hd := derivD x y
  have hl := hd.log h.ne'
  constructor
  · convert (hl.add ((((hasDerivAt_id' x).pow 2).const_mul 2).div hd h.ne')).const_mul y using 1 <;> try rfl
    norm_num [P]
    field_simp
    unfold D
    ring
  · have hs : (fun z => U y z) = (fun z => z * (log (D z y) + 2*y^2 / D z y)) := by
      ext z
      rw [U, swapD]
    rw [hs]
    convert (hasDerivAt_id' x).mul
      (hl.add ((hasDerivAt_const x (2*y^2)).div hd h.ne')) using 1 <;> try rfl
    norm_num [R]
    field_simp
    unfold D
    ring

lemma coeff (x y : ℝ) (h : 0 < D x y) :
    0 ≤ 2*x^2 / D x y ∧ 2*x^2 / D x y ≤ 2 ∧ |2*x*y / D x y| ≤ 1 := by
  refine ⟨by positivity, (div_le_iff₀ h).mpr (by unfold D; nlinarith), ?_⟩
  rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul, abs_le]
  unfold D
  constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg (x+y)]

lemma four (s : ℝ) (hs : 0 < s) (h : s ≤ 1) : s * (|log s| + 2)^4 ≤ 256 := by
  have he : |log s| + 2 ≤ 4 * exp (-log s / 4) := by
    rw [abs_of_nonpos (log_nonpos hs.le h)]
    linarith [add_one_le_exp (-log s / 4)]
  calc
    _ ≤ s * (4 * exp (-log s / 4))^4 := by gcongr
    _ = 256 := by
      rw [mul_pow, ← exp_nat_mul]
      norm_num
      rw [show 4 * (-log s / 4) = -log s by ring, exp_neg, exp_log hs]
      field_simp

lemma normU (x y : ℝ) (h : 0 < D x y) :
    |U x y| ≤ |y| * (|log (D x y)| + 2) := by
  obtain ⟨h0,h2,_⟩ := coeff x y h
  rw [U, abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add_right ((abs_of_nonneg h0).le.trans h2) _)) (abs_nonneg _)

lemma small (x y : ℝ) (hd : D x y ≤ 1) : |U x y| ≤ 4 * √(√(D x y)) := by
  have hn : 0 ≤ D x y := by unfold D; positivity
  rcases hn.eq_or_lt with h|h
  · have hy : y = 0 := by unfold D at h; nlinarith
    rw [hy, U, zero_mul, abs_zero]
    positivity
  have hp := four (D x y) h hd
  have h4 : |U x y|^4 ≤ (4 * √(√(D x y)))^4 := by
    calc
      _ ≤ (|y| * (|log (D x y)| + 2))^4 := by gcongr; exact normU x y h
      _ ≤ D x y ^ 2 * (|log (D x y)| + 2)^4 := by
        rw [mul_pow, show |y|^4 = (|y|^2)^2 by ring, sq_abs]
        gcongr
        unfold D
        nlinarith
      _ ≤ D x y * 256 := by rw [sq, mul_assoc]; gcongr
      _ = _ := by
        rw [mul_pow, show (√(√(D x y)))^4 = ((√(√(D x y)))^2)^2 by ring,
          sq_sqrt (sqrt_nonneg _), sq_sqrt hn]
        ring
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) h4

lemma contU : Continuous (fun z : ℝ × ℝ => U z.1 z.2) := by
  have hc : Continuous (fun z : ℝ × ℝ => D z.1 z.2) := by unfold D; fun_prop
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : D z.1 z.2 = 0
  · have hy : z.2 = 0 := by unfold D at h; nlinarith
    change Tendsto _ _ (𝓝 (U z.1 z.2))
    rw [show U z.1 z.2 = 0 by rw [U, hy, zero_mul]]
    have hm : Continuous (fun p : ℝ × ℝ => 4 * √(√(D p.1 p.2))) := by fun_prop
    have ht : Tendsto (fun p : ℝ × ℝ => 4 * √(√(D p.1 p.2))) (𝓝 z) (𝓝 0) := by
      simpa only [h, sqrt_zero, mul_zero] using hm.tendsto z
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.neg) ht
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show D z.1 z.2 < 1 by linarith))]
        with y h'
      exact (abs_le.mp (small y.1 y.2 (le_of_lt h'))).1
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show D z.1 z.2 < 1 by linarith))]
        with y h'
      exact (abs_le.mp (small y.1 y.2 (le_of_lt h'))).2
  · unfold U
    fun_prop (disch := exact h)

lemma big (x y : ℝ) (hd : 1 ≤ D x y) :
    |log (D x y)| ≤ √(1 + (U x y)^2 + (U y x)^2) := by
  have hp : 0 < D x y := by linarith
  have hl := log_nonneg hd
  have side (a b : ℝ) (he : D a b = D x y) :
      b^2 * log (D x y)^2 ≤ U a b ^ 2 := by
    rw [U, he, mul_pow]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have h1 := side x y rfl
  have h2 := side y x (swapD x y)
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  have h3 := mul_le_mul_of_nonneg_right hd (sq_nonneg (log (D x y)))
  rw [one_mul, show D x y * log (D x y)^2 = (x^2 + y^2) * log (D x y)^2 from rfl, add_mul] at h3
  linarith

lemma mixed (x y : ℝ) (hp : 0 < D x y) :
    |R x y * U x y * U y x| ≤ 256 * (√(1 + (U x y)^2 + (U y x)^2))^3 := by
  have ha := (coeff x y hp).2.2
  have hq : |R x y| ≤ |log (D x y)| + 2 := by
    have hc : (2*x*y / D x y)^2 ≤ 1 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    unfold R
    rw [abs_le]
    constructor <;> linarith [le_abs_self (log (D x y)), neg_le_abs (log (D x y)),
      sq_nonneg (2*x*y / D x y)]
  let d := √(1 + (U x y)^2 + (U y x)^2)
  have he : d^2 = 1 + (U x y)^2 + (U y x)^2 := sq_sqrt (by positivity)
  have hn : 0 ≤ d := sqrt_nonneg _
  have h1 : 1 ≤ d := by nlinarith [sq_nonneg (U x y), sq_nonneg (U y x)]
  rw [abs_mul, abs_mul]
  rcases le_total (D x y) 1 with h|h
  · have hs := normU y x (by rw [swapD]; exact hp)
    rw [swapD x y] at hs
    calc
      _ ≤ (|log (D x y)| + 2) * (|y| * (|log (D x y)| + 2)) *
          (|x| * (|log (D x y)| + 2)) := by gcongr; exact normU x y hp
      _ = |x| * |y| * (|log (D x y)| + 2)^3 := by ring
      _ ≤ D x y * (|log (D x y)| + 2)^4 := by
        have hxy : |x| * |y| ≤ D x y := by
          unfold D
          nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x|-|y|)]
        gcongr <;> linarith [abs_nonneg (log (D x y))]
      _ ≤ 256 := four _ hp h
      _ ≤ 256 * d^3 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h1)
  · have hl : |log (D x y)| ≤ d := big x y h
    have hu : |U x y| ≤ d := by nlinarith [sq_abs (U x y), sq_nonneg (U y x)]
    have hv : |U y x| ≤ d := by nlinarith [sq_abs (U y x), sq_nonneg (U x y)]
    calc
      _ ≤ 256*d*d*d := by gcongr; linarith
      _ = 256*d^3 := by ring

lemma derivFlux {a b : ℝ → ℝ} {x p q : ℝ}
    (ha : HasDerivAt a p x) (hb : HasDerivAt b q x) :
    HasDerivAt (fun z => flux (a z) (b z))
      ((p * (1 + b x ^ 2) - q * a x * b x) / (√(1 + a x ^ 2 + b x ^ 2))^3) x := by
  have hp : 0 < 1 + a x ^ 2 + b x ^ 2 := by positivity
  have hs := (((ha.pow 2).const_add 1).add (hb.pow 2)).sqrt hp.ne'
  have hn := (sqrt_pos.mpr hp).ne'
  convert ha.div hs hn using 1 <;> try rfl
  norm_num
  field_simp
  have he := sq_sqrt hp.le
  ring_nf at he ⊢
  linear_combination -p * he

lemma fluxBound (x y : ℝ) :
    ∃ c : ℝ, |c| ≤ 259 ∧ HasDerivAt (fun t => flux (U t y) (U y t)) c x := by
  by_cases hy : y = 0
  · subst y
    exact ⟨0, by norm_num, by simp [flux, U, hasDerivAt_const]⟩
  have hp : 0 < D x y := by unfold D; positivity
  obtain ⟨ha,hb⟩ := derivU x y hp
  refine ⟨_, ?_, derivFlux ha hb⟩
  let d := √(1 + (U x y)^2 + (U y x)^2)
  have he : d^2 = 1 + (U x y)^2 + (U y x)^2 := sq_sqrt (by positivity)
  have hn : 0 ≤ d := sqrt_nonneg _
  have h1 : 1 ≤ d := by nlinarith [sq_nonneg (U x y), sq_nonneg (U y x)]
  have h2 : 1 + (U y x)^2 ≤ d^3 :=
    (show 1 + (U y x)^2 ≤ d^2 by linarith [sq_nonneg (U x y)]).trans
      (pow_le_pow_right₀ h1 (by decide : (2:ℕ) ≤ 3))
  obtain ⟨hc, hc', he'⟩ := coeff x y hp
  have hP : |P x y| ≤ 3 := by
    rw [P, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 3 - 2*x^2 / D x y)]
    nlinarith [abs_nonneg (2*x*y / D x y)]
  have hj : |P x y * (1 + U y x ^ 2)| ≤ 3 * d^3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + U y x ^ 2)]
    gcongr
  have hk : |R x y * U x y * U y x| ≤ 256 * d^3 := mixed x y hp
  change |(P x y * (1 + U y x ^ 2) - R x y * U x y * U y x) / d^3| ≤ 259
  have hd : 0 < d := by linarith
  rw [abs_div, abs_of_pos (pow_pos hd 3), div_le_iff₀ (pow_pos hd 3)]
  exact (abs_sub _ _).trans (by linarith)

lemma notLip (L δ : ℝ) (_ : 0 < L) (hδ : 0 < δ) :
    ∃ y : ℝ, 0 < y ∧ y < δ ∧ L * y < |U 0 y - U 0 0| := by
  obtain ⟨y,hy,hsmall⟩ := exists_between (lt_min hδ (exp_pos (-L / 2)))
  obtain ⟨hyδ,hyL⟩ := lt_min_iff.mp hsmall
  refine ⟨y,hy,hyδ,?_⟩
  have he : log y < -L / 2 := (log_lt_iff_lt_exp hy).mpr hyL
  have hh : L < |log (y^2)| := by
    rw [log_pow]
    norm_num
    linarith [neg_le_abs (log y)]
  simpa [U, D, abs_mul, abs_of_pos hy, mul_comm] using mul_lt_mul_of_pos_left hh hy

end
end Graph394033

open Graph394033

theorem OMA.solution : type_of% @OMA.S_mo_394033.main := by
  refine ⟨F, U, fun x y => U y x, 259, contU, contU.comp continuous_swap, ?_, notLip⟩
  intro x y
  obtain ⟨c,hc,hc'⟩ := fluxBound x y
  obtain ⟨b,hb,hb'⟩ := fluxBound y x
  refine ⟨derivF x y, ?_, c, b, hc, hb, hc', hb'⟩
  have hs : F x = fun t => F t x := by
    ext t
    rw [F, F, swapD, mul_comm x t]
  rw [hs]
  exact derivF y x

