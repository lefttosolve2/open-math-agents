import OMAStatements.S_oeis_a399952
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A399952
-- The second initial row completes the 2 x 2 matrix product. H1 shows
-- that a single coordinate detects its full exponential rate even for
-- adversarial signs, provided that rate exceeds one. H2 is the remaining
-- growth problem for the norm, without any chosen initial direction.
namespace OMA.R_oeis_a399952_R1
open OMA.S_oeis_a399952 Filter Topology

def H1 : Prop :=
  ∀ (f g s : ℕ → ℤ), f 0 = 1 → f 1 = 0 → g 0 = 0 → g 1 = 1 →
    (∀ i, s i = 1 ∨ s i = -1) →
    (∀ i, f (i+2) = f (i+1) + s i * f i) →
    (∀ i, g (i+2) = g (i+1) + s i * g i) →
    ∀ n : ℕ,
      |(f n : ℝ)| + |(f (n+1) : ℝ)| + |(g n : ℝ)| + |(g (n+1) : ℝ)| ≤
      ((n : ℝ) + 3)^2 * max 1 |(g n : ℝ)|

def H2 : Prop :=
  ∃ (c : ℝ) (f : ℕ → ℤ), 1.1319882487943 ≤ c ∧ c < 1.1319882487944 ∧
    f 0 = 1 ∧ f 1 = 0 ∧
    (∀ i, f (i+2) = f (i+1) + (if signDigit i = 1 then f i else -f i)) ∧
    Tendsto (fun n : ℕ =>
      (|(f n : ℝ)| + |(f (n+1) : ℝ)| + |(a n : ℝ)| + |(a (n+1) : ℝ)|) ^
      ((1 : ℝ) / n)) atTop (𝓝 c)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399952.main := by
  rintro h ⟨c, f, lo, hi, f0, f1, hf, ht⟩
  refine ⟨c, lo, hi, ?_⟩
  let s (i : ℕ) : ℤ := if signDigit i = 1 then 1 else -1
  have hs (i) : s i = 1 ∨ s i = -1 := by unfold s; split <;> simp
  have hf' (i) : f (i+2) = f (i+1) + s i * f i := by
    rw [hf]; unfold s; split <;> simp
  have hg (i) : a (i+2) = a (i+1) + s i * a i := by
    rw [a]; unfold s; split <;> simp
  have bd := h f a s f0 f1 rfl rfl hs hf' hg
  let U (n : ℕ) := |(f n : ℝ)| + |(f (n+1) : ℝ)| + |(a n : ℝ)| + |(a (n+1) : ℝ)|
  have tm : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by simp) tendsto_natCast_atTop_atTop
  have tp : Tendsto (fun n : ℕ => (((n : ℝ) + 3)^2) ^ ((1:ℝ)/n)) atTop (𝓝 1) := by
    have hv := (tendsto_rpow_div_mul_add 1 1 (-3) zero_ne_one).comp tm
    have hq := hv.pow 2
    simp only [Function.comp_def,one_mul, add_neg_cancel_right,one_pow] at hq
    refine hq.congr' ?_
    filter_upwards with n
    rw [sq, sq, Real.mul_rpow (by positivity) (by positivity)]
  have hlow : Tendsto (fun n : ℕ => U n ^ ((1:ℝ)/n) /
      (((n:ℝ)+3)^2) ^ ((1:ℝ)/n)) atTop (𝓝 c) := by
    simpa only [div_one, Pi.div_def, U] using ht.div tp one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow ht ?_ ?_
  · filter_upwards [hlow.eventually (lt_mem_nhds (show 1 < c by linarith))] with n hn
    have hv : U n ^ ((1:ℝ)/n) / (((n:ℝ)+3)^2) ^ ((1:ℝ)/n) ≤
        (max 1 |(a n:ℝ)|) ^ ((1:ℝ)/n) := by
      apply (div_le_iff₀ (by positivity : 0 < (((n:ℝ)+3)^2) ^ ((1:ℝ)/n))).mpr
      rw [mul_comm, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by unfold U; positivity) (bd n) (by positivity)
    rcases le_total 1 |(a n:ℝ)| with h1|h1
    · rwa [max_eq_right h1] at hv
    · rw [max_eq_left h1, Real.one_rpow] at hv
      exact False.elim ((not_lt_of_ge hv) hn)
  · filter_upwards with n
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
    have h₁ := abs_nonneg (f n : ℝ)
    have h₂ := abs_nonneg (f (n+1) : ℝ)
    have h₃ := abs_nonneg (a (n+1) : ℝ)
    linarith

end OMA.R_oeis_a399952_R1
