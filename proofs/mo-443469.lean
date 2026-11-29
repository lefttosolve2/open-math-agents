import OMAStatements.S_mo_443469
import Mathlib

/-!
Both directions follow from one induction on `n`. If `f^(n+1)` has a sign on
`[x, x + (n+1) h]`, then `f^(n)` is monotone there, so `g = Δ_h f`, whose `n`-th derivative is
`f^(n) (· + h) - f^(n)`, has `g^(n)` of that sign on `[x, x + n h]`, and
`Δ_h^(n+1) f = Δ_h^n g`. The nonnegative version gives the forward implication. For the converse,
if `f^(n) (x) < 0` then `f^(n) < 0` near `x` by continuity, and the strict version with a
small step `h` gives `Δ_h^n f (x) < 0`. This is the argument of the answer on the question.
-/

namespace OMA.P443469

open Set

lemma iter_g (n : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (h y : ℝ) :
    iteratedDeriv n (fwdDiff h f) y = iteratedDeriv n f (y + h) - iteratedDeriv n f y := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => f (z + h)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have e : fwdDiff h f = fun z => f (z + h) - f z := rfl
  rw [e, iteratedDeriv_fun_sub ((h1.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)]
  rw [iteratedDeriv_comp_add_const]

lemma smooth_g (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (h : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fwdDiff h f) :=
  (hf.comp (contDiff_id.add contDiff_const)).sub hf

lemma nonneg_aux : ∀ (n : ℕ) (f : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
    ∀ x h : ℝ, 0 < h → (∀ y ∈ Icc x (x + n * h), 0 ≤ iteratedDeriv n f y) →
      0 ≤ (fwdDiff h)^[n] f x := by
  intro n
  induction n with
  | zero =>
    intro f _ x h _ hy
    simpa using hy x ⟨le_refl _, by simp⟩
  | succ n ih =>
    intro f hf x h hh hy
    rw [Function.iterate_succ_apply]
    apply ih _ (smooth_g f hf h) x h hh
    intro y hy'
    rw [iter_g n f hf h y]
    have hmono : MonotoneOn (iteratedDeriv n f) (Icc x (x + (n + 1 : ℕ) * h)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact (hf.continuous_iteratedDeriv n (by exact_mod_cast le_top)).continuousOn
      · exact (hf.differentiable_iteratedDeriv n
          (by exact_mod_cast WithTop.coe_lt_top _)).differentiableOn
      · intro z hz
        rw [← iteratedDeriv_succ]
        exact hy z (interior_subset hz)
    have hn : ((n + 1 : ℕ) : ℝ) * h = n * h + h := by push_cast; ring
    have m1 : y ∈ Icc x (x + (n + 1 : ℕ) * h) := by
      constructor <;> [exact hy'.1; (rw [hn]; linarith [hy'.2])]
    have m2 : y + h ∈ Icc x (x + (n + 1 : ℕ) * h) := by
      constructor <;> [linarith [hy'.1]; (rw [hn]; linarith [hy'.2])]
    have := hmono m1 m2 (by linarith)
    linarith

lemma neg_aux : ∀ (n : ℕ) (f : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
    ∀ x h : ℝ, 0 < h → (∀ y ∈ Icc x (x + n * h), iteratedDeriv n f y < 0) →
      (fwdDiff h)^[n] f x < 0 := by
  intro n
  induction n with
  | zero =>
    intro f _ x h _ hy
    simpa using hy x ⟨le_refl _, by simp⟩
  | succ n ih =>
    intro f hf x h hh hy
    rw [Function.iterate_succ_apply]
    apply ih _ (smooth_g f hf h) x h hh
    intro y hy'
    rw [iter_g n f hf h y]
    have hanti : StrictAntiOn (iteratedDeriv n f) (Icc x (x + (n + 1 : ℕ) * h)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · exact (hf.continuous_iteratedDeriv n (by exact_mod_cast le_top)).continuousOn
      · intro z hz
        rw [← iteratedDeriv_succ]
        exact hy z (interior_subset hz)
    have hn : ((n + 1 : ℕ) : ℝ) * h = n * h + h := by push_cast; ring
    have m1 : y ∈ Icc x (x + (n + 1 : ℕ) * h) := by
      constructor <;> [exact hy'.1; (rw [hn]; linarith [hy'.2])]
    have m2 : y + h ∈ Icc x (x + (n + 1 : ℕ) * h) := by
      constructor <;> [linarith [hy'.1]; (rw [hn]; linarith [hy'.2])]
    have := hanti m1 m2 (by linarith)
    linarith

end OMA.P443469

open OMA.P443469 in
theorem OMA.solution : type_of% @OMA.S_mo_443469.main := by
  intro n f hf
  constructor
  · intro hpos h hh x
    exact nonneg_aux n f hf x h hh (fun y _ => hpos y)
  · intro hdiff x
    by_contra hx'
    have hx := not_le.mp hx'
    have hc := hf.continuous_iteratedDeriv n (by exact_mod_cast le_top)
    have hev : ∀ᶠ y in nhds x, iteratedDeriv n f y < 0 :=
      (hc.tendsto x).eventually (gt_mem_nhds hx)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set h : ℝ := ε / (n + 1) with hdef
    have hh : 0 < h := by positivity
    have hnh : (n : ℝ) * h < ε := by
      rw [hdef, mul_div_assoc']
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have := neg_aux n f hf x h hh (by
      intro y hy
      apply hball
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2])
    linarith [hdiff h hh x]
