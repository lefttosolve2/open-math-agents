import OMAReductions.R_oeis_a269238_R1
import Mathlib

/-!
Step `oeis-a269238.R1.H1`: replacing `Nat.log 3` by the natural logarithm preserves the
"almost always" inequality.

Two independent ingredients.

* *Pointwise.*  For every `m` we have `Nat.log 3 m ≤ log m`.  Rather than going through
  `Real.logb`, we use the defining property of the integer logarithm: `3 ^ Nat.log 3 m ≤ m`
  (`Nat.pow_log_le_self`).  Taking `Real.log` of that inequality multiplies out to
  `Nat.log 3 m * log 3 ≤ log m`, and since `log 3 > 1` (because `exp 1 < 3`) dividing by `log 3`
  only lowers the right-hand side, giving `Nat.log 3 m ≤ log m`.  Squares of nonnegative reals
  preserve the inequality, so `Q₁ n → Q₂ n` for the two predicates.
* *Densities.*  `AlmostAlways` is a statement about the counting function of a predicate on
  `{1, …, N}`.  If `Q₁ n → Q₂ n` then the counted set of `Q₁` sits inside that of `Q₂`, which in
  turn sits inside `{1, …, N}`; the three counting functions are squeezed between the counting
  function of `Q₁` (whose ratio tends to one by hypothesis) and the constant `1`, so the ratio
  for `Q₂` tends to one as well.
-/

open OMA.S_oeis_a269238

/-- The set of indices `1 ≤ n ≤ N` satisfying `Q`. -/
private def window (Q : ℕ → Prop) (N : ℕ) : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n}

/-- Ratio of the `Q`-indices in `{1, …, N}` to `N`. -/
private noncomputable def density (Q : ℕ → Prop) (N : ℕ) : ℝ :=
  (Set.ncard (window Q N) : ℝ) / N

private lemma natLog3_le_log (m : ℕ) : (Nat.log 3 m : ℝ) ≤ Real.log (m : ℝ) := by
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · have hpow : 3 ^ Nat.log 3 m ≤ m := Nat.pow_log_le_self 3 hm.ne'
    have hcast : (3 : ℝ) ^ Nat.log 3 m ≤ (m : ℝ) := by exact_mod_cast hpow
    have hpos : (0 : ℝ) < (3 : ℝ) ^ Nat.log 3 m := pow_pos (by norm_num) _
    have hlog := Real.log_le_log hpos hcast
    rw [Real.log_pow] at hlog
    have hj : (0 : ℝ) ≤ (Nat.log 3 m : ℝ) := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hsplit : (Nat.log 3 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 3 := by
      rw [le_div_iff₀ (by linarith)]
      simpa [mul_comm] using hlog
    refine hsplit.trans ?_
    rw [div_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_right hm0 hlog3.le

private lemma pointwise (n : ℕ) (h : a n < 4 * Nat.log 3 (e n) ^ 2) :
    (a n : ℝ) < 4 * Real.log (e n : ℝ) ^ 2 := by
  have hcast : (a n : ℝ) < 4 * (Nat.log 3 (e n) : ℝ) ^ 2 := by exact_mod_cast h
  have hlog := natLog3_le_log (e n)
  have hj : (0 : ℝ) ≤ (Nat.log 3 (e n) : ℝ) := Nat.cast_nonneg _
  have hsq : ((Nat.log 3 (e n) : ℝ)) ^ 2 ≤ (Real.log (e n : ℝ)) ^ 2 := by
    nlinarith
  linarith

private lemma density_le_density {Q R : ℕ → Prop} (hQR : ∀ n, Q n → R n) (N : ℕ) :
    density Q N ≤ density R N := by
  have hsub : window Q N ⊆ window R N := by
    rintro n ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hQR n h3⟩
  have hfin : (window R N).Finite := (Set.finite_Icc 1 N).subset fun n hn => ⟨hn.1, hn.2.1⟩
  have hcard : Set.ncard (window Q N) ≤ Set.ncard (window R N) :=
    Set.ncard_le_ncard hsub hfin
  have hcast : (Set.ncard (window Q N) : ℝ) ≤ (Set.ncard (window R N) : ℝ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg N)

private lemma density_le_one (Q : ℕ → Prop) (N : ℕ) : density Q N ≤ 1 := by
  have hsub : window Q N ⊆ Set.Icc 1 N := fun n hn => ⟨hn.1, hn.2.1⟩
  have hcard : Set.ncard (window Q N) ≤ N := by
    calc Set.ncard (window Q N) ≤ Set.ncard (Set.Icc 1 N) := Set.ncard_le_ncard hsub
      _ = N := by simp
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [density]
  · have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [density, div_le_one hN']
    exact_mod_cast hcard

private lemma almostAlways_of_imp {Q R : ℕ → Prop} (hQR : ∀ n, Q n → R n)
    (hQ : AlmostAlways Q) : AlmostAlways R := by
  have hle : ∀ N : ℕ, density Q N ≤ density R N := density_le_density hQR
  have htop : ∀ N : ℕ, density R N ≤ 1 := density_le_one R
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hQ tendsto_const_nhds
    (Filter.Eventually.of_forall hle) (Filter.Eventually.of_forall htop)

theorem OMA.solution : OMA.R_oeis_a269238_R1.H1 := by
  intro h
  exact almostAlways_of_imp pointwise h
