import OMAReductions.R_Erdos975_erdos_975_R1
import Mathlib

/-! The loss of middle divisor pairs at a moving cutoff can be compensated by a
linear-sized correction. The resulting monotone sequence admits interpolation
between consecutive squares. The first step follows by charging lost pairs to
roots modulo either factor and using the merged root-mean estimate (PR #12578).
The remaining analytic input concerns square cutoffs only. -/

namespace OMA.R_Erdos975_erdos_975_R1_H3_R2

open Finset Real Filter Polynomial
open scoped Topology

def H1 : Prop := ∀ f : ℤ[X], 2 < f.natDegree → Irreducible f → (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) →
    let A := fun N : ℕ => (∑ n ∈ range (N+1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
      (fun p => N < p.1 ∧ N < p.2)).card : ℝ))
    ∃ (E : ℕ → ℝ) (C : ℝ), (∀ n, 0 ≤ E n ∧ E n ≤ C*n) ∧ Monotone (fun n => A n + E n)

def H2 : Prop := ∀ f : ℤ[X], 2 < f.natDegree → Irreducible f → (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) →
    let A := fun N : ℕ => (∑ n ∈ range (N+1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
      (fun p => N < p.1 ∧ N < p.2)).card : ℝ))
    ∃ b : ℝ, Tendsto (fun k : ℕ => A (k^2) / (((k^2 : ℕ) : ℝ)*log (k^2 : ℕ))) atTop (𝓝 b)

theorem square_interpolation (A : ℕ → ℝ) (pos : ∀ n, 0 ≤ A n) (inc : Monotone A) (b : ℝ)
    (grid : Tendsto (fun k : ℕ => A (k^2) / (((k^2 : ℕ) : ℝ)*log (k^2 : ℕ))) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => A n / ((n:ℝ)*log n)) atTop (𝓝 b) := by
  let weight (n : ℕ) : ℝ := n * log n
  change Tendsto (fun k : ℕ => A (k^2) / weight (k^2)) atTop (𝓝 b) at grid
  have weight_pos {n : ℕ} (h : 1 < n) : 0 < weight n := by
    have : (1:ℝ) < n := by exact_mod_cast h
    exact mul_pos (by linarith) (Real.log_pos this)

  have weight_mono {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : weight a ≤ weight b := by
    have h' : (a:ℝ) ≤ b := by exact_mod_cast h
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    exact mul_le_mul h' (Real.log_le_log (by linarith) h') (Real.log_nonneg ha') (by positivity)

  have square_ratio : Tendsto (fun k : ℕ => weight ((k+1)^2) / weight (k^2)) atTop (𝓝 1) := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hl : Tendsto (fun k : ℕ => log ((k:ℝ)+1) / log k) atTop (𝓝 1) := by
      have h := Real.tendsto_log_nat_add_one_sub_log.div_atTop hlog
      have h' := tendsto_const_nhds (x := (1:ℝ)) |>.add h
      rw [add_zero] at h'
      apply h'.congr'
      filter_upwards [eventually_gt_atTop (1:ℕ)] with k hk
      have : 0 < log (k:ℝ) := Real.log_pos (by exact_mod_cast hk)
      dsimp [Function.comp_def]
      field_simp
      ring
    have hr : Tendsto (fun k : ℕ => ((k:ℝ)+1)/k) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
      have h' := (tendsto_const_nhds (x := (1:ℝ))).add h
      rw [add_zero] at h'
      apply h'.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
      have : (k:ℝ) ≠ 0 := by positivity
      field_simp
    have h := (hr.pow 2).mul hl
    simpa only [one_pow,one_mul] using h.congr' (by
      filter_upwards [eventually_gt_atTop (1:ℕ)] with k hk
      simp [weight,Real.log_pow,div_pow]
      ring)

  have ht : Tendsto Nat.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun k =>
    ⟨k^2,fun n hn => Nat.le_sqrt.mpr (by simpa [pow_two] using hn)⟩
  have hl : Tendsto (fun k : ℕ => A (k^2)/weight ((k+1)^2)) atTop (𝓝 b) := by
    have h := grid.div square_ratio one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with k hk
    have ha : 0 < weight (k^2) := weight_pos (by nlinarith)
    dsimp
    field_simp
  have hu : Tendsto (fun k : ℕ => A ((k+1)^2)/weight (k^2)) atTop (𝓝 b) := by
    have h := (grid.comp (tendsto_add_atTop_nat 1)).mul square_ratio
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with k hk
    have hb : 0 < weight ((k+1)^2) := weight_pos (by nlinarith)
    dsimp
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.comp ht) (hu.comp ht)
  · filter_upwards [ht.eventually (eventually_gt_atTop (1:ℕ))] with n hn
    have h₁ := Nat.sqrt_le' n
    have h₂ := (Nat.lt_succ_sqrt' n).le
    dsimp
    exact div_le_div₀ (pos _) (inc h₁) (weight_pos (by nlinarith)) (weight_mono (by nlinarith) h₂)
  · filter_upwards [ht.eventually (eventually_gt_atTop (1:ℕ))] with n hn
    have h₁ := Nat.sqrt_le' n
    have h₂ := (Nat.lt_succ_sqrt' n).le
    dsimp
    exact div_le_div₀ (pos _) (inc h₂) (weight_pos (by nlinarith)) (weight_mono (by nlinarith) h₁)

theorem main : H1 → H2 → OMA.R_Erdos975_erdos_975_R1.H3 := by
  intro hc hs f hd hi he
  let A := fun N : ℕ => (∑ n ∈ range (N+1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
      (fun p => N < p.1 ∧ N < p.2)).card : ℝ))
  obtain ⟨E,C,bound,inc⟩ := hc f hd hi he
  obtain ⟨b,hb⟩ := hs f hd hi he
  change Monotone (fun n => A n + E n) at inc
  change Tendsto (fun k : ℕ => A (k^2) / (((k^2 : ℕ) : ℝ)*log (k^2 : ℕ))) atTop (𝓝 b) at hb
  have err : Tendsto (fun n : ℕ => E n / (n*log n)) atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ => C / log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    apply squeeze_zero' _ _ hu
    · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
      have hn' : (1:ℝ) < n := by exact_mod_cast hn
      exact div_nonneg (bound n).1 (mul_nonneg (by positivity) (log_nonneg hn'.le))
    · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
      have hn' : (1:ℝ) < n := by exact_mod_cast hn
      have hl := Real.log_pos hn'
      rw [div_le_div_iff₀ (by positivity) hl]
      nlinarith [mul_le_mul_of_nonneg_right (bound n).2 hl.le]
  have grid := hb.add (err.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  rw [add_zero] at grid
  have monoLimit := square_interpolation (fun n => A n + E n)
    (fun n => add_nonneg (by dsimp [A]; positivity) (bound n).1) inc b
    (by simpa only [add_div,Function.comp_def] using grid)
  exact ⟨b, by simpa only [A,add_div,sub_zero,add_sub_cancel_right] using monoLimit.sub err⟩

end OMA.R_Erdos975_erdos_975_R1_H3_R2
