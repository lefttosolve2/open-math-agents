import OMAStatements.S_oeis_a400405

namespace OMA.R_oeis_a400405_R1

open OMA.S_oeis_a400405 Filter
open scoped BigOperators Topology

private def sign (i : ℕ) : Bool := decide (signDigit i = 1)

private def step (s : Bool) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + (if s then x.2 else -x.2), x.1)

private noncomputable def radius (x : ℝ × ℝ) : ℝ := |x.1| + |x.2|

private noncomputable def drift (s : Bool) (x : ℝ × ℝ) : ℝ :=
  Real.log (radius (step s x)) - Real.log (radius x)

private noncomputable def orbit (i : ℕ) : ℝ × ℝ := (a (i + 1), a i)

/-- Start at `(1, 0)`, run the first `k` signs and measure the last sign's log increment. -/
private noncomputable def wordDrift (k : ℕ) (w : Fin (k + 1) → Bool) : ℝ :=
  let x := (List.finRange k).foldl (fun x j => step (w j.castSucc) x) (1, 0)
  drift (w (Fin.last k)) x

/-- The `k` signs before index `i`, followed by the sign at `i`.
For `i < k` the missing prefix is padded with the sign at index zero. -/
private def window (k i : ℕ) (j : Fin (k + 1)) : Bool := sign (i + j.val - k)

private noncomputable def blockMean (k : ℕ) (f : (Fin (k + 1) → Bool) → ℝ) : ℝ :=
  (∑ w, f w) / (2 : ℝ) ^ (k + 1)

private noncomputable def windowMean (k : ℕ) (f : (Fin (k + 1) → Bool) → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, f (window k i)) / n

private noncomputable def orbitMean (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, drift (sign i) (orbit i)) / n

private theorem orbit_succ (n : ℕ) : orbit (n + 1) = step (sign n) (orbit n) := by
  change ((a (n + 2) : ℝ), (a (n + 1) : ℝ)) = step (sign n) (orbit n)
  rw [a]
  by_cases h : signDigit n = 1 <;> simp [orbit, step, sign, h]

private theorem step_ne_zero (s : Bool) {x : ℝ × ℝ} (hx : x ≠ (0, 0)) :
    step s x ≠ (0, 0) := by
  intro h
  have h₁ : x.1 = 0 := congrArg Prod.snd h
  have h₂ := congrArg Prod.fst h
  change x.1 + (if s then x.2 else -x.2) = 0 at h₂
  rw [h₁, zero_add] at h₂
  exact hx (Prod.ext h₁ (by cases s <;> simpa using h₂))

private theorem orbit_ne_zero (n : ℕ) : orbit n ≠ (0, 0) := by
  induction n with
  | zero => simp [orbit, a]
  | succ n ih => rw [orbit_succ]; exact step_ne_zero _ ih

private theorem orbit_radius_pos (n : ℕ) : 0 < radius (orbit n) := by
  by_contra! h
  change |(orbit n).1| + |(orbit n).2| ≤ 0 at h
  apply orbit_ne_zero n
  apply Prod.ext
  · change (orbit n).1 = 0
    apply abs_eq_zero.mp
    linarith [abs_nonneg (orbit n).1, abs_nonneg (orbit n).2]
  · change (orbit n).2 = 0
    apply abs_eq_zero.mp
    linarith [abs_nonneg (orbit n).1, abs_nonneg (orbit n).2]

private theorem sum_drift (n : ℕ) :
    (∑ i ∈ Finset.range n, drift (sign i) (orbit i)) = Real.log (radius (orbit n)) := by
  induction n with
  | zero => simp [orbit, radius, a]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [drift, ← orbit_succ]
    ring

/-- Uniformly random finite words calibrate the limiting one-step log growth. -/
def H1 : Prop :=
  ∃ μ : ℝ, 1.1319882487943 ≤ Real.exp μ ∧ Real.exp μ < 1.1319882487944 ∧
    Tendsto (fun k => blockMean k (wordDrift k)) atTop (𝓝 μ)

/-- Fixed-length windows of the deterministic signs are asymptotically uniform. -/
def H2 : Prop :=
  ∀ k (f : (Fin (k + 1) → Bool) → ℝ),
    Tendsto (windowMean k f) atTop (𝓝 (blockMean k f))

/-- Resetting the state at the start of a sufficiently long window changes the
Cesàro mean of the logarithmic increments by arbitrarily little. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ᶠ n : ℕ in atTop,
    |orbitMean n - windowMean k (wordDrift k) n| < ε

/-- The observed coordinate loses at most a subexponential factor relative to the state. -/
def H4 : Prop :=
  Tendsto (fun n : ℕ => (|(a n : ℝ)| / radius (orbit n)) ^ ((1 : ℝ) / n)) atTop (𝓝 1)

theorem tendsto_orbitMean {μ : ℝ}
    (hblocks : Tendsto (fun k => blockMean k (wordDrift k)) atTop (𝓝 μ))
    (hnormal : H2) (hmemory : H3) : Tendsto orbitMean atTop (𝓝 μ) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall : 0 < ε / 3 := by positivity
  obtain ⟨K, hK⟩ := hmemory (ε / 3) hsmall
  obtain ⟨k, hk, hblock⟩ := ((eventually_ge_atTop K).and
    (Metric.tendsto_nhds.mp hblocks (ε / 3) hsmall)).exists
  have hwindows := Metric.tendsto_nhds.mp (hnormal k (wordDrift k)) (ε / 3) hsmall
  rw [Real.dist_eq] at hblock
  filter_upwards [hK k hk, hwindows] with n herr hwindow
  rw [Real.dist_eq] at hwindow ⊢
  let x := orbitMean n
  let y := windowMean k (wordDrift k) n
  let z := blockMean k (wordDrift k)
  change |x - μ| < ε
  change |x - y| < ε / 3 at herr
  change |y - z| < ε / 3 at hwindow
  change |z - μ| < ε / 3 at hblock
  have habs₁ := abs_add_le (x - y) (y - z)
  have habs₂ := abs_add_le ((x - y) + (y - z)) (z - μ)
  rw [show (x - y) + (y - z) + (z - μ) = x - μ by ring] at habs₂
  linarith

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a400405.main := by
  rintro ⟨μ, hlo, hhi, hblocks⟩ hnormal hmemory hprojection
  have hlog : Tendsto (fun n : ℕ => Real.log (radius (orbit n)) / n) atTop (𝓝 μ) := by
    refine (tendsto_orbitMean hblocks hnormal hmemory).congr fun n => ?_
    change (∑ i ∈ Finset.range n, drift (sign i) (orbit i)) / n = _
    rw [sum_drift]
  have hstate : Tendsto (fun n : ℕ => radius (orbit n) ^ ((1 : ℝ) / n))
      atTop (𝓝 (Real.exp μ)) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr fun n => ?_
    change Real.exp (Real.log (radius (orbit n)) / n) = _
    rw [Real.rpow_def_of_pos (orbit_radius_pos n)]
    simp [div_eq_mul_inv]
  have hproduct := hstate.mul hprojection
  simp only [mul_one] at hproduct
  refine ⟨Real.exp μ, hlo, hhi, hproduct.congr fun n => ?_⟩
  change radius (orbit n) ^ ((1 : ℝ) / n) *
    (|(a n : ℝ)| / radius (orbit n)) ^ ((1 : ℝ) / n) = |(a n : ℝ)| ^ ((1 : ℝ) / n)
  have hr := orbit_radius_pos n
  rw [← Real.mul_rpow hr.le (div_nonneg (abs_nonneg _) hr.le)]
  congr 1
  field_simp

end OMA.R_oeis_a400405_R1
