import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1
import Mathlib.Tactic

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1 of step NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2

/-!
# Torus compactness, time-shift reduction to `T ≤ 1`, and small/large-data split for periodic 3D Navier–Stokes

The target step `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1.H2` asks for
an a priori sup-norm velocity bound `∃ M, ∀ x, ∀ t ∈ [0, T), ‖v x t‖ ≤ M` for every smooth
`1`-periodic solution `(v, p)` of the 3D Navier–Stokes equations at viscosity `1` on `ℝ³ × [0, T)`.

Inside this reduction we prove unconditionally:
1. **Integer-lattice periodicity & fundamental-domain ball reduction**
   (`isOnePeriodic_zsmul`, `exists_periodic_rep_in_ball`): every `x ∈ ℝ³` has an integer-lattice
   translate `y ∈ Metric.closedBall (0 : ℝ³) 2` such that `f y = f x` for every `1`-periodic
   function `f`.
2. **Compact-slab sup-norm bound** (`periodic_bound_on_compact_slab`): for every `0 ≤ T₁ < T`,
   smoothness on `univ ×ˢ Ico 0 T` and `1`-periodicity unconditionally yield a uniform bound
   `∃ M₀, ∀ x, ∀ t ∈ [0, T₁], ‖v x t‖ ≤ M₀`.
3. **Time-shift invariance of smooth `1`-periodic solutions** (`time_shift_periodic_solution`):
   for every `0 ≤ t₀ < T`, the shifted fields `w x s = v x (s + t₀)`, `q x s = p x (s + t₀)` form a
   smooth `1`-periodic Navier–Stokes solution on `[0, T - t₀)` with smooth divergence-free
   `1`-periodic initial data `v · t₀`.
4. **Unconditional reduction from arbitrary `T > 0` to `0 < T ≤ 1`**: whenever `1 < T`, compactness
   bounds `v` on `[0, T - 1]` and time-shifting by `T - 1` reduces `[T - 1, T)` to `[0, 1)`.

This reduces `H2` cleanly to the short-time horizon `0 < T ≤ 1`, split by initial amplitude:
- `H1`: Unit-ball initial data (`∀ x, ‖u₀ x‖ ≤ 1`) on `0 < T ≤ 1`.
- `H2`: Large initial data (`∃ x, 1 < ‖u₀ x‖`) on `0 < T ≤ 1`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

/-- Short-time (`0 < T ≤ 1`) a priori sup-norm bound for periodic 3D Navier–Stokes with unit-ball
initial data `∀ x, ‖u₀ x‖ ≤ 1`. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ → (∀ x, ‖u₀ x‖ ≤ 1) →
    ∀ T > (0 : ℝ), T ≤ 1 → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

/-- Short-time (`0 < T ≤ 1`) a priori sup-norm bound for periodic 3D Navier–Stokes with large
initial data `∃ x, 1 < ‖u₀ x‖`. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ → (∃ x, 1 < ‖u₀ x‖) →
    ∀ T > (0 : ℝ), T ≤ 1 → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

section Proof

private lemma isOnePeriodic_zsmul {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f)
    (i : Fin 3) (k : ℤ) : ∀ x : ℝ³, f (x + (k : ℝ) • EuclideanSpace.single i 1) = f x := by
  induction k using Int.induction_on with
  | zero =>
    intro x
    simp
  | succ n ih =>
    intro x
    have hadd : x + (((n + 1 : ℤ) : ℝ) • EuclideanSpace.single i 1) =
        (x + ((n : ℤ) : ℝ) • EuclideanSpace.single i 1) + EuclideanSpace.single i 1 := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rw [hadd, hf, ih]
  | pred n ih =>
    intro x
    have hsub : x + (((- (n : ℤ) : ℤ) : ℝ) • EuclideanSpace.single i 1) =
        (x + (((- (n : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single i 1)) + EuclideanSpace.single i 1 := by
      push_cast
      rw [sub_smul, one_smul, add_assoc, sub_add_cancel]
    calc f (x + (((-(n : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single i 1))
        = f ((x + (((-(n : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single i 1)) +
            EuclideanSpace.single i 1) := (hf _ i).symm
      _ = f (x + (((-(n : ℤ) : ℤ) : ℝ) • EuclideanSpace.single i 1)) := by rw [← hsub]
      _ = f x := ih x

private lemma exists_periodic_rep_in_ball (x : ℝ³) :
    ∃ y : ℝ³, y ∈ Metric.closedBall (0 : ℝ³) 2 ∧
      ∀ {α : Sort*} (f : ℝ³ → α), IsOnePeriodic f → f y = f x := by
  let k0 : ℤ := -⌊x 0⌋
  let k1 : ℤ := -⌊x 1⌋
  let k2 : ℤ := -⌊x 2⌋
  let y : ℝ³ := x + (k0 : ℝ) • EuclideanSpace.single 0 1 +
    (k1 : ℝ) • EuclideanSpace.single 1 1 + (k2 : ℝ) • EuclideanSpace.single 2 1
  refine ⟨y, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i : Fin 3, 0 ≤ y i ∧ y i < 1 := by
      intro i
      fin_cases i
      · change 0 ≤ y 0 ∧ y 0 < 1
        have h0 : y 0 = Int.fract (x 0) := by
          simp only [y, k0, k1, k2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
            PiLp.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_eq_mul, mul_one,
            mul_zero, add_zero, Int.cast_neg, Int.fract]
          ring
        rw [h0]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      · change 0 ≤ y 1 ∧ y 1 < 1
        have h1 : y 1 = Int.fract (x 1) := by
          simp only [y, k0, k1, k2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
            PiLp.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_eq_mul, mul_one,
            mul_zero, add_zero, Int.cast_neg, Int.fract]
          ring
        rw [h1]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      · change 0 ≤ y 2 ∧ y 2 < 1
        have h2 : y 2 = Int.fract (x 2) := by
          simp only [y, k0, k1, k2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
            PiLp.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_eq_mul, mul_one,
            mul_zero, add_zero, Int.cast_neg, Int.fract]
          ring
        rw [h2]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hsq : ‖y‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin 3, ‖y i‖ ^ 2 = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2 := by
        simp [Fin.sum_univ_three]
      rw [hsum]
      have hle : ∀ i : Fin 3, ‖y i‖ ^ 2 ≤ 1 := by
        intro i
        have hi := hcoord i
        rw [Real.norm_of_nonneg hi.1]
        nlinarith
      linarith [hle 0, hle 1, hle 2]
    nlinarith [norm_nonneg y]
  · intro α f hf
    dsimp only [y]
    rw [isOnePeriodic_zsmul hf 2 k2, isOnePeriodic_zsmul hf 1 k1, isOnePeriodic_zsmul hf 0 k0]

private lemma periodic_bound_on_compact_slab {T T₁ : ℝ} (hT₁_lt : T₁ < T)
    {v : ℝ³ → ℝ → ℝ³} (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hv_per : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) :
    ∃ M₀ : ℝ, ∀ x : ℝ³, ∀ t ∈ Icc 0 T₁, ‖v x t‖ ≤ M₀ := by
  let K : Set (ℝ³ × ℝ) := Metric.closedBall (0 : ℝ³) 2 ×ˢ Icc 0 T₁
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℝ³) 2).prod isCompact_Icc
  have hK_sub : K ⊆ univ ×ˢ Ico 0 T := by
    rintro ⟨y, t⟩ ⟨_, ht⟩
    exact ⟨mem_univ y, ht.1, lt_of_le_of_lt ht.2 hT₁_lt⟩
  have hK_cont : ContinuousOn (↿v) K := hv_smooth.continuousOn.mono hK_sub
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn hK_cont
  refine ⟨M₀, fun x t ht => ?_⟩
  obtain ⟨y, hy_ball, hy_eq⟩ := exists_periodic_rep_in_ball x
  have hvt : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 hT₁_lt⟩
  have hvy : v y t = v x t := hy_eq (v · t) (hv_per t hvt)
  rw [← hvy]
  exact hM₀ (y, t) ⟨hy_ball, ht⟩

private lemma slice_x_Ico {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {w : ℝ³ → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T))
    {s : ℝ} (hs : s ∈ Ico 0 T) : ContDiff ℝ ∞ (fun x => w x s) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿w) (x, s)) univ :=
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, hs⟩)
  exact contDiffOn_univ.mp this

private lemma time_shift_periodic_solution {T t₀ : ℝ} (ht₀_nn : 0 ≤ t₀) (ht₀_lt : t₀ < T)
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp_smooth : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hv_per : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    (hp_per : ∀ t ∈ Ico 0 T, IsOnePeriodic (p · t)) :
    let w : ℝ³ → ℝ → ℝ³ := fun x s => v x (s + t₀)
    let q : ℝ³ → ℝ → ℝ := fun x s => p x (s + t₀)
    InitialVelocityConditionPeriodic (fun x => v x t₀) ∧
    (∀ x, ∀ s ∈ Ico 0 (T - t₀), derivWithin (w x ·) (Ici 0) s + fderiv ℝ (w · s) x (w x s) =
      Δ (w · s) x - gradient (q · s) x) ∧
    (∀ x, ∀ s ∈ Ico 0 (T - t₀), ∇⬝ (w · s) x = 0) ∧
    (∀ x, w x 0 = v x t₀) ∧
    ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 (T - t₀)) ∧
    ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico 0 (T - t₀)) ∧
    (∀ s ∈ Ico 0 (T - t₀), IsOnePeriodic (w · s)) ∧
    (∀ s ∈ Ico 0 (T - t₀), IsOnePeriodic (q · s)) := by
  intro w q
  have hshift_smooth : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1, z.2 + t₀)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have hshift_maps : MapsTo (fun z : ℝ³ × ℝ => (z.1, z.2 + t₀))
      (univ ×ˢ Ico 0 (T - t₀)) (univ ×ˢ Ico 0 T) := by
    rintro ⟨x, s⟩ ⟨_, hs0, hsT⟩
    exact ⟨mem_univ x, by linarith, by linarith⟩
  have hw_smooth : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 (T - t₀)) :=
    hv_smooth.comp hshift_smooth.contDiffOn hshift_maps
  have hq_smooth : ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico 0 (T - t₀)) :=
    hp_smooth.comp hshift_smooth.contDiffOn hshift_maps
  have ht₀_mem : t₀ ∈ Ico 0 T := ⟨ht₀_nn, ht₀_lt⟩
  have hinit : InitialVelocityConditionPeriodic (fun x => v x t₀) :=
    { div_free := fun x => hdiv x t₀ ht₀_mem
      smooth := slice_x_Ico hv_smooth ht₀_mem
      isOnePeriodic := hv_per t₀ ht₀_mem }
  refine ⟨hinit, ?_, ?_, ?_, hw_smooth, hq_smooth, ?_, ?_⟩
  · intro x s hs
    have hst : s + t₀ ∈ Ico 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hslice_v : ContDiffOn ℝ ∞ (fun u => v x u) (Ico 0 T) :=
      hv_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun u hu => ⟨mem_univ x, hu⟩)
    have hdiff_v : DifferentiableWithinAt ℝ (fun u => v x u) (Ico 0 T) (s + t₀) :=
      (hslice_v.differentiableOn (by simp)) (s + t₀) hst
    have hmem : Ico 0 T ∈ nhdsWithin (s + t₀) (Ici 0) := by
      rw [mem_nhdsWithin]
      exact ⟨Iio T, isOpen_Iio, hst.2, fun u hu => ⟨hu.2, hu.1⟩⟩
    have hhd_v : HasDerivWithinAt (fun u => v x u)
        (derivWithin (fun u => v x u) (Ici 0) (s + t₀)) (Ici 0) (s + t₀) :=
      (hdiff_v.mono_of_mem_nhdsWithin hmem).hasDerivWithinAt
    have hhd_add : HasDerivWithinAt (fun u : ℝ => u + t₀) 1 (Ici 0) s := by
      simpa using (hasDerivWithinAt_id s (Ici 0)).add_const t₀
    have hhd_w := hhd_v.scomp s hhd_add (fun u hu => by
        change 0 ≤ u + t₀
        have hu0 : 0 ≤ u := hu
        linarith)
    have hderiv_eq : derivWithin (w x ·) (Ici 0) s = derivWithin (v x ·) (Ici 0) (s + t₀) := by
      have h1 := hhd_w.derivWithin (uniqueDiffOn_Ici (0 : ℝ) s hs.1)
      rw [one_smul] at h1
      exact h1
    rw [hderiv_eq]
    exact hns x (s + t₀) hst
  · intro x s hs
    exact hdiv x (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro x
    simp [w]
  · intro s hs
    exact hv_per (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    exact hp_per (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma bound_of_short_time (h1 : H1) (h2 : H2)
    {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionPeriodic u₀)
    {T : ℝ} (hT_pos : 0 < T) (hT_le : T ≤ 1)
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hsol : (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) :
    ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M := by
  by_cases hsmall : ∀ x, ‖u₀ x‖ ≤ 1
  · exact h1 u₀ hu₀ hsmall T hT_pos hT_le v p hsol
  · push Not at hsmall
    exact h2 u₀ hu₀ hsmall T hT_pos hT_le v p hsol

end Proof

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1.H2 := by
  intro h1 h2 u₀ hu₀ T hT_pos v p hsol
  by_cases hT_le : T ≤ 1
  · exact bound_of_short_time h1 h2 hu₀ hT_pos hT_le hsol
  · push Not at hT_le
    obtain ⟨hns, hdiv, _, hv_smooth, hp_smooth, hv_per, hp_per⟩ := hsol
    have ht₀_nn : 0 ≤ T - 1 := by linarith
    have ht₀_lt : T - 1 < T := by linarith
    obtain ⟨M₀, hM₀⟩ := periodic_bound_on_compact_slab ht₀_lt hv_smooth hv_per
    obtain ⟨hw₀, hns_w, hdiv_w, hinit_w, hw_smooth, hq_smooth, hw_per, hq_per⟩ :=
      time_shift_periodic_solution ht₀_nn ht₀_lt hns hdiv hv_smooth hp_smooth hv_per hp_per
    have hT_sub : T - (T - 1) = 1 := by ring
    rw [hT_sub] at hns_w hdiv_w hw_smooth hq_smooth hw_per hq_per
    obtain ⟨M₁, hM₁⟩ := bound_of_short_time h1 h2 hw₀ zero_lt_one le_rfl
      ⟨hns_w, hdiv_w, hinit_w, hw_smooth, hq_smooth, hw_per, hq_per⟩
    refine ⟨max M₀ M₁, fun x t ht => ?_⟩
    by_cases hle : t ≤ T - 1
    · exact (hM₀ x t ⟨ht.1, hle⟩).trans (le_max_left _ _)
    · have hs : t - (T - 1) ∈ Ico 0 1 := ⟨by linarith, by linarith [ht.2]⟩
      have hteq : t - (T - 1) + (T - 1) = t := by ring
      have hb := hM₁ x (t - (T - 1)) hs
      rw [hteq] at hb
      exact hb.trans (le_max_right _ _)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1
