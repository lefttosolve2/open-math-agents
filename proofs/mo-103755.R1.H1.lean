import OMAReductions.R_mo_103755_R1
import Mathlib

/-!
# Existence of canonical Wiener measure on `C(ℝ≥0, ℝ)`

Proves `OMA.R_mo_103755_R1.H1`: there exists a measure `W : Measure Paths` (`Paths = C(ℝ≥0, ℝ)`)
satisfying `wiener W` (i.e. `IsBrownianReal (fun t w => w t) W`).

We construct Brownian motion via the Lévy–Ciesielski Schauder series over an infinite i.i.d.
standard Gaussian product space `Measure.infinitePi (fun _ : ℕ × Idx => gaussianReal 0 1)`,
prove the dyadic covariance identity purely algebraically via the parallelogram law, obtain
almost-sure uniform convergence on every compact interval via the exponential moment bound and
Borel–Cantelli, prove Borel measurability of the path map into `C(ℝ≥0, ℝ)` from pointwise
measurability via the compact-open subbasis, and identify all finite-dimensional distributions
via `Measure.ext_of_charFun`.
-/

namespace MO103755H1Proof

open Set Filter MeasureTheory ProbabilityTheory OMA.S_mo_103755
open scoped ENNReal NNReal Topology

noncomputable section

-- ### 1. Borel measurability into `Paths = C(ℝ≥0, ℝ)` from pointwise measurability

private lemma measurable_paths_of_eval {α : Type*} [MeasurableSpace α]
    (Φ : α → Paths) (hΦ : ∀ t : ℝ≥0, Measurable (fun a => Φ a t)) :
    Measurable Φ := by
  have hgen : pathMeasurable =
      MeasurableSpace.generateFrom
        (image2 (fun K U ↦ {f : Paths | MapsTo f K U}) {K | IsCompact K} {U | IsOpen U}) :=
    borel_eq_generateFrom_of_subbasis ContinuousMap.compactOpen_eq
  rw [measurable_iff_comap_le, hgen, MeasurableSpace.comap_generateFrom]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨_, ⟨K, hK, U, hU, rfl⟩, rfl⟩
  have hK' : IsCompact K := hK
  have hU' : IsOpen U := hU
  by_cases hUuniv : U = univ
  · subst hUuniv
    convert MeasurableSet.univ
    ext a
    simp [MapsTo]
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro h; exact hUuniv (compl_empty_iff.mp h))
    have hUc_closed : IsClosed Uᶜ := hU'.isClosed_compl
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
    let C : ℕ → Set ℝ := fun n => {x : ℝ | 1 / ((n : ℝ) + 1) ≤ Metric.infDist x Uᶜ}
    let V : ℕ → Set ℝ := fun n => {x : ℝ | 1 / ((n : ℝ) + 1) < Metric.infDist x Uᶜ}
    have hC_closed : ∀ n, IsClosed (C n) := fun n =>
      isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have hV_open : ∀ n, IsOpen (V n) := fun n =>
      isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have hC_sub_U : ∀ n, C n ⊆ U := by
      intro n x hx
      have hpos : 0 < Metric.infDist x Uᶜ := lt_of_lt_of_le (by positivity) hx
      by_contra hxU
      have hmem : x ∈ Uᶜ := hxU
      have := Metric.infDist_zero_of_mem hmem
      linarith
    have hU_sub_iUnion : U ⊆ ⋃ n : ℕ, V n := by
      intro x hx
      have hpos : 0 < Metric.infDist x Uᶜ :=
        (hUc_closed.notMem_iff_infDist_pos hUc_ne).mp (by simpa using hx)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact mem_iUnion.mpr ⟨n, hn⟩
    have hpre : Φ ⁻¹' {f : Paths | MapsTo f K U} =
        ⋃ n : ℕ, ⋂ t ∈ D, {a : α | Φ a t.val ∈ C n} := by
      ext a
      simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, mem_iInter]
      constructor
      · intro hmaps
        have hcomp : IsCompact (Φ a '' K) := hK'.image (Φ a).continuous
        have hcov : Φ a '' K ⊆ ⋃ n : ℕ, V n :=
          (image_subset_iff.mpr hmaps).trans hU_sub_iUnion
        obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover V hV_open hcov
        let N := F.sup id
        refine ⟨N, fun t _ => ?_⟩
        have hmem : Φ a t.val ∈ ⋃ i ∈ F, V i := hF (mem_image_of_mem (Φ a) t.property)
        simp only [mem_iUnion] at hmem
        obtain ⟨i, hiF, hVi⟩ := hmem
        have hiN : i ≤ N := Finset.le_sup (f := id) hiF
        have hle : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (i : ℝ) ≤ N := by exact_mod_cast hiN
          linarith
        exact le_trans hle (le_of_lt hVi)
      · rintro ⟨n, hn⟩ t ht
        have hcont : Continuous (fun s : K => Φ a s.val) :=
          (Φ a).continuous.comp continuous_subtype_val
        have hclosed_pre : IsClosed {s : K | Φ a s.val ∈ C n} :=
          (hC_closed n).preimage hcont
        have hsub : D ⊆ {s : K | Φ a s.val ∈ C n} := fun s hs => hn s hs
        have hmem_all : (⟨t, ht⟩ : K) ∈ {s : K | Φ a s.val ∈ C n} := by
          have := hD_dense.closure_eq
          have hcl : closure D ⊆ {s : K | Φ a s.val ∈ C n} :=
            closure_minimal hsub hclosed_pre
          exact hcl (by rw [this]; trivial)
        exact hC_sub_U n hmem_all
    rw [hpre]
    exact MeasurableSet.iUnion fun n =>
      MeasurableSet.biInter hD_cnt fun t _ => (hC_closed n).measurableSet.preimage (hΦ t.val)

-- ### 2. Clamped ramp and Schauder hat functions with algebraic parallelogram covariance

private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

private lemma clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _
private lemma clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le (by norm_num) (min_le_left _ _)

private lemma clamp01_of_nonpos {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01
  have : min 1 x ≤ 0 := le_trans (min_le_right _ _) hx
  exact max_eq_left this

private lemma clamp01_of_one_le {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01
  rw [min_eq_left hx, max_eq_right (by norm_num)]

private lemma clamp01_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

private lemma clamp01_mono {x y : ℝ} (h : x ≤ y) : clamp01 x ≤ clamp01 y :=
  max_le_max_left 0 (min_le_min_left 1 h)

private lemma clamp01_split (u : ℝ) :
    clamp01 u = (clamp01 (2 * u) + clamp01 (2 * u - 1)) / 2 := by
  by_cases h0 : u ≤ 0
  · rw [clamp01_of_nonpos h0, clamp01_of_nonpos (by linarith), clamp01_of_nonpos (by linarith)]
    ring
  · by_cases h1 : u ≤ 1 / 2
    · rw [clamp01_of_mem (by linarith) (by linarith),
        clamp01_of_mem (by linarith) (by linarith),
        clamp01_of_nonpos (by linarith)]
      ring
    · by_cases h2 : u ≤ 1
      · rw [clamp01_of_mem (by linarith) h2,
          clamp01_of_one_le (by linarith),
          clamp01_of_mem (by linarith) (by linarith)]
        ring
      · rw [clamp01_of_one_le (by linarith),
          clamp01_of_one_le (by linarith),
          clamp01_of_one_le (by linarith)]
        ring

private lemma clamp01_diff_bounds (u : ℝ) :
    0 ≤ clamp01 (2 * u) - clamp01 (2 * u - 1) ∧
    clamp01 (2 * u) - clamp01 (2 * u - 1) ≤ 1 := by
  constructor
  · have := clamp01_mono (show 2 * u - 1 ≤ 2 * u by linarith)
    linarith
  · have h1 := clamp01_le_one (2 * u)
    have h2 := clamp01_nonneg (2 * u - 1)
    linarith

private lemma clamp01_diff_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    clamp01 (2 * u) - clamp01 (2 * u - 1) = 0 := by
  rw [clamp01_of_nonpos (by linarith), clamp01_of_nonpos (by linarith), sub_self]

private lemma clamp01_diff_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    clamp01 (2 * u) - clamp01 (2 * u - 1) = 0 := by
  rw [clamp01_of_one_le (by linarith), clamp01_of_one_le (by linarith), sub_self]

private def binFn (k j : ℕ) (t : ℝ) : ℝ :=
  clamp01 ((2 : ℝ) ^ k * t - (j : ℝ))

private def hatFn (k j : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ * (binFn (k + 1) (2 * j) t - binFn (k + 1) (2 * j + 1) t)

private lemma continuous_hatFn (k j : ℕ) : Continuous (hatFn k j) := by
  unfold hatFn binFn
  exact continuous_const.mul ((continuous_clamp01.comp (by fun_prop)).sub
    (continuous_clamp01.comp (by fun_prop)))

private lemma binFn_split (k j : ℕ) (t : ℝ) :
    binFn k j t = (binFn (k + 1) (2 * j) t + binFn (k + 1) (2 * j + 1) t) / 2 := by
  unfold binFn
  have h1 : (2 : ℝ) ^ (k + 1) * t - ((2 * j : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) := by
    push_cast; ring
  have h2 : (2 : ℝ) ^ (k + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1 := by
    push_cast; ring
  rw [h1, h2]
  exact clamp01_split _

private lemma hatFn_nonneg (k j : ℕ) (t : ℝ) : 0 ≤ hatFn k j t := by
  unfold hatFn binFn
  have h1 : (2 : ℝ) ^ (k + 1) * t - ((2 * j : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) := by
    push_cast; ring
  have h2 : (2 : ℝ) ^ (k + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1 := by
    push_cast; ring
  rw [h1, h2]
  exact mul_nonneg (by positivity) (clamp01_diff_bounds _).1

private lemma hatFn_le (k j : ℕ) (t : ℝ) : hatFn k j t ≤ (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
  unfold hatFn binFn
  have h1 : (2 : ℝ) ^ (k + 1) * t - ((2 * j : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) := by
    push_cast; ring
  have h2 : (2 : ℝ) ^ (k + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1 := by
    push_cast; ring
  rw [h1, h2]
  calc (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ * (clamp01 (2 * ((2 : ℝ) ^ k * t - (j : ℝ))) -
        clamp01 (2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1))
      ≤ (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (clamp01_diff_bounds _).2 (by positivity)
    _ = _ := mul_one _

private lemma hatFn_eq_zero_of_le {k j : ℕ} {t : ℝ} (h : (2 : ℝ) ^ k * t ≤ j) :
    hatFn k j t = 0 := by
  unfold hatFn binFn
  have h1 : (2 : ℝ) ^ (k + 1) * t - ((2 * j : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) := by
    push_cast; ring
  have h2 : (2 : ℝ) ^ (k + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1 := by
    push_cast; ring
  rw [h1, h2, clamp01_diff_zero_of_nonpos (by linarith), mul_zero]

private lemma hatFn_eq_zero_of_ge {k j : ℕ} {t : ℝ} (h : (j : ℝ) + 1 ≤ (2 : ℝ) ^ k * t) :
    hatFn k j t = 0 := by
  unfold hatFn binFn
  have h1 : (2 : ℝ) ^ (k + 1) * t - ((2 * j : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) := by
    push_cast; ring
  have h2 : (2 : ℝ) ^ (k + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1 := by
    push_cast; ring
  rw [h1, h2, clamp01_diff_zero_of_one_le (by linarith), mul_zero]

private lemma hatFn_disjoint {k : ℕ} {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (t : ℝ) :
    hatFn k j₁ t = 0 ∨ hatFn k j₂ t = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    by_cases ht : (2 : ℝ) ^ k * t ≤ (j₂ : ℝ)
    · exact Or.inr (hatFn_eq_zero_of_le ht)
    · exact Or.inl (hatFn_eq_zero_of_ge (by linarith))
  · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
    by_cases ht : (2 : ℝ) ^ k * t ≤ (j₁ : ℝ)
    · exact Or.inl (hatFn_eq_zero_of_le ht)
    · exact Or.inr (hatFn_eq_zero_of_ge (by linarith))

private lemma sum_hatFn_abs_le (k : ℕ) (c : Fin (2 ^ k) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ j, |c j| ≤ B) (t : ℝ) :
    |∑ j : Fin (2 ^ k), c j * hatFn k j.val t| ≤ B * (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
  by_cases hex : ∃ j₀ : Fin (2 ^ k), hatFn k j₀.val t ≠ 0
  · rcases hex with ⟨j₀, hj₀⟩
    have hsum : ∑ j : Fin (2 ^ k), c j * hatFn k j.val t = c j₀ * hatFn k j₀.val t := by
      rw [Finset.sum_eq_single j₀]
      · intro j _ hne
        have hval : j.val ≠ j₀.val := fun h => hne (Fin.ext h)
        rcases hatFn_disjoint (k := k) hval t with h0 | h0
        · rw [h0, mul_zero]
        · exact absurd h0 hj₀
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hsum, abs_mul, abs_of_nonneg (hatFn_nonneg k j₀.val t)]
    exact mul_le_mul (hc j₀) (hatFn_le k j₀.val t) (hatFn_nonneg k j₀.val t) hB
  · push Not at hex
    have hsum : ∑ j : Fin (2 ^ k), c j * hatFn k j.val t = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hex j, mul_zero]
    rw [hsum, abs_zero]
    positivity

private lemma parallelogram_step (k j : ℕ) (s t : ℝ) :
    ((2 : ℝ) ^ k)⁻¹ * (binFn k j s * binFn k j t) + hatFn k j s * hatFn k j t =
      ((2 : ℝ) ^ (k + 1))⁻¹ *
        (binFn (k + 1) (2 * j) s * binFn (k + 1) (2 * j) t +
         binFn (k + 1) (2 * j + 1) s * binFn (k + 1) (2 * j + 1) t) := by
  rw [binFn_split k j s, binFn_split k j t]
  unfold hatFn
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsq : Real.sqrt ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ k := Real.sq_sqrt h2k.le
  have hne : Real.sqrt ((2 : ℝ) ^ k) ≠ 0 := (Real.sqrt_pos.mpr h2k).ne'
  set a := binFn (k + 1) (2 * j) s
  set b := binFn (k + 1) (2 * j + 1) s
  set c := binFn (k + 1) (2 * j) t
  set d := binFn (k + 1) (2 * j + 1) t
  have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
  rw [hpow]
  field_simp [h2k.ne', hne]
  rw [hsq]
  ring

private def covPartial (K : ℕ) (s t : ℝ) : ℝ :=
  clamp01 s * clamp01 t +
    ∑ k ∈ Finset.range K, ∑ j : Fin (2 ^ k), hatFn k j.val s * hatFn k j.val t

private lemma covPartial_eq_binSum (K : ℕ) (s t : ℝ) :
    covPartial K s t =
      ((2 : ℝ) ^ K)⁻¹ * ∑ j ∈ Finset.range (2 ^ K), binFn K j s * binFn K j t := by
  induction K with
  | zero =>
    simp [covPartial, binFn]
  | succ K ih =>
    unfold covPartial
    rw [Finset.sum_range_succ, ← add_assoc]
    change covPartial K s t + _ = _
    rw [ih]
    have hfin : ∑ j : Fin (2 ^ K), hatFn K j.val s * hatFn K j.val t =
        ∑ j ∈ Finset.range (2 ^ K), hatFn K j s * hatFn K j t :=
      Fin.sum_univ_eq_sum_range (fun j => hatFn K j s * hatFn K j t) (2 ^ K)
    rw [hfin, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range (2 ^ K),
        ((2 : ℝ) ^ K)⁻¹ * (binFn K j s * binFn K j t) + hatFn K j s * hatFn K j t =
        ((2 : ℝ) ^ (K + 1))⁻¹ *
          (binFn (K + 1) (2 * j) s * binFn (K + 1) (2 * j) t +
           binFn (K + 1) (2 * j + 1) s * binFn (K + 1) (2 * j + 1) t) :=
      fun j _ => parallelogram_step K j s t
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    rw [hpow]
    clear ih hfin hterm hpow
    induction (2 ^ K) with
    | zero => simp
    | succ n ihn =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihn, add_assoc]

private lemma tendsto_covPartial_unit (s t : ℝ) :
    Tendsto (fun K => covPartial K s t) atTop (𝓝 (min (clamp01 s) (clamp01 t))) := by
  wlog hst : s ≤ t generalizing s t
  · have hsymm : ∀ K, covPartial K s t = covPartial K t s := fun K => by
      unfold covPartial
      rw [mul_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hsymm, min_comm (clamp01 s) (clamp01 t)]
    exact this t s (le_of_not_ge hst)
  rw [min_eq_left (clamp01_mono hst)]
  by_cases hs0 : s ≤ 0
  · rw [clamp01_of_nonpos hs0]
    have hzero : ∀ K, covPartial K s t = 0 := fun K => by
      rw [covPartial_eq_binSum]
      have : ∑ j ∈ Finset.range (2 ^ K), binFn K j s * binFn K j t = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hle : (2 : ℝ) ^ K * s - (j : ℝ) ≤ 0 := by
          have h1 : (2 : ℝ) ^ K * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs0
          have h2 : (0 : ℝ) ≤ j := by positivity
          linarith
        simp [binFn, clamp01_of_nonpos hle]
      rw [this, mul_zero]
    simp_rw [hzero]
    exact tendsto_const_nhds
  · by_cases hs1 : 1 ≤ s
    · rw [clamp01_of_one_le hs1]
      have hone : ∀ K, covPartial K s t = 1 := fun K => by
        rw [covPartial_eq_binSum]
        have : ∑ j ∈ Finset.range (2 ^ K), binFn K j s * binFn K j t = (2 : ℝ) ^ K := by
          have h1 : ∀ j ∈ Finset.range (2 ^ K), binFn K j s * binFn K j t = 1 := by
            intro j hj
            have hjlt : j + 1 ≤ 2 ^ K := Finset.mem_range.mp hj
            have hjr : (j : ℝ) + 1 ≤ (2 : ℝ) ^ K := by exact_mod_cast hjlt
            have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
            have hsj : 1 ≤ (2 : ℝ) ^ K * s - (j : ℝ) := by nlinarith
            have htj : 1 ≤ (2 : ℝ) ^ K * t - (j : ℝ) := by nlinarith
            simp [binFn, clamp01_of_one_le hsj, clamp01_of_one_le htj]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          push_cast; rfl
        rw [this, inv_mul_cancel₀ (by positivity)]
      simp_rw [hone]
      exact tendsto_const_nhds
    · have hs_mem : 0 ≤ s ∧ s ≤ 1 := ⟨by linarith, by linarith⟩
      rw [clamp01_of_mem hs_mem.1 hs_mem.2]
      have hbound : ∀ K : ℕ, |covPartial K s t - s| ≤ ((2 : ℝ)⁻¹) ^ K := by
        intro K
        rw [covPartial_eq_binSum]
        set q := ⌊(2 : ℝ) ^ K * s⌋₊
        have hq_le_real : (q : ℝ) ≤ (2 : ℝ) ^ K * s :=
          Nat.floor_le (mul_nonneg (by positivity) hs_mem.1)
        have hq_lt_real : (2 : ℝ) ^ K * s < (q : ℝ) + 1 := Nat.lt_floor_add_one _
        have hq_lt : q < 2 ^ K := by
          have hlt : (2 : ℝ) ^ K * s < (2 : ℝ) ^ K := by
            have : s < 1 := lt_of_not_ge hs1
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ K by positivity]
          have : (q : ℝ) < (2 : ℝ) ^ K := lt_of_le_of_lt hq_le_real hlt
          exact_mod_cast this
        have hlower : (q : ℝ) ≤ ∑ j ∈ Finset.range (2 ^ K), binFn K j s * binFn K j t := by
          calc (q : ℝ) = ∑ j ∈ Finset.range q, (1 : ℝ) := by simp
            _ = ∑ j ∈ Finset.range q, binFn K j s * binFn K j t := by
                apply Finset.sum_congr rfl
                intro j hj
                have hjr : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
                have hsj : 1 ≤ (2 : ℝ) ^ K * s - (j : ℝ) := by linarith
                have htj : 1 ≤ (2 : ℝ) ^ K * t - (j : ℝ) := by
                  have : (2 : ℝ) ^ K * s ≤ (2 : ℝ) ^ K * t :=
                    mul_le_mul_of_nonneg_left hst (by positivity)
                  linarith
                simp [binFn, clamp01_of_one_le hsj, clamp01_of_one_le htj]
            _ ≤ ∑ j ∈ Finset.range (2 ^ K), binFn K j s * binFn K j t := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · exact Finset.range_mono hq_lt.le
                · intro j _ _
                  exact mul_nonneg (clamp01_nonneg _) (clamp01_nonneg _)
        have hupper : ∑ j ∈ Finset.range (2 ^ K), binFn K j s * binFn K j t ≤ (q : ℝ) + 1 := by
          have hsub : ∑ j ∈ Finset.range (2 ^ K), binFn K j s * binFn K j t =
              ∑ j ∈ Finset.range (q + 1), binFn K j s * binFn K j t := by
            symm
            apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hq_lt))
            intro j _ hjnot
            have hge : q + 1 ≤ j := by simpa [Finset.mem_range] using hjnot
            have hger : (q : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hge
            have hsj : (2 : ℝ) ^ K * s - (j : ℝ) ≤ 0 := by linarith
            simp [binFn, clamp01_of_nonpos hsj]
          rw [hsub]
          calc ∑ j ∈ Finset.range (q + 1), binFn K j s * binFn K j t
              ≤ ∑ _j ∈ Finset.range (q + 1), (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro j _
                calc binFn K j s * binFn K j t ≤ 1 * 1 :=
                      mul_le_mul (clamp01_le_one _) (clamp01_le_one _)
                        (clamp01_nonneg _) (by norm_num)
                  _ = 1 := mul_one 1
            _ = (q : ℝ) + 1 := by simp
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
        rw [inv_pow]
        rw [abs_le]
        constructor
        · have h1 : ((2 : ℝ) ^ K)⁻¹ * (q : ℝ) ≤
              ((2 : ℝ) ^ K)⁻¹ * ∑ j ∈ Finset.range (2 ^ K), binFn K j s * binFn K j t :=
            mul_le_mul_of_nonneg_left hlower (by positivity)
          have h2 : s - ((2 : ℝ) ^ K)⁻¹ < ((2 : ℝ) ^ K)⁻¹ * (q : ℝ) := by
            have := mul_lt_mul_of_pos_left hq_lt_real (inv_pos.mpr h2k_pos)
            rw [inv_mul_cancel_left₀ h2k_pos.ne', mul_add, mul_one] at this
            linarith
          linarith
        · have h1 : ((2 : ℝ) ^ K)⁻¹ * ∑ j ∈ Finset.range (2 ^ K), binFn K j s * binFn K j t ≤
              ((2 : ℝ) ^ K)⁻¹ * ((q : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hupper (by positivity)
          have h2 : ((2 : ℝ) ^ K)⁻¹ * ((q : ℝ) + 1) ≤ s + ((2 : ℝ) ^ K)⁻¹ := by
            have := mul_le_mul_of_nonneg_left hq_le_real (inv_nonneg.mpr h2k_pos.le)
            rw [inv_mul_cancel_left₀ h2k_pos.ne'] at this
            rw [mul_add, mul_one]
            linarith
          linarith
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun K => norm_nonneg _) (fun K => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
      simpa [Real.norm_eq_abs] using hbound K

private lemma sum_clamp01_blocks (M : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    ∑ m ∈ Finset.range M, clamp01 (x - (m : ℝ)) = x := by
  induction M generalizing x with
  | zero =>
    have hx0' : x = 0 := by
      have h0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
      linarith
    rw [hx0', Finset.range_zero, Finset.sum_empty]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases hle : x ≤ M
    · rw [ih hx0 hle, clamp01_of_nonpos (by linarith), add_zero]
    · have hMlt : (M : ℝ) ≤ x := le_of_not_ge hle
      have hprev : ∑ m ∈ Finset.range M, clamp01 (x - (m : ℝ)) = (M : ℝ) := by
        have h1 : ∀ m ∈ Finset.range M, clamp01 (x - (m : ℝ)) = 1 := by
          intro m hm
          have hmr : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hm)
          exact clamp01_of_one_le (by linarith)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hlast : clamp01 (x - (M : ℝ)) = x - (M : ℝ) := by
        apply clamp01_of_mem (by linarith)
        have : x ≤ (M : ℝ) + 1 := by push_cast at hxM; linarith
        linarith
      rw [hprev, hlast]
      ring

private lemma sum_min_clamp01_blocks (M : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hsM : s ≤ M) (htM : t ≤ M) :
    ∑ m ∈ Finset.range M, min (clamp01 (s - (m : ℝ))) (clamp01 (t - (m : ℝ))) = min s t := by
  wlog hst : s ≤ t generalizing s t
  · rw [min_comm s t]
    have hswap : ∑ m ∈ Finset.range M, min (clamp01 (s - (m : ℝ))) (clamp01 (t - (m : ℝ))) =
        ∑ m ∈ Finset.range M, min (clamp01 (t - (m : ℝ))) (clamp01 (s - (m : ℝ))) :=
      Finset.sum_congr rfl fun m _ => min_comm _ _
    rw [hswap]
    exact this ht0 hs0 htM hsM (le_of_not_ge hst)
  rw [min_eq_left hst]
  have heq : ∀ m ∈ Finset.range M,
      min (clamp01 (s - (m : ℝ))) (clamp01 (t - (m : ℝ))) = clamp01 (s - (m : ℝ)) :=
    fun m _ => min_eq_left (clamp01_mono (by linarith))
  rw [Finset.sum_congr rfl heq]
  exact sum_clamp01_blocks M hs0 hsM

-- ### 3. Product Gaussian probability space, exponential tail bound, and Borel–Cantelli

private abbrev Idx := Option (Σ k : ℕ, Fin (2 ^ k))
private abbrev Ω := (ℕ × Idx) → ℝ

private def P : Measure Ω :=
  Measure.infinitePi (fun _ : ℕ × Idx => gaussianReal 0 1)

private instance : IsProbabilityMeasure P := by
  unfold P; infer_instance

private lemma hasLaw_coord (q : ℕ × Idx) :
    HasLaw (fun ω : Ω => ω q) (gaussianReal 0 1) P := by
  refine ⟨(measurable_pi_apply q).aemeasurable, ?_⟩
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ × Idx => gaussianReal 0 1) q).map_eq

private lemma iIndepFun_coord : iIndepFun (fun q (ω : Ω) => ω q) P :=
  iIndepFun_infinitePi (P := fun _ : ℕ × Idx => gaussianReal 0 1)
    (X := fun _ x => x) (fun _ => measurable_id)

private lemma gaussian_pos_tail (r : ℝ) :
    gaussianReal 0 1 {x : ℝ | r ≤ x} ≤ ENNReal.ofReal (Real.exp (2 - 2 * r)) := by
  have hint : Integrable (fun x : ℝ => Real.exp (2 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 2
  have hmgf : ∫ x : ℝ, Real.exp (2 * x) ∂gaussianReal 0 1 = Real.exp 2 := by
    have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) 2
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
    convert h using 2
    norm_num
  have hle : ENNReal.ofReal (Real.exp (2 * r)) * gaussianReal 0 1 {x : ℝ | r ≤ x} ≤
      ENNReal.ofReal (Real.exp 2) := by
    calc ENNReal.ofReal (Real.exp (2 * r)) * gaussianReal 0 1 {x : ℝ | r ≤ x}
        ≤ ENNReal.ofReal (Real.exp (2 * r)) *
            gaussianReal 0 1 {x : ℝ | ENNReal.ofReal (Real.exp (2 * r)) ≤
              ENNReal.ofReal (Real.exp (2 * x))} := by
          gcongr
          intro hx
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (2 * x)) ∂gaussianReal 0 1 :=
          mul_meas_ge_le_lintegral₀ (by fun_prop) _
      _ = ENNReal.ofReal (∫ x, Real.exp (2 * x) ∂gaussianReal 0 1) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun x => (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal (Real.exp 2) := by rw [hmgf]
  have hc0 : ENNReal.ofReal (Real.exp (2 * r)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hc_top : ENNReal.ofReal (Real.exp (2 * r)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.mul_le_mul_iff_right hc0 hc_top]
  refine hle.trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

private lemma gaussian_abs_tail (r : ℝ) :
    gaussianReal 0 1 {x : ℝ | r ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (2 - 2 * r)) := by
  have hsub : {x : ℝ | r ≤ |x|} ⊆ {x : ℝ | r ≤ x} ∪ {x : ℝ | r ≤ -x} := by
    intro x hx
    rcases le_or_gt 0 x with h0 | h0
    · exact Or.inl (by simpa [abs_of_nonneg h0] using hx)
    · exact Or.inr (by simpa [abs_of_neg h0] using hx)
  have hneg : gaussianReal 0 1 {x : ℝ | r ≤ -x} = gaussianReal 0 1 {x : ℝ | r ≤ x} := by
    have hmap : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    have hpre : {x : ℝ | r ≤ -x} = Neg.neg ⁻¹' Ici r := rfl
    have hici : {x : ℝ | r ≤ x} = Ici r := rfl
    rw [hpre, hici, ← Measure.map_apply measurable_neg measurableSet_Ici, hmap]
  calc gaussianReal 0 1 {x : ℝ | r ≤ |x|}
      ≤ gaussianReal 0 1 ({x : ℝ | r ≤ x} ∪ {x : ℝ | r ≤ -x}) := measure_mono hsub
    _ ≤ gaussianReal 0 1 {x : ℝ | r ≤ x} + gaussianReal 0 1 {x : ℝ | r ≤ -x} :=
        measure_union_le _ _
    _ = gaussianReal 0 1 {x : ℝ | r ≤ x} + gaussianReal 0 1 {x : ℝ | r ≤ x} := by rw [hneg]
    _ ≤ ENNReal.ofReal (Real.exp (2 - 2 * r)) + ENNReal.ofReal (Real.exp (2 - 2 * r)) :=
        add_le_add (gaussian_pos_tail r) (gaussian_pos_tail r)
    _ = ENNReal.ofReal (2 * Real.exp (2 - 2 * r)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]

private def Bad (m k : ℕ) : Set Ω :=
  ⋃ j : Fin (2 ^ k), {ω : Ω | (k : ℝ) + 1 ≤ |ω (m, (some ⟨k, j⟩ : Idx))|}

private lemma measurableSet_Bad (m k : ℕ) : MeasurableSet (Bad m k) :=
  MeasurableSet.iUnion fun j =>
    measurableSet_le measurable_const (measurable_pi_apply (m, (some ⟨k, j⟩ : Idx))).abs

private lemma measure_Bad_le (m k : ℕ) :
    P (Bad m k) ≤ ENNReal.ofReal (2 * (2 / Real.exp 2) ^ k) := by
  have h1 : P (Bad m k) ≤ ∑ j : Fin (2 ^ k), P {ω : Ω | (k : ℝ) + 1 ≤ |ω (m, (some ⟨k, j⟩ : Idx))|} :=
    measure_iUnion_fintype_le P _
  have h2 : ∀ j : Fin (2 ^ k),
      P {ω : Ω | (k : ℝ) + 1 ≤ |ω (m, (some ⟨k, j⟩ : Idx))|} ≤
        ENNReal.ofReal (2 * Real.exp (2 - 2 * ((k : ℝ) + 1))) := by
    intro j
    have hlaw := (hasLaw_coord (m, (some ⟨k, j⟩ : Idx))).map_eq
    have hpre : {ω : Ω | (k : ℝ) + 1 ≤ |ω (m, (some ⟨k, j⟩ : Idx))|} =
        (fun ω : Ω => ω (m, (some ⟨k, j⟩ : Idx))) ⁻¹' {x : ℝ | (k : ℝ) + 1 ≤ |x|} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply _)
      (measurableSet_le measurable_const measurable_abs), hlaw]
    exact gaussian_abs_tail ((k : ℝ) + 1)
  refine h1.trans ((Finset.sum_le_sum fun j _ => h2 j).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((2 ^ k : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ k) by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_cast]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hexp : Real.exp (2 - 2 * ((k : ℝ) + 1)) = (Real.exp 2)⁻¹ ^ k := by
    rw [show (2 : ℝ) - 2 * ((k : ℝ) + 1) = -((k : ℝ) * 2) by ring,
      Real.exp_neg, Real.exp_nat_mul, inv_pow]
  rw [hexp, div_pow, div_eq_mul_inv, inv_pow]
  ring_nf
  rfl

private def Good : Set Ω :=
  ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k), (Bad m k)ᶜ

private lemma measurableSet_Good : MeasurableSet Good :=
  MeasurableSet.iInter fun m => MeasurableSet.iUnion fun _N =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (measurableSet_Bad m k).compl

private lemma ae_mem_Good : ∀ᵐ ω ∂P, ω ∈ Good := by
  have hratio_lt : 2 / Real.exp 2 < 1 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    rw [div_lt_one (Real.exp_pos 2)]
    linarith
  have hratio_nonneg : (0 : ℝ) ≤ 2 / Real.exp 2 := by positivity
  have hs_real : Summable (fun k : ℕ => 2 * (2 / Real.exp 2) ^ k) :=
    (summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left 2
  have hbc : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ Bad m k := by
    intro m
    apply ae_eventually_notMem
    have hle : ∑' k : ℕ, P (Bad m k) ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (2 / Real.exp 2) ^ k) :=
      ENNReal.tsum_le_tsum (measure_Bad_le m)
    have hfin : ∑' k : ℕ, ENNReal.ofReal (2 * (2 / Real.exp 2) ^ k) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k in atTop, ω ∉ Bad m k := ae_all_iff.mpr hbc
  filter_upwards [hall] with ω hω
  simp only [Good, mem_iInter, mem_iUnion, mem_compl_iff]
  intro m
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
  exact ⟨N, hN⟩

-- ### 4. Continuous Brownian path construction

private def levelTerm (m k : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ∑ j : Fin (2 ^ k), ω (m, some ⟨k, j⟩) * hatFn k j.val ((t : ℝ) - (m : ℝ))

private lemma continuous_levelTerm (m k : ℕ) (ω : Ω) :
    Continuous (levelTerm m k ω) := by
  unfold levelTerm
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_hatFn k j.val).comp
      (NNReal.continuous_coe.sub continuous_const))

private lemma measurable_levelTerm (m k : ℕ) (t : ℝ≥0) :
    Measurable (fun ω : Ω => levelTerm m k ω t) := by
  unfold levelTerm
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_pi_apply (m, (some ⟨k, j⟩ : Idx))).mul_const _

private lemma levelTerm_eq_zero_of_le (m k : ℕ) (ω : Ω) {t : ℝ≥0} (ht : (t : ℝ) ≤ (m : ℝ)) :
    levelTerm m k ω t = 0 := by
  unfold levelTerm
  apply Finset.sum_eq_zero
  intro j _
  have hle : (2 : ℝ) ^ k * ((t : ℝ) - (m : ℝ)) ≤ (j.val : ℝ) := by
    have h1 : (2 : ℝ) ^ k * ((t : ℝ) - (m : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h2 : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
    linarith
  rw [hatFn_eq_zero_of_le hle, mul_zero]

private lemma summable_levelBound :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹) := by
  have hr_nonneg : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
  have hr_lt : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact this
  have hnorm : ‖(Real.sqrt 2)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
    exact hr_lt
  have h1 : Summable (fun k : ℕ => (k : ℝ) * ((Real.sqrt 2)⁻¹) ^ k) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h2 : Summable (fun k : ℕ => ((Real.sqrt 2)⁻¹) ^ k) :=
    summable_geometric_of_lt_one hr_nonneg hr_lt
  have h3 : Summable (fun k : ℕ => (((k : ℝ) + 1) * ((Real.sqrt 2)⁻¹) ^ k) / 2) := by
    have := (h1.add h2).div_const 2
    refine this.congr fun k => by ring
  refine h3.congr fun k => ?_
  have hsq : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [hsq, inv_pow]
  ring

private lemma summable_levelTerm_of_Good {ω : Ω} (hω : ω ∈ Good) (m : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k t, ‖levelTerm m k ω t‖ ≤ u k := by
  simp only [Good, mem_iInter, mem_iUnion, mem_compl_iff] at hω
  obtain ⟨N, hN⟩ := hω m
  let B : ℕ → ℝ := fun k =>
    if N ≤ k then (k : ℝ) + 1
    else (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ k) => |ω (m, some ⟨k, j⟩)|))
  let u : ℕ → ℝ := fun k => B k * (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹
  refine ⟨u, ?_, ?_⟩
  · have hEq : u =ᶠ[atTop] fun k : ℕ => ((k : ℝ) + 1) * (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
      filter_upwards [eventually_ge_atTop N] with k hk
      simp [u, B, hk]
    rw [← Nat.cofinite_eq_atTop] at hEq
    exact summable_levelBound.congr_cofinite hEq.symm
  · intro k t
    rw [Real.norm_eq_abs]
    apply sum_hatFn_abs_le
    · unfold B
      split_ifs
      · positivity
      · exact le_trans (abs_nonneg _)
          (Finset.le_sup' (f := fun j : Fin (2 ^ k) => |ω (m, some ⟨k, j⟩)|)
            (Finset.mem_univ ⟨0, by positivity⟩))
    · intro j
      unfold B
      split_ifs with hk
      · have hnot : ω ∉ Bad m k := hN k hk
        simp only [Bad, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
        exact le_of_lt (hnot j)
      · exact Finset.le_sup' (f := fun j : Fin (2 ^ k) => |ω (m, some ⟨k, j⟩)|) (Finset.mem_univ j)

private def blockPath (m : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ω (m, none) * clamp01 ((t : ℝ) - (m : ℝ)) + ∑' k : ℕ, levelTerm m k ω t

private lemma continuous_blockPath {ω : Ω} (hω : ω ∈ Good) (m : ℕ) :
    Continuous (blockPath m ω) := by
  unfold blockPath
  obtain ⟨u, hu_sum, hu_bound⟩ := summable_levelTerm_of_Good hω m
  have h1 : Continuous (fun t : ℝ≥0 => ω (m, none) * clamp01 ((t : ℝ) - (m : ℝ))) :=
    continuous_const.mul (continuous_clamp01.comp (NNReal.continuous_coe.sub continuous_const))
  have h2 : Continuous (fun t : ℝ≥0 => ∑' k : ℕ, levelTerm m k ω t) :=
    continuous_tsum (fun k => continuous_levelTerm m k ω) hu_sum hu_bound
  exact h1.add h2

private lemma blockPath_eq_zero_of_le (m : ℕ) (ω : Ω) {t : ℝ≥0} (ht : (t : ℝ) ≤ (m : ℝ)) :
    blockPath m ω t = 0 := by
  unfold blockPath
  rw [clamp01_of_nonpos (by linarith), mul_zero, zero_add]
  have h0 : ∀ k, levelTerm m k ω t = 0 := fun k => levelTerm_eq_zero_of_le m k ω ht
  simp [h0]

private lemma measurable_blockPath (m : ℕ) (t : ℝ≥0) :
    Measurable (fun ω : Ω => blockPath m ω t) := by
  unfold blockPath
  have h1 : Measurable (fun ω : Ω => ω (m, none) * clamp01 ((t : ℝ) - (m : ℝ))) :=
    (measurable_pi_apply (m, none)).mul_const _
  have h2 : Measurable (fun ω : Ω => ∑' k : ℕ, levelTerm m k ω t) := by
    exact Measurable.tsum (fun k => measurable_levelTerm m k t)
  exact h1.add h2

private def W_raw (ω : Ω) (t : ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range (⌊(t : ℝ)⌋₊ + 1), blockPath m ω t

private lemma W_raw_eq_sum_range (ω : Ω) (M : ℕ) {t : ℝ≥0} (ht : (t : ℝ) ≤ (M : ℝ)) :
    W_raw ω t = ∑ m ∈ Finset.range M, blockPath m ω t := by
  unfold W_raw
  by_cases hle : ⌊(t : ℝ)⌋₊ + 1 ≤ M
  · apply Finset.sum_subset (Finset.range_mono hle)
    intro m _ hmnot
    have hm : ⌊(t : ℝ)⌋₊ + 1 ≤ m := by simpa [Finset.mem_range] using hmnot
    have htm : (t : ℝ) ≤ (m : ℝ) := by
      have h1 : (t : ℝ) < (⌊(t : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (⌊(t : ℝ)⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact blockPath_eq_zero_of_le m ω htm
  · have hlt : M < ⌊(t : ℝ)⌋₊ + 1 := Nat.lt_of_not_ge hle
    have hfloor_le : ⌊(t : ℝ)⌋₊ ≤ M := Nat.floor_le_of_le ht
    have hfloor_eq : ⌊(t : ℝ)⌋₊ = M := by omega
    rw [hfloor_eq, Finset.sum_range_succ, blockPath_eq_zero_of_le M ω ht, add_zero]

private lemma continuous_W_raw {ω : Ω} (hω : ω ∈ Good) : Continuous (W_raw ω) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let M : ℕ := ⌊(t₀ : ℝ)⌋₊ + 2
  have hlt : (t₀ : ℝ≥0) < (M : ℝ≥0) := by
    have h1 : (t₀ : ℝ) < (⌊(t₀ : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (t₀ : ℝ) < (M : ℝ) := by
      dsimp [M]; push_cast; linarith
    exact_mod_cast h2
  have hcont : Continuous (fun t : ℝ≥0 => ∑ m ∈ Finset.range M, blockPath m ω t) :=
    continuous_finsetSum _ fun m _ => continuous_blockPath hω m
  have hev : W_raw ω =ᶠ[𝓝 t₀] fun t : ℝ≥0 => ∑ m ∈ Finset.range M, blockPath m ω t := by
    filter_upwards [eventually_lt_nhds hlt] with t ht
    exact W_raw_eq_sum_range ω M (by exact_mod_cast ht.le)
  exact hcont.continuousAt.congr hev.symm

open Classical in
private def W_path (ω : Ω) : Paths :=
  if h : ω ∈ Good then ⟨W_raw ω, continuous_W_raw h⟩ else 0

private lemma W_path_apply_of_Good {ω : Ω} (hω : ω ∈ Good) (t : ℝ≥0) :
    W_path ω t = W_raw ω t := by
  classical
  simp [W_path, hω]

private lemma measurable_W_path : Measurable W_path := by
  classical
  apply measurable_paths_of_eval
  intro t
  have hraw : Measurable (fun ω : Ω => W_raw ω t) := by
    unfold W_raw
    exact Finset.measurable_sum _ fun m _ => measurable_blockPath m t
  have heq : (fun ω : Ω => W_path ω t) =
      fun ω => if ω ∈ Good then W_raw ω t else 0 := by
    funext ω
    by_cases h : ω ∈ Good <;> simp [W_path, h]
  rw [heq]
  exact hraw.ite measurableSet_Good measurable_const

-- ### 5. Finite-dimensional Gaussian laws via `Measure.ext_of_charFun`

private def finIdx (M K : ℕ) : Finset (ℕ × Idx) :=
  (Finset.range M) ×ˢ
    (insert (none : Idx)
      ((Finset.range K).biUnion fun k =>
        Finset.univ.image fun j : Fin (2 ^ k) => (some ⟨k, j⟩ : Idx)))

private def basisVal (q : ℕ × Idx) (t : ℝ≥0) : ℝ :=
  match q.2 with
  | none => clamp01 ((t : ℝ) - (q.1 : ℝ))
  | some ⟨k, j⟩ => hatFn k j.val ((t : ℝ) - (q.1 : ℝ))

private def approx (M K : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ∑ q ∈ finIdx M K, basisVal q t * ω q

private lemma approx_eq_sum (M K : ℕ) (ω : Ω) (t : ℝ≥0) :
    approx M K ω t = ∑ m ∈ Finset.range M,
      (ω (m, none) * clamp01 ((t : ℝ) - (m : ℝ)) +
        ∑ k ∈ Finset.range K, levelTerm m k ω t) := by
  unfold approx finIdx
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro m _
  have hnotmem : (none : Idx) ∉ (Finset.range K).biUnion (fun k =>
      Finset.univ.image fun j : Fin (2 ^ k) => (some ⟨k, j⟩ : Idx)) := by
    simp
  rw [Finset.sum_insert hnotmem]
  congr 1
  · simp [basisVal, mul_comm]
  · rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_image]
      · unfold levelTerm
        apply Finset.sum_congr rfl
        intro j _
        simp [basisVal, mul_comm]
      · intro j₁ _ j₂ _ heq
        injection heq with hsig
        exact eq_of_heq (Sigma.ext_iff.mp hsig).2
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨j₁, rfl⟩
      rcases hx2 with ⟨j₂, hEq⟩
      injection hEq with hsig
      exact hne (Sigma.ext_iff.mp hsig).1.symm

private lemma sum_basisVal_mul (M K : ℕ) (s t : ℝ≥0) :
    ∑ q ∈ finIdx M K, basisVal q s * basisVal q t =
      ∑ m ∈ Finset.range M, covPartial K ((s : ℝ) - (m : ℝ)) ((t : ℝ) - (m : ℝ)) := by
  unfold finIdx
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro m _
  have hnotmem : (none : Idx) ∉ (Finset.range K).biUnion (fun k =>
      Finset.univ.image fun j : Fin (2 ^ k) => (some ⟨k, j⟩ : Idx)) := by
    simp
  rw [Finset.sum_insert hnotmem]
  unfold covPartial
  congr 1
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j _
      simp [basisVal]
    · intro j₁ _ j₂ _ heq
      injection heq with hsig
      exact eq_of_heq (Sigma.ext_iff.mp hsig).2
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with ⟨j₁, rfl⟩
    rcases hx2 with ⟨j₂, hEq⟩
    injection hEq with hsig
    exact hne (Sigma.ext_iff.mp hsig).1.symm

private lemma tendsto_approx_of_Good {ω : Ω} (hω : ω ∈ Good) (M : ℕ) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ (M : ℝ)) :
    Tendsto (fun K => approx M K ω t) atTop (𝓝 (W_path ω t)) := by
  rw [W_path_apply_of_Good hω, W_raw_eq_sum_range ω M ht]
  simp_rw [approx_eq_sum]
  apply tendsto_finsetSum
  intro m _
  unfold blockPath
  apply tendsto_const_nhds.add
  obtain ⟨u, hu_sum, hu_bound⟩ := summable_levelTerm_of_Good hω m
  have hsum : Summable (fun k => levelTerm m k ω t) :=
    Summable.of_norm_bounded hu_sum (fun k => hu_bound k t)
  exact hsum.hasSum.tendsto_sum_nat

private lemma charFun_linear_comb (S : Finset (ℕ × Idx)) (a : ℕ × Idx → ℝ) :
    ∫ ω : Ω, Complex.exp (((∑ q ∈ S, a q * ω q : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp (-((∑ q ∈ S, (a q) ^ 2 : ℝ) : ℂ) / 2) := by
  have hind : iIndepFun (fun q (ω : Ω) => a q * ω q) P :=
    iIndepFun_coord.comp (fun q x => a q * x) (fun q => measurable_const.mul measurable_id)
  have hmeas : ∀ q ∈ S, Measurable (fun ω : Ω => a q * ω q) :=
    fun q _ => measurable_const.mul (measurable_pi_apply q)
  have hcf := congrFun ((hind.restrict S).charFun_map_fun_finsetSum_eq_prod
    (fun q hq => (hmeas q hq).aemeasurable)) 1
  simp only [Finset.prod_apply] at hcf
  have hlhs : charFun (P.map (fun ω => ∑ q ∈ S, a q * ω q)) 1 =
      ∫ ω : Ω, Complex.exp (((∑ q ∈ S, a q * ω q : ℝ) : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map]
    · simp only [Complex.ofReal_one, one_mul]
    · exact (Finset.measurable_sum S hmeas).aemeasurable
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
  rw [← hlhs, hcf]
  have hterm : ∀ q ∈ S, charFun (P.map (fun ω => a q * ω q)) 1 =
      Complex.exp (-((a q) ^ 2 : ℂ) / 2) := by
    intro q _
    have hcomp : (fun ω : Ω => a q * ω q) = (fun x : ℝ => a q * x) ∘ (fun ω : Ω => ω q) := rfl
    rw [hcomp, ← Measure.map_map (g := fun x : ℝ => a q * x) (f := fun ω : Ω => ω q)
      (by fun_prop) (measurable_pi_apply q),
      (hasLaw_coord q).map_eq, charFun_map_mul, charFun_gaussianReal]
    simp only [mul_one, Complex.ofReal_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub]
    ring_nf
  rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  push_cast
  rfl

private lemma wiener_pushforward : wiener (P.map W_path) := by
  let W : Measure Paths := P.map W_path
  have hprob : IsProbabilityMeasure W := Measure.isProbabilityMeasure_map measurable_W_path.aemeasurable
  refine ⟨⟨fun I => ?_⟩, ae_of_all W (fun w => w.continuous)⟩
  have heval_meas : Measurable (fun (w : Paths) => I.restrict (fun x => w x)) :=
    measurable_pi_lambda _ fun i => (continuous_eval_const i.val).measurable
  refine ⟨heval_meas.aemeasurable, ?_⟩
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  have htoLp_meas : Measurable (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) := by fun_prop
  rw [MeasurableEquiv.coe_toLp, Measure.map_map htoLp_meas heval_meas,
    Measure.map_map (htoLp_meas.comp heval_meas) measurable_W_path,
    (BrownianReal.measurePreserving_toLp_projectiveFamily I).map_eq]
  change Measure.map (fun ω => WithLp.toLp 2 (fun i : I => W_path ω i.val)) P = _
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_multivariateGaussian (BrownianReal.posSemidef_covMatrix I)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  -- Pick M ≥ max I
  let M : ℕ := ⌈(I.sup id : ℝ≥0)⌉₊ + 1
  have hM : ∀ i : I, (i.val : ℝ) ≤ (M : ℝ) := by
    intro i
    have hle : i.val ≤ I.sup id := Finset.le_sup (f := id) i.property
    have hler : (i.val : ℝ) ≤ (I.sup id : ℝ≥0) := by exact_mod_cast hle
    have hceil : ((I.sup id : ℝ≥0) : ℝ) ≤ (⌈(I.sup id : ℝ≥0)⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [M]; push_cast; linarith
  -- LHS as an integral over Ω
  have hlhs_int : charFun (P.map (fun ω => WithLp.toLp 2 (fun i : I => W_path ω i.val))) x =
      ∫ ω : Ω, Complex.exp (((∑ i : I, W_path ω i.val * x i : ℝ) : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply, integral_map]
    · apply integral_congr_ae
      filter_upwards with ω
      congr 2
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    · exact (htoLp_meas.comp (heval_meas.comp measurable_W_path)).aemeasurable
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  rw [hlhs_int]
  -- Finite-level integrals converge to LHS by Dominated Convergence
  have hlim_lhs : Tendsto (fun K : ℕ =>
      ∫ ω : Ω, Complex.exp (((∑ i : I, approx M K ω i.val * x i : ℝ) : ℂ) * Complex.I) ∂P)
      atTop (𝓝 (∫ ω : Ω, Complex.exp (((∑ i : I, W_path ω i.val * x i : ℝ) : ℂ) * Complex.I) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro K
      have hm : Measurable (fun ω : Ω => ∑ i : I, approx M K ω i.val * x i) := by
        apply Finset.measurable_sum
        intro i _
        refine (Finset.measurable_sum _ fun q _ =>
          measurable_const.mul (measurable_pi_apply q)).mul_const _
      exact (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).measurable.comp hm |>.aestronglyMeasurable
    · exact integrable_const 1
    · intro K
      filter_upwards with ω
      rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [ae_mem_Good] with ω hω
      have hsum_t : Tendsto (fun K => ∑ i : I, approx M K ω i.val * x i)
          atTop (𝓝 (∑ i : I, W_path ω i.val * x i)) :=
        tendsto_finsetSum _ fun i _ =>
          (tendsto_approx_of_Good hω M (hM i)).mul_const (x i)
      exact (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto.comp hsum_t
  -- Evaluate each finite-level integral via charFun_linear_comb
  have hval_K : ∀ K : ℕ,
      ∫ ω : Ω, Complex.exp (((∑ i : I, approx M K ω i.val * x i : ℝ) : ℂ) * Complex.I) ∂P =
        Complex.exp (-((∑ i : I, ∑ j : I, x i * x j *
          ∑ m ∈ Finset.range M, covPartial K ((i.val : ℝ) - (m : ℝ)) ((j.val : ℝ) - (m : ℝ)) : ℝ) : ℂ) / 2) := by
    intro K
    let a : ℕ × Idx → ℝ := fun q => ∑ i : I, x i * basisVal q i.val
    have hlin : ∀ ω : Ω, ∑ i : I, approx M K ω i.val * x i = ∑ q ∈ finIdx M K, a q * ω q := by
      intro ω
      unfold approx
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      dsimp [a]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [hlin]
    rw [charFun_linear_comb (finIdx M K) a]
    congr 2
    congr 1
    have hquad : ∑ q ∈ finIdx M K, (a q) ^ 2 =
        ∑ i : I, ∑ j : I, x i * x j * ∑ q ∈ finIdx M K, basisVal q i.val * basisVal q j.val := by
      have h1 : ∀ q ∈ finIdx M K, (a q) ^ 2 =
          ∑ i : I, ∑ j : I, x i * x j * (basisVal q i.val * basisVal q j.val) := by
        intro q _
        dsimp [a]
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum]
    rw [hquad]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sum_basisVal_mul]
  -- Limit of RHS as K → ∞
  have hlim_rhs : Tendsto (fun K : ℕ =>
      Complex.exp (-((∑ i : I, ∑ j : I, x i * x j *
        ∑ m ∈ Finset.range M, covPartial K ((i.val : ℝ) - (m : ℝ)) ((j.val : ℝ) - (m : ℝ)) : ℝ) : ℂ) / 2))
      atTop (𝓝 (Complex.exp (-((x.ofLp ⬝ᵥ (BrownianReal.covMatrix I).mulVec x.ofLp : ℝ) : ℂ) / 2))) := by
    have hcov : Tendsto (fun K : ℕ =>
        ∑ i : I, ∑ j : I, x i * x j *
          ∑ m ∈ Finset.range M, covPartial K ((i.val : ℝ) - (m : ℝ)) ((j.val : ℝ) - (m : ℝ)))
        atTop (𝓝 (x.ofLp ⬝ᵥ (BrownianReal.covMatrix I).mulVec x.ofLp)) := by
      have hquad_eq : x.ofLp ⬝ᵥ (BrownianReal.covMatrix I).mulVec x.ofLp =
          ∑ i : I, ∑ j : I, x i * x j * min (i.val : ℝ) (j.val : ℝ) := by
        simp only [dotProduct, Matrix.mulVec, BrownianReal.covMatrix, Matrix.of_apply,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hquad_eq]
      apply tendsto_finsetSum
      intro i _
      apply tendsto_finsetSum
      intro j _
      have hm_lim : Tendsto (fun K : ℕ =>
          ∑ m ∈ Finset.range M, covPartial K ((i.val : ℝ) - (m : ℝ)) ((j.val : ℝ) - (m : ℝ)))
          atTop (𝓝 (min (i.val : ℝ) (j.val : ℝ))) := by
        rw [← sum_min_clamp01_blocks M i.val.coe_nonneg j.val.coe_nonneg (hM i) (hM j)]
        exact tendsto_finsetSum _ fun m _ =>
          tendsto_covPartial_unit ((i.val : ℝ) - (m : ℝ)) ((j.val : ℝ) - (m : ℝ))
      exact hm_lim.const_mul (x i * x j)
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.neg).div_const 2)).continuousAt.tendsto.comp hcov
  simp_rw [hval_K] at hlim_lhs
  simpa only [neg_div] using tendsto_nhds_unique hlim_lhs hlim_rhs

end

end MO103755H1Proof

theorem OMA.solution : OMA.R_mo_103755_R1.H1 :=
  ⟨MO103755H1Proof.P.map MO103755H1Proof.W_path, MO103755H1Proof.wiener_pushforward⟩
