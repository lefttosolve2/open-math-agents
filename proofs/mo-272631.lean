import OMAStatements.S_mo_272631
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter NormedSpace
open scoped Topology NNReal

namespace OMA.S_mo_272631

section FiniteOperators

variable {X : Type*} [Fintype X]

private noncomputable def evaluate (f : X → ℝ) (x : X) :
    ((X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj x).comp (ContinuousLinearMap.apply ℝ (X → ℝ) f)

private theorem evaluate_apply (f : X → ℝ) (x : X) (A : (X → ℝ) →L[ℝ] (X → ℝ)) :
    evaluate f x A = A f x := rfl

private theorem exp_positive_of_positive
    (A : (X → ℝ) →L[ℝ] (X → ℝ))
    (hA : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ A f x)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ exp A f x := by
  have hpow (n : ℕ) : ∀ y, 0 ≤ (A ^ n) f y := by
    induction n with
    | zero => simpa using hf
    | succ n ih => simpa only [pow_succ', mul_apply_eq_comp] using hA _ ih
  have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map (evaluate f x) (evaluate f x).continuous
  refine HasSum.nonneg (fun n => ?_) hs
  change 0 ≤ evaluate f x (((n.factorial : ℝ)⁻¹) • A ^ n)
  rw [map_smul, evaluate_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (hpow n x)

private theorem exp_eval_deriv (A : (X → ℝ) →L[ℝ] (X → ℝ))
    (f : X → ℝ) (x : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A) f x) (exp (t • A) (A f) x) t :=
  (evaluate f x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)

private theorem exp_fixes_of_annihilates
    (A : (X → ℝ) →L[ℝ] (X → ℝ)) (f : X → ℝ) (h : A f = 0) :
    exp A f = f := by
  funext x
  let F (t : ℝ) : ℝ := exp (t • A) f x
  have hD (t : ℝ) : HasDerivAt F 0 t := by
    simpa only [F, h, map_zero, Pi.zero_apply] using exp_eval_deriv A f x t
  have hb : ‖F 1 - F 0‖ ≤ 0 :=
    norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := fun _ => 0)
      (fun t _ => (hD t).hasDerivWithinAt) (fun _ _ => norm_zero.le)
  have hEq : F 1 = F 0 := sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  simpa only [F, one_smul, zero_smul, exp_zero, one_apply_eq_self] using hEq

omit [Fintype X] in
private theorem positive_preserves_bound
    (A : (X → ℝ) →L[ℝ] (X → ℝ))
    (hA : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ A f x)
    (h1 : A (fun _ => 1) = fun _ => 1)
    (f : X → ℝ) (C : ℝ) (hf : ∀ x, |f x| ≤ C) (x : X) :
    |A f x| ≤ C := by
  have hc_eq : (C • (fun _ : X => (1 : ℝ))) = fun _ => C := by
    funext y
    simp [Pi.smul_apply, smul_eq_mul]
  have hc : A (fun _ => C) = fun _ => C := by
    rw [← hc_eq, map_smul, h1]
  have hl := hA (f + fun _ => C) (fun y => by
      have hy := (abs_le.mp (hf y)).1
      change 0 ≤ f y + C
      linarith) x
  have hu := hA ((fun _ => C) - f) (fun y => sub_nonneg.mpr (abs_le.mp (hf y)).2) x
  rw [map_add, hc] at hl
  rw [map_sub, hc] at hu
  exact abs_le.mpr ⟨by simpa [Pi.add_apply, neg_le_iff_add_nonneg] using hl,
    by simpa [Pi.sub_apply] using hu⟩

private theorem exp_add_commuting (A B : (X → ℝ) →L[ℝ] (X → ℝ)) (h : Commute A B) :
    exp (A + B) = exp A * exp B := by
  have hball (C : (X → ℝ) →L[ℝ] (X → ℝ)) :
      C ∈ Metric.eball 0 (expSeries ℝ ((X → ℝ) →L[ℝ] (X → ℝ))).radius := by
    rw [expSeries_radius_eq_top ℝ ((X → ℝ) →L[ℝ] (X → ℝ))]
    exact edist_lt_top _ _
  exact exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h (hball A) (hball B)

end FiniteOperators

section ZeroRange

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem mass_move (η : S → ℕ) (x y : S) : mass (move η x y) = mass η := by
  by_cases hx : η x = 0
  · simp [move, hx]
  · have hle (z : S) : (if z = x then 1 else 0) ≤ η z := by
      by_cases hz : z = x
      · subst z
        simpa using Nat.one_le_iff_ne_zero.mpr hx
      · simp [hz]
    have hsum (u : S) : (∑ z : S, if z = u then 1 else 0) = 1 := by simp
    have hadd :
        (∑ z : S, (η z - (if z = x then 1 else 0))) + (∑ z : S, if z = x then 1 else 0) =
          mass η := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => Nat.sub_add_cancel (hle z)
    simpa only [move, if_neg hx, mass, Finset.sum_add_distrib, hsum y, hsum x] using hadd

private def sectorMove {K : ℕ} (η : Sector S K) (x y : S) : Sector S K :=
  ⟨move η.val x y, (mass_move η.val x y).trans η.property⟩

private noncomputable def sectorGenerator (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0) (K : ℕ) :
    (Sector S K → ℝ) →L[ℝ] (Sector S K → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun f := fun η => ∑ x, ∑ y, (p x y : ℝ) * (g (η.val x) : ℝ) *
          (f (sectorMove η x y) - f η)
      map_add' f h := by
        ext η
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      map_smul' c f := by
        ext η
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring }

private theorem sectorGenerator_apply (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0) {K : ℕ}
    (f : Sector S K → ℝ) (η : Sector S K) :
    sectorGenerator p g K f η =
      ∑ x, ∑ y, (p x y : ℝ) * (g (η.val x) : ℝ) * (f (sectorMove η x y) - f η) := rfl

private theorem sectorGenerator_restrict (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0) {K : ℕ}
    (f : (S → ℕ) → ℝ) (η : Sector S K) :
    sectorGenerator p g K (fun ξ => f ξ.val) η = generator p g f η.val := rfl

private theorem shifted_positive (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0)
    (hp : ∀ x, ∑ y, p x y = 1) (hg : Monotone g) (K : ℕ)
    (f : Sector S K → ℝ) (hf : ∀ η, 0 ≤ f η) (η : Sector S K) :
    0 ≤ (sectorGenerator p g K + ((Fintype.card S : ℝ) * g K) • 1) f η := by
  have hrow (x : S) : (∑ y : S, (p x y : ℝ)) = 1 := by exact_mod_cast hp x
  have hbound : (∑ x : S, (g (η.val x) : ℝ)) ≤ (Fintype.card S : ℝ) * g K := by
    calc
      (∑ x : S, (g (η.val x) : ℝ)) ≤ ∑ _x : S, (g K : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        have hx : η.val x ≤ mass η.val := Finset.single_le_sum
          (f := η.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        exact_mod_cast hg (hx.trans_eq η.property)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have heval : sectorGenerator p g K f η =
      (∑ x, ∑ y, (p x y : ℝ) * (g (η.val x) : ℝ) * f (sectorMove η x y)) -
        (∑ x, (g (η.val x) : ℝ)) * f η := by
    simp only [sectorGenerator_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_mul]
    congr 1
    funext x
    rw [← Finset.sum_mul, ← Finset.sum_mul, hrow x, one_mul]
  change 0 ≤ sectorGenerator p g K f η + ((Fintype.card S : ℝ) * g K) * f η
  rw [heval]
  have hnonneg : 0 ≤ ∑ x, ∑ y, (p x y : ℝ) * (g (η.val x) : ℝ) * f (sectorMove η x y) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (by positivity) (hf _)
  exact le_trans (add_nonneg hnonneg (mul_nonneg (sub_nonneg.mpr hbound) (hf η)))
    (by ring_nf; exact le_rfl)

private noncomputable def sectorEvolve (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0) (K : ℕ) (t : ℝ) :
    (Sector S K → ℝ) →L[ℝ] (Sector S K → ℝ) :=
  exp (t • sectorGenerator p g K)

private theorem sectorEvolve_zero (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0) (K : ℕ) :
    sectorEvolve p g K 0 = 1 := by simp [sectorEvolve]

private theorem sectorEvolve_add (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0) (K : ℕ) (s t : ℝ) :
    sectorEvolve p g K (s + t) = sectorEvolve p g K s * sectorEvolve p g K t := by
  simp only [sectorEvolve, add_smul]
  exact exp_add_commuting _ _ (((Commute.refl _).smul_left s).smul_right t)

private theorem sectorEvolve_one (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0) (K : ℕ) (t : ℝ) :
    sectorEvolve p g K t (fun _ => 1) = fun _ => 1 := by
  apply exp_fixes_of_annihilates
  ext η
  simp [sectorGenerator_apply]

private theorem sectorEvolve_positive (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0)
    (hp : ∀ x, ∑ y, p x y = 1) (hg : Monotone g)
    (K : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (f : Sector S K → ℝ) (hf : ∀ η, 0 ≤ f η) (η : Sector S K) :
    0 ≤ sectorEvolve p g K t f η := by
  let R : ℝ := (Fintype.card S : ℝ) * g K
  let A := sectorGenerator p g K
  have hsplit : t • A = (-(t * R)) • (1 : (Sector S K → ℝ) →L[ℝ] (Sector S K → ℝ)) +
      t • (A + R • 1) := by
    rw [smul_add, smul_smul, add_left_comm, ← add_smul]
    simp
  have hcomm : Commute ((-(t * R)) • (1 : (Sector S K → ℝ) →L[ℝ] (Sector S K → ℝ)))
      (t • (A + R • 1)) :=
    (Commute.one_left _).smul_left _
  have hscalar : exp ((-(t * R)) • (1 : (Sector S K → ℝ) →L[ℝ] (Sector S K → ℝ))) =
      algebraMap ℝ _ (Real.exp (-(t * R))) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm, Real.exp_eq_exp_ℝ]
  have hpos (h : Sector S K → ℝ) (hh : ∀ ξ, 0 ≤ h ξ) (ξ : Sector S K) :
      0 ≤ (t • (A + R • 1)) h ξ :=
    mul_nonneg ht (shifted_positive p g hp hg K h hh ξ)
  have hexp := exp_positive_of_positive _ hpos f hf η
  -- Shifting the diagonal makes every term of the exponential series positive.
  change 0 ≤ exp (t • A) f η
  rw [hsplit, exp_add_commuting _ _ hcomm, hscalar, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  exact mul_nonneg (Real.exp_nonneg _) hexp

private noncomputable def run (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0) (t : ℝ)
    (f : (S → ℕ) → ℝ) (η : S → ℕ) : ℝ :=
  sectorEvolve p g (mass η) t (fun ξ => f ξ.val) ⟨η, rfl⟩

private theorem run_zero (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0) (f : (S → ℕ) → ℝ)
    (η : S → ℕ) : run p g 0 f η = f η := by
  simp [run, sectorEvolve_zero]

private theorem run_deriv (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0) (f : (S → ℕ) → ℝ)
    (η : S → ℕ) (t : ℝ) :
    HasDerivAt (fun s => run p g s f η) (run p g t (generator p g f) η) t := by
  simp only [run, sectorEvolve]
  have hrestrict : sectorGenerator p g (mass η) (fun ξ => f ξ.val) =
      fun ξ => generator p g f ξ.val :=
    funext (sectorGenerator_restrict p g f)
  rw [← hrestrict]
  exact exp_eval_deriv (sectorGenerator p g (mass η)) (fun ξ => f ξ.val) ⟨η, rfl⟩ t

private theorem run_bound (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0)
    (hp : ∀ x, ∑ y, p x y = 1) (hg : Monotone g)
    (f : (S → ℕ) → ℝ) (η : S → ℕ) (t : ℝ) (ht : 0 ≤ t)
    (C : ℝ) (hC : ∀ ξ : Sector S (mass η), |f ξ.val| ≤ C) :
    |run p g t f η| ≤ C :=
  positive_preserves_bound _ (sectorEvolve_positive p g hp hg _ t ht)
    (sectorEvolve_one p g _ t) _ C hC ⟨η, rfl⟩

private theorem run_vanishes (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0)
    (hp : ∀ x, ∑ y, p x y = 1) (hg : Monotone g)
    (f : (S → ℕ) → ℝ) (hf : VanishesAtInfinity f)
    (t : ℝ) (ht : 0 ≤ t) : VanishesAtInfinity (run p g t f) := by
  intro ε hε
  obtain ⟨K, hK⟩ := hf (ε / 2) (by linarith)
  refine ⟨K, fun η hη => lt_of_le_of_lt (run_bound p g hp hg f η t ht (ε / 2) ?_) (by linarith)⟩
  intro ξ
  apply le_of_lt (hK ξ.val _)
  simpa only [ξ.property] using hη

omit [DecidableEq S] in
private theorem uniform_of_pointwise_and_tail
    (u : ℝ → (S → ℕ) → ℝ) (f : (S → ℕ) → ℝ)
    (hpt : ∀ η, Tendsto (fun t => u t η) (𝓝[>] 0) (𝓝 (f η)))
    (htail : ∀ ε > 0, ∃ K : ℕ, ∀ t > 0, ∀ η, K ≤ mass η → |u t η - f η| < ε) :
    UniformAtZero (fun t => u t) f := by
  intro ε hε
  obtain ⟨K, hK⟩ := htail ε hε
  -- Pointwise convergence gives a common time bound on this finite set.
  let embed (η : {η : S → ℕ // mass η < K}) (x : S) : Fin K :=
    ⟨η.val x, lt_of_le_of_lt (Finset.single_le_sum
      (f := η.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)) η.property⟩
  have : Finite {η : S → ℕ // mass η < K} :=
    Finite.of_injective embed fun η ξ h => Subtype.ext
      (funext fun x => congrArg Fin.val (congrFun h x))
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ η : {η : S → ℕ // mass η < K},
      |u t η.val - f η.val| < ε := by
    apply eventually_all.mpr
    intro η
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hpt η.val) ε hε
  obtain ⟨δ, hδ, hδsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  refine ⟨⟨δ, hδ.le⟩, hδ, fun t ht htd η => ?_⟩
  by_cases hη : mass η < K
  · exact (hδsmall ⟨ht, htd⟩) ⟨η, hη⟩
  · exact hK t ht η (le_of_not_gt hη)

omit [Fintype S] [DecidableEq S] in
private theorem pointwise_of_uniform (u : ℝ → (S → ℕ) → ℝ) (f : (S → ℕ) → ℝ)
    (h : UniformAtZero (fun t => u t) f) (η : S → ℕ) :
    Tendsto (fun t => u t η) (𝓝[>] 0) (𝓝 (f η)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := h ε hε
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨(δ : ℝ), hδ, ?_⟩
  intro t ht
  have ht0 : (0 : ℝ) < t := ht.1
  change dist (u t η) (f η) < ε
  rw [Real.dist_eq]
  exact hu ⟨t, ht0.le⟩ ht0 ht.2 η

private theorem run_continuous (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0)
    (hp : ∀ x, ∑ y, p x y = 1) (hg : Monotone g)
    (f : (S → ℕ) → ℝ) (hf : VanishesAtInfinity f) :
    UniformAtZero (fun t => run p g t f) f := by
  refine uniform_of_pointwise_and_tail (fun t => run p g t f) f ?_ ?_
  · intro η
    rw [← run_zero p g f η]
    exact (run_deriv p g f η 0).continuousAt.continuousWithinAt
  · intro ε hε
    obtain ⟨K, hK⟩ := hf (ε / 3) (by linarith)
    refine ⟨K, fun t ht η hη => ?_⟩
    have hb := run_bound p g hp hg f η t ht.le (ε / 3)
      (fun ξ => (hK ξ.val (by simpa only [ξ.property] using hη)).le)
    calc
      |run p g t f η - f η| ≤ |run p g t f η| + |f η| := abs_sub _ _
      _ < ε := by linarith [hK η hη]

private theorem quotient_bound (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0)
    (hp : ∀ x, ∑ y, p x y = 1) (hg : Monotone g)
    (f : (S → ℕ) → ℝ) (η : S → ℕ) (t : ℝ) (ht : 0 < t)
    (C : ℝ) (hC : ∀ ξ : Sector S (mass η), |generator p g f ξ.val| ≤ C) :
    |(run p g t f η - f η) / t| ≤ C := by
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, ← run_zero p g f η]
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := t) (f := fun s => run p g s f η)
    (f' := fun s => run p g s (generator p g f) η)
    (fun s _ => (run_deriv p g f η s).hasDerivWithinAt)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      exact run_bound p g hp hg (generator p g f) η s hs.1 C hC)
    t ⟨ht.le, le_rfl⟩
  simpa only [Real.norm_eq_abs, sub_zero] using hb

private theorem quotient_pointwise (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0)
    (f : (S → ℕ) → ℝ) (η : S → ℕ) :
    Tendsto (fun t : ℝ => (run p g t f η - f η) / t) (𝓝[>] 0)
      (𝓝 (generator p g f η)) := by
  simpa only [run_zero, div_eq_inv_mul, zero_add, smul_eq_mul] using (run_deriv p g f η 0).tendsto_slope_zero_right

private theorem quotient_uniform (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0)
    (hp : ∀ x, ∑ y, p x y = 1) (hg : Monotone g)
    (f : (S → ℕ) → ℝ) (hA : VanishesAtInfinity (generator p g f)) :
    UniformAtZero (fun t η => (run p g t f η - f η) / (t : ℝ)) (generator p g f) := by
  refine uniform_of_pointwise_and_tail (fun t η => (run p g t f η - f η) / t)
    (generator p g f) (quotient_pointwise p g f) ?_
  intro ε hε
  obtain ⟨K, hK⟩ := hA (ε / 3) (by linarith)
  refine ⟨K, fun t ht η hη => ?_⟩
  have hb := quotient_bound p g hp hg f η t ht (ε / 3)
    (fun ξ => (hK ξ.val (by simpa only [ξ.property] using hη)).le)
  calc
    |(run p g t f η - f η) / t - generator p g f η| ≤
        |(run p g t f η - f η) / t| + |generator p g f η| := abs_sub _ _
    _ < ε := by linarith [hK η hη]

private theorem uniform_generator (p : S → S → ℝ≥0) (g : ℕ → ℝ≥0)
    (hp : ∀ x, ∑ y, p x y = 1) (hg : Monotone g)
    (f h : (S → ℕ) → ℝ) (hf : VanishesAtInfinity f)
    (hlim : UniformAtZero (fun t η => (run p g t f η - f η) / (t : ℝ)) h) :
    h = generator p g f ∧ VanishesAtInfinity h := by
  constructor
  · funext η
    exact tendsto_nhds_unique
      (pointwise_of_uniform (fun t η => (run p g t f η - f η) / t) h hlim η)
      (quotient_pointwise p g f η)
  · intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := hlim (ε / 3) (by linarith)
    have hδ' : (0 : ℝ) < (δ : ℝ) := hδ
    let t : ℝ≥0 := ⟨(δ : ℝ) / 2, by positivity⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := by
      change 0 < (δ : ℝ) / 2
      exact div_pos hδ' (by norm_num)
    have htδ : t < δ := by change (δ : ℝ) / 2 < (δ : ℝ); linarith
    have hεt : 0 < ε / 3 * (t : ℝ) / 2 := div_pos (mul_pos (by linarith) ht0) (by norm_num)
    obtain ⟨Kf, hKf⟩ := hf _ hεt
    obtain ⟨Kr, hKr⟩ := run_vanishes p g hp hg f hf t ht0.le _ hεt
    refine ⟨max Kf Kr, fun η hη => ?_⟩
    have h1 := hKf η ((le_max_left _ _).trans hη)
    have h2 := hKr η ((le_max_right _ _).trans hη)
    have hquot : |(run p g t f η - f η) / (t : ℝ)| < ε / 3 := by
      rw [abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
      exact (abs_sub _ _).trans_lt (by linarith)
    have hclose := hsmall t ht0 htδ η
    calc
      |h η| ≤ |(run p g t f η - f η) / (t : ℝ) - h η| +
          |(run p g t f η - f η) / (t : ℝ)| := by
        let q := (run p g t f η - f η) / (t : ℝ)
        simpa only [sub_zero, abs_sub_comm (h η) q] using abs_sub_le (h η) q 0
      _ < ε := by linarith

end ZeroRange
end OMA.S_mo_272631

open OMA.S_mo_272631

theorem OMA.solution : type_of% @OMA.S_mo_272631.main := by
  intro S _ _ G _ site p g hrow _ hmon
  let q : S → S → ℝ≥0 := fun x y => p (site y - site x)
  refine ⟨fun K t => sectorEvolve q g K t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sectorEvolve_zero q g
  · intro K s t
    exact sectorEvolve_add q g K s t
  · intro K t
    exact sectorEvolve_positive q g hrow hmon K t t.coe_nonneg
  · intro K t
    exact sectorEvolve_one q g K t
  · intro f hf
    exact ⟨fun t => run_vanishes q g hrow hmon f hf t t.coe_nonneg,
      run_continuous q g hrow hmon f hf⟩
  · intro f h hf
    constructor
    · exact uniform_generator q g hrow hmon f h hf
    · rintro ⟨rfl, hA⟩
      exact quotient_uniform q g hrow hmon f hA
