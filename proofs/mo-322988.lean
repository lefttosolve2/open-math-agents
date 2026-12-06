import OMAStatements.S_mo_322988
import Mathlib

/-!
# Proof of mo-322988

Proves both parts:
1. Constant window covariance matrix implies Toeplitz symmetry via time-shifting
   by `(k : ℤ) - (i : ℤ)`.
2. A first-order stationary non-Toeplitz process on `Bool` with symmetric
   `±1` marginal law (`X t = if t = 2 then (-Y) else Y` where `Y b = if b then 1 else -1`)
   gives `cov(X 0, X 1) = 1 ≠ -1 = cov(X 1, X 2)`.
-/

namespace OMA.P_mo_322988

open OMA.S_mo_322988 MeasureTheory ProbabilityTheory

private noncomputable def coinMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private lemma coinMeasure_isProb : IsProbabilityMeasure coinMeasure := by
  refine ⟨?_⟩
  simp [coinMeasure, ENNReal.inv_two_add_inv_two]

private lemma coinMeasure_map_not : coinMeasure.map not = coinMeasure := by
  have hmeas : Measurable (not : Bool → Bool) := measurable_of_finite _
  ext s hs
  rw [Measure.map_apply hmeas hs]
  simp only [coinMeasure, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hmeas hs)]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [Set.mem_preimage, ht, hf, add_comm]

private lemma integral_coin (f : Bool → ℝ) :
    ∫ b, f b ∂coinMeasure = (f true + f false) / 2 := by
  have h1 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [coinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num
  ring

private def flipRV (t : ℤ) (b : Bool) : ℝ :=
  if t = 2 then (if b then -1 else 1) else (if b then 1 else -1)

private lemma flipRV_memLp (t : ℤ) : MemLp (flipRV t) 2 coinMeasure := by
  have : IsProbabilityMeasure coinMeasure := coinMeasure_isProb
  refine MemLp.of_bound (measurable_of_finite (flipRV t)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun b => ?_)
  by_cases ht : t = 2 <;> cases b <;> simp [flipRV, ht]

private lemma flipRV_integral (t : ℤ) : ∫ b, flipRV t b ∂coinMeasure = 0 := by
  rw [integral_coin]
  by_cases ht : t = 2 <;> simp [flipRV, ht]

private lemma flipRV_cov (s t : ℤ) :
    covariance (flipRV s) (flipRV t) coinMeasure =
      ((flipRV s true * flipRV t true) + (flipRV s false * flipRV t false)) / 2 := by
  simp only [covariance, flipRV_integral, sub_zero]
  exact integral_coin (fun b => flipRV s b * flipRV t b)

theorem main_proof :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℤ → Ω → ℝ),
      IsProbabilityMeasure μ → (∀ t, MemLp (X t) 2 μ) →
      (∀ t, windowCovariance μ X t = windowCovariance μ X 0) →
      Toeplitz (windowCovariance μ X 0)) ∧
    (∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
      ∃ (μ : Measure Ω) (X : ℤ → Ω → ℝ) (v : ℝ),
        IsProbabilityMeasure μ ∧ 0 < v ∧
        (∀ t, MemLp (X t) 2 μ ∧ covariance (X t) (X t) μ = v ∧
          μ.map (X t) = μ.map (X 0)) ∧
        ¬ Toeplitz (windowCovariance μ X 0)) := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ X _ _ hconst i j k l hdiff
    have hshift := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j)
      (hconst ((k.val : ℤ) - (i.val : ℤ)))
    simp only [windowCovariance] at hshift ⊢
    have hi : ((k.val : ℤ) - (i.val : ℤ)) + (i.val : ℤ) = 0 + (k.val : ℤ) := by ring
    have hj : ((k.val : ℤ) - (i.val : ℤ)) + (j.val : ℤ) = 0 + (l.val : ℤ) := by linarith
    rw [hi, hj] at hshift
    simpa using hshift.symm
  · refine ⟨Bool, ⊤, coinMeasure, flipRV, 1, coinMeasure_isProb, zero_lt_one, ?_, ?_⟩
    · intro t
      refine ⟨flipRV_memLp t, ?_, ?_⟩
      · rw [flipRV_cov]
        by_cases ht : t = 2 <;> simp [flipRV, ht]
      · by_cases ht : t = 2
        · subst ht
          have heq : flipRV 2 = flipRV 0 ∘ not := by
            ext b
            cases b <;> simp [flipRV]
          rw [heq, ← Measure.map_map (measurable_of_finite (flipRV 0)) (measurable_of_finite not),
            coinMeasure_map_not]
        · have heq : flipRV t = flipRV 0 := by
            ext b
            cases b <;> simp [flipRV, ht]
          rw [heq]
    · intro htoep
      have heq := htoep 0 1 1 2 (by norm_num)
      simp only [windowCovariance, zero_add] at heq
      rw [flipRV_cov, flipRV_cov] at heq
      norm_num [flipRV] at heq

end OMA.P_mo_322988

theorem OMA.solution : type_of% @OMA.S_mo_322988.main := OMA.P_mo_322988.main_proof
