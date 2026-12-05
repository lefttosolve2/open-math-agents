import OMAStatements.S_mo_135615
import Mathlib

/-!
Translations act additively on the mean: the mean of `μ` shifted by `a` is `mean μ + a`, and
two shifts compose into one. Every claim of the first part reduces to these identities and to
`shift 0 μ = μ`. For the second part the mean of the law of `X + t V` is the affine function
`E X + t E V`, whose derivative is `E V`.
-/

open OMA.S_mo_135615 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_135615.main := by
  have hmeas : ∀ a : ℝ, Measurable (fun x : ℝ => x + a) := fun a => measurable_id.add_const a
  have hint : ∀ ν : Measure ℝ, P2 ν → Integrable (fun x : ℝ => x) ν := by
    intro ν hν
    obtain ⟨hp, hl⟩ := hν
    exact hl.integrable (by norm_num)
  have hmean : ∀ ν : Measure ℝ, P2 ν → ∀ a, mean (shift a ν) = mean ν + a := by
    intro ν hν a
    have hi := hint ν hν
    obtain ⟨hp, -⟩ := hν
    unfold mean shift
    rw [integral_map (f := fun x : ℝ => x) (hmeas a).aemeasurable aestronglyMeasurable_id,
      integral_add hi (integrable_const a)]
    simp
  have hss : ∀ (ν : Measure ℝ) (a b : ℝ), shift b (shift a ν) = shift (a + b) ν := by
    intro ν a b
    unfold shift
    rw [Measure.map_map (hmeas b) (hmeas a)]
    congr 1
    funext x
    exact add_assoc x a b
  have hs0 : ∀ ν : Measure ℝ, shift 0 ν = ν := by
    intro ν
    show ν.map (fun x => x + 0) = ν
    simp
  have hP2 : ∀ ν : Measure ℝ, P2 ν → ∀ a, P2 (shift a ν) := by
    intro ν hν a
    obtain ⟨hp, hl⟩ := hν
    refine ⟨Measure.isProbabilityMeasure_map (hmeas a).aemeasurable, ?_⟩
    exact (memLp_map_measure_iff (g := fun x : ℝ => x) aestronglyMeasurable_id
      (hmeas a).aemeasurable).mpr (hl.add (memLp_const a))
  refine ⟨fun μ hμ => ⟨hP2 μ hμ (mean μ), ?_, ?_, ?_⟩, ?_⟩
  · intro a
    rw [hmean μ hμ a]
    constructor <;> intro h <;> linarith
  · show shift (-(mean (shift (mean μ) μ)) / 2) (shift (mean μ) μ) = μ
    rw [hmean μ hμ, hss]
    have h0 : mean μ + -(mean μ + mean μ) / 2 = 0 := by ring
    rw [h0, hs0]
  · show shift (mean (shift (-(mean μ) / 2) μ)) (shift (-(mean μ) / 2) μ) = μ
    rw [hmean μ hμ, hss]
    have h0 : -(mean μ) / 2 + (mean μ + -(mean μ) / 2) = 0 := by ring
    rw [h0, hs0]
  · intro Ω _ P _ X V hX hV hX2 hV2
    have hXi := hX2.integrable (by norm_num)
    have hVi := hV2.integrable (by norm_num)
    have hfun : (fun t : ℝ => mean (P.map (fun ω => X ω + t * V ω)))
        = fun t => (∫ ω, X ω ∂P) + t * ∫ ω, V ω ∂P := by
      funext t
      unfold mean
      rw [integral_map (φ := fun ω => X ω + t * V ω) (f := fun x : ℝ => x) (by fun_prop)
        aestronglyMeasurable_id, integral_add hXi (hVi.const_mul t), integral_const_mul]
    rw [hfun]
    exact ((hasDerivAt_id' (x := (0 : ℝ))).mul_const (∫ ω, V ω ∂P)).const_add
      (∫ ω, X ω ∂P) |>.congr_deriv (one_mul _)
