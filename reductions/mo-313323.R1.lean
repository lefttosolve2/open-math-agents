import OMAStatements.S_mo_313323

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.R_mo_313323_R1

open OMA.S_mo_313323 (TorusOmega IsCharacterElem IsSchauderBasis)

private theorem coordinate_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : ℕ → E) (a : ℕ → E →L[ℂ] ℂ) (c : ℕ → ℂ)
    (ha : ∀ i j, a i (e j) = if i = j then 1 else 0)
    {i N : ℕ} (hi : i < N) : a i (∑ k ∈ Finset.range N, c k • e k) = c i := by
  classical
  rw [map_sum, Finset.sum_eq_single i]
  · simp [ha]
  · intro k _ hki
    simp [ha, Ne.symm hki]
  · exact fun hn => (hn (Finset.mem_range.mpr hi)).elim

private theorem schauder_of_bounded_projections {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (e : ℕ → E) (a : ℕ → E →L[ℂ] ℂ) (C : ℝ)
    (ha : ∀ i j, a i (e j) = if i = j then 1 else 0)
    (hbound : ∀ (N : ℕ) (x : E), ‖∑ k ∈ Finset.range N, a k x • e k‖ ≤ C * ‖x‖)
    (hdense : Dense (Submodule.span ℂ (Set.range e) : Set E)) : IsSchauderBasis e := by
  classical
  let S (N : ℕ) (x : E) : E := ∑ k ∈ Finset.range N, a k x • e k
  have hadd (N : ℕ) (x y : E) : S N (x + y) = S N x + S N y := by
    simp [S, add_smul, Finset.sum_add_distrib]
  have hsmul (N : ℕ) (b : ℂ) (x : E) : S N (b • x) = b • S N x := by
    simp [S, Finset.smul_sum, mul_smul]
  have hsub (N : ℕ) (x y : E) : S N (x - y) = S N x - S N y := by
    simp [S, sub_smul, Finset.sum_sub_distrib]
  have hfix (y : E) (hy : y ∈ Submodule.span ℂ (Set.range e)) :
      ∃ M : ℕ, ∀ N ≥ M, S N y = y := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine ⟨i + 1, fun N hN => ?_⟩
      unfold S
      rw [Finset.sum_eq_single i]
      · simp [ha]
      · intro k _ hki
        simp [ha, hki]
      · exact fun hn => (hn (Finset.mem_range.mpr hN)).elim
    | zero => exact ⟨0, fun N _ => by simp [S]⟩
    | add x y _ _ hx hy =>
      obtain ⟨M, hM⟩ := hx
      obtain ⟨K, hK⟩ := hy
      refine ⟨max M K, fun N hN => ?_⟩
      rw [hadd, hM N ((le_max_left M K).trans hN), hK N ((le_max_right M K).trans hN)]
    | smul b x _ hx =>
      obtain ⟨M, hM⟩ := hx
      exact ⟨M, fun N hN => by rw [hsmul, hM N hN]⟩
  intro x
  refine ⟨fun k => a k x, ?_, ?_⟩
  · change Tendsto (fun N => S N x) atTop (𝓝 x)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hC : 0 < |C| + 1 := by positivity
    have hδ : 0 < ε / (|C| + 1) := div_pos hε hC
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hdense x) _ hδ
    obtain ⟨N, hN⟩ := hfix y hy
    refine ⟨N, fun M hM => ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    have heq : S M x - x = S M (x - y) + (y - x) := by
      rw [hsub, hN M hM]
      abel
    rw [heq]
    calc
      ‖S M (x - y) + (y - x)‖ ≤ ‖S M (x - y)‖ + ‖y - x‖ := norm_add_le _ _
      _ ≤ |C| * ‖x - y‖ + ‖x - y‖ := by
        rw [norm_sub_rev y x]
        exact add_le_add_left ((hbound M (x - y)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) _
      _ = ‖x - y‖ * (|C| + 1) := by ring
      _ < ε := (lt_div_iff₀ hC).mp hxy
  · intro c hc
    funext i
    have ht : Tendsto (fun N => a i (∑ k ∈ Finset.range N, c k • e k))
        atTop (𝓝 (a i x)) := (a i).continuous.continuousAt.tendsto.comp hc
    refine tendsto_nhds_unique ?_ ht
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with N hN
    exact (coordinate_sum e a c ha hN).symm

/-- Find a complete ordering of the characters with uniformly bounded coordinate projections.
The continuous coefficient maps are biorthogonal to that ordering. -/
def H1 : Prop :=
  ∀ [MeasurableSpace TorusOmega] [BorelSpace TorusOmega],
    ∀ (p : ENNReal) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ → p ≠ 2 →
      ∀ (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure],
        ∃ (e : ℕ → Lp ℂ p μ) (a : ℕ → Lp ℂ p μ →L[ℂ] ℂ) (C : ℝ),
          (∀ n, IsCharacterElem (e n)) ∧
          (∀ f : Lp ℂ p μ, IsCharacterElem f → ∃ n, e n = f) ∧
          (∀ i j, a i (e j) = if i = j then 1 else 0) ∧
          ∀ (N : ℕ) (f : Lp ℂ p μ),
            ‖∑ k ∈ Finset.range N, a k f • e k‖ ≤ C * ‖f‖

/-- Finite complex linear combinations of characters are dense in these Haar Lp spaces. -/
def H2 : Prop :=
  ∀ [MeasurableSpace TorusOmega] [BorelSpace TorusOmega],
    ∀ (p : ENNReal) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ → p ≠ 2 →
      ∀ (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure],
        Dense (Submodule.span ℂ {f : Lp ℂ p μ | IsCharacterElem f} : Set (Lp ℂ p μ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_313323.main := by
  intro h1 h2 ms bs p hp hp₁ hpTop hp₂ μ hm hh
  obtain ⟨e, a, C, hchar, hsurj, ha, hbound⟩ := h1 p hp₁ hpTop hp₂ μ
  have hrange : Set.range e = {f : Lp ℂ p μ | IsCharacterElem f} := by
    ext f
    constructor
    · rintro ⟨n, rfl⟩
      exact hchar n
    · exact hsurj f
  have hdense : Dense (Submodule.span ℂ (Set.range e) : Set (Lp ℂ p μ)) := by
    rw [hrange]
    exact h2 p hp₁ hpTop hp₂ μ
  exact ⟨e, schauder_of_bounded_projections e a C ha hbound hdense, hchar⟩

end OMA.R_mo_313323_R1
