import OMAStatements.S_mo_234787
import Mathlib

open OMA.S_mo_234787 MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem OMA.count234787 (A : Set Ω) : P A
    = (∑ i : Fin 6, ∑ j : Fin 6, A.indicator (fun _ => (1 : ℝ≥0∞)) (i, j)) * (36 : ℝ≥0∞)⁻¹ := by
  unfold P
  rw [PMF.toMeasure_apply_fintype, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (i, j) ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, PMF.uniformOfFintype_apply, one_mul]
    simp
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]

theorem OMA.arith234787 (a b : ℝ≥0∞) :
    a * b * (36 : ℝ≥0∞)⁻¹ = 6 * a * (36 : ℝ≥0∞)⁻¹ * (6 * b * (36 : ℝ≥0∞)⁻¹) := by
  have h36 : (36 : ℝ≥0∞) * (36 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc a * b * (36 : ℝ≥0∞)⁻¹ = a * b * (36 : ℝ≥0∞)⁻¹ * (36 * (36 : ℝ≥0∞)⁻¹) := by
        rw [h36, mul_one]
    _ = 6 * a * (36 : ℝ≥0∞)⁻¹ * (6 * b * (36 : ℝ≥0∞)⁻¹) := by ring

theorem OMA.col234787 (t : Set (Fin 6)) : ∑ i : Fin 6, ∑ j : Fin 6,
    (X₂ ⁻¹' t).indicator (fun _ => (1 : ℝ≥0∞)) (i, j)
    = 6 * ∑ j : Fin 6, t.indicator (fun _ => (1 : ℝ≥0∞)) j := by
  have h : ∀ i : Fin 6, ∑ j : Fin 6, (X₂ ⁻¹' t).indicator (fun _ => (1 : ℝ≥0∞)) (i, j)
      = ∑ j : Fin 6, t.indicator (fun _ => (1 : ℝ≥0∞)) j := fun i =>
    Finset.sum_congr rfl fun j _ => by
      by_cases hj : j ∈ t <;> simp [Set.indicator_apply, X₂, hj]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

theorem OMA.solution : type_of% @OMA.S_mo_234787.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold P
    infer_instance
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have hc1 : ∑ i : Fin 6, ∑ j : Fin 6,
        (X₁ ⁻¹' s ∩ X₂ ⁻¹' t).indicator (fun _ => (1 : ℝ≥0∞)) (i, j)
        = (∑ i : Fin 6, s.indicator (fun _ => (1 : ℝ≥0∞)) i)
          * (∑ j : Fin 6, t.indicator (fun _ => (1 : ℝ≥0∞)) j) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;>
        simp [Set.indicator_apply, X₁, X₂, hi, hj]
    have hc2 : ∑ i : Fin 6, ∑ j : Fin 6, (X₁ ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) (i, j)
        = 6 * ∑ i : Fin 6, s.indicator (fun _ => (1 : ℝ≥0∞)) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s <;> simp [Set.indicator_apply, X₁, hi]
    rw [OMA.count234787, OMA.count234787, OMA.count234787, hc1, hc2, OMA.col234787 t]
    exact OMA.arith234787 _ _
  · show Measurable[MeasurableSpace.comap (id : Ω → Ω) inferInstance] Y
    rw [MeasurableSpace.comap_id]
    exact Measurable.of_discrete
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro B t _ _
    obtain ⟨τ, φ, hYind⟩ : ∃ τ φ : ℝ≥0∞, ∀ ω : Ω,
        (Y ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) ω = if Y ω = true then τ else φ := by
      classical
      refine ⟨if true ∈ B then 1 else 0, if false ∈ B then 1 else 0, fun ω => ?_⟩
      rw [Set.indicator_apply]
      cases hY : Y ω <;> simp [Set.mem_preimage, hY]
    obtain ⟨β, hβ⟩ : ∃ β : ℝ≥0∞, ∀ j : Fin 6,
        ∑ i : Fin 6, (Y ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) (i, j) = β := by
      refine ⟨3 * τ + 3 * φ, fun j => ?_⟩
      simp only [hYind]
      fin_cases j <;> rw [Fin.sum_univ_six] <;> simp +decide [Y] <;> ring
    have hd1 : ∑ i : Fin 6, ∑ j : Fin 6,
        (Y ⁻¹' B ∩ X₂ ⁻¹' t).indicator (fun _ => (1 : ℝ≥0∞)) (i, j)
        = β * ∑ j : Fin 6, t.indicator (fun _ => (1 : ℝ≥0∞)) j := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ t
      · have h1 : ∀ i : Fin 6, (Y ⁻¹' B ∩ X₂ ⁻¹' t).indicator (fun _ => (1 : ℝ≥0∞)) (i, j)
            = (Y ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) (i, j) := by
          intro i
          by_cases hy : (i, j) ∈ Y ⁻¹' B
          · rw [Set.indicator_of_mem hy,
              Set.indicator_of_mem (show (i, j) ∈ Y ⁻¹' B ∩ X₂ ⁻¹' t from ⟨hy, hj⟩)]
          · rw [Set.indicator_of_notMem hy,
              Set.indicator_of_notMem (fun h : (i, j) ∈ Y ⁻¹' B ∩ X₂ ⁻¹' t => hy h.1)]
        simp only [h1, hβ j]
        rw [Set.indicator_of_mem hj, mul_one]
      · have h1 : ∀ i : Fin 6, (Y ⁻¹' B ∩ X₂ ⁻¹' t).indicator (fun _ => (1 : ℝ≥0∞)) (i, j) = 0 :=
          fun i => Set.indicator_of_notMem (fun h : (i, j) ∈ Y ⁻¹' B ∩ X₂ ⁻¹' t => hj h.2) _
        simp only [h1, Finset.sum_const_zero]
        rw [Set.indicator_of_notMem hj, mul_zero]
    have hd2 : ∑ i : Fin 6, ∑ j : Fin 6, (Y ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) (i, j)
        = 6 * β := by
      rw [Finset.sum_comm]
      simp only [hβ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
    rw [OMA.count234787, OMA.count234787, OMA.count234787, hd1, hd2, OMA.col234787 t]
    exact OMA.arith234787 _ _
  · intro h
    have h1 := h (measurableSet_singleton true)
    obtain ⟨s', -, hs'⟩ := MeasurableSpace.measurableSet_comap.1 h1
    have h00 : ((0 : Fin 6), (0 : Fin 6)) ∈ Y ⁻¹' ({true} : Set Bool) := by
      simp [Y]
    have h01 : ((0 : Fin 6), (1 : Fin 6)) ∉ Y ⁻¹' ({true} : Set Bool) := by
      simp [Y]
    rw [← hs'] at h00 h01
    exact h01 h00
