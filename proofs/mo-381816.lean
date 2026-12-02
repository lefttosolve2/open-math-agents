import OMAStatements.S_mo_381816
import Mathlib

namespace OMA.W240b

open Set MeasureTheory ProbabilityTheory TopologicalSpace

lemma part1 (X : Type) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X) (hA : A ≠ univ) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ A = 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
    by_contra h
    exact hA (eq_univ_of_forall fun y => by_contra fun hy => h ⟨y, hy⟩)
  have hd : ∀ S : Set X, Measure.dirac x S = if x ∈ S then 1 else 0 := by
    intro S
    rw [Measure.dirac_apply]
    by_cases h : x ∈ S <;> simp [h]
  refine ⟨Measure.dirac x, inferInstance, ?_, by rw [hd]; simp [hx]⟩
  refine { lt_top_of_isCompact := fun _ _ => measure_lt_top _ _,
           outerRegular := ?_, innerRegular := ?_ }
  · intro B _ r hr
    by_cases hB : x ∈ B
    · refine ⟨univ, subset_univ _, isOpen_univ, ?_⟩
      rw [hd] at hr ⊢
      simpa [hB] using hr
    · refine ⟨{x}ᶜ, fun y hy h => hB (by rw [mem_singleton_iff] at h; exact h ▸ hy),
        isOpen_compl_singleton, ?_⟩
      rw [hd] at hr ⊢
      simp only [hB, if_false] at hr
      simpa using hr
  · intro U _ r hr
    by_cases hU : x ∈ U
    · refine ⟨{x}, singleton_subset_iff.2 hU, isCompact_singleton, ?_⟩
      rw [hd] at hr ⊢
      simpa [hU] using hr
    · rw [hd] at hr
      simp [hU] at hr

def S : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | ∃ N, ∀ k, N ≤ k → f k = 0}
  add_mem' := by
    rintro f g ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun k hk => by
      simp [hN k (le_of_max_le_left hk), hM k (le_of_max_le_right hk)]⟩
  zero_mem' := ⟨0, fun k _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨N, hN⟩
    exact ⟨N, fun k hk => by simp [hN k hk]⟩

def T (N : ℕ) : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | ∀ k, N ≤ k → f k = 0}
  add_mem' := by
    intro f g hf hg k hk
    simp [hf k hk, hg k hk]
  zero_mem' := fun k _ => rfl
  smul_mem' := by
    intro c f hf k hk
    simp [hf k hk]

lemma T_closed (N : ℕ) : IsClosed ((T N : Submodule ℝ (ℕ → ℝ)) : Set (ℕ → ℝ)) := by
  have : ((T N : Submodule ℝ (ℕ → ℝ)) : Set (ℕ → ℝ)) = ⋂ k, ⋂ (_ : N ≤ k), {f | f k = 0} := by
    ext f
    simp [T]
  rw [this]
  exact isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply k) continuous_const

noncomputable def V (N : ℕ) : Submodule ℝ S := (T N).comap S.subtype

lemma V_meagre (N : ℕ) : IsMeagre ((V N : Submodule ℝ S) : Set S) := by
  have hc : IsClosed ((V N : Submodule ℝ S) : Set S) :=
    (T_closed N).preimage continuous_subtype_val
  apply IsNowhereDense.isMeagre
  rw [hc.isNowhereDense_iff]
  by_contra hne
  have := Submodule.eq_top_of_nonempty_interior' (V N) (nonempty_iff_ne_empty.2 hne)
  have hmem : (⟨Pi.single N 1, ⟨N + 1, fun k hk => by
      rw [Pi.single_apply, if_neg (by omega)]⟩⟩ : S) ∈ V N := by
    rw [this]; trivial
  have := hmem N le_rfl
  simp at this

lemma S_meagre : IsMeagre (univ : Set S) := by
  have : (univ : Set S) = ⋃ N, ((V N : Submodule ℝ S) : Set S) := by
    ext ⟨f, N, hN⟩
    simp only [mem_univ, mem_iUnion, true_iff]
    exact ⟨N, fun k hk => hN k hk⟩
  rw [this]
  exact isMeagre_iUnion V_meagre

lemma part3 : ∃ A : Set ℝ, IsClosed A ∧ IsMeagre A ∧ 0 < gaussianReal 0 1 A := by
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℚ, Function.Surjective q := exists_surjective_nat ℚ
  have hδ : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧
      gaussianReal 0 1 (Icc ((q n : ℝ) - δ) ((q n : ℝ) + δ)) < (1/4 : ENNReal) * (1/2) ^ n := by
    intro n
    have ht := tendsto_measure_Icc (gaussianReal 0 1) (q n : ℝ)
    have hε : (0 : ENNReal) < (1/4 : ENNReal) * (1/2) ^ n := by
      apply ENNReal.mul_pos <;> simp
    have := ht (Iio_mem_nhds hε)
    rw [Filter.mem_map, Metric.mem_nhds_iff] at this
    obtain ⟨δ, hδ, hball⟩ := this
    refine ⟨δ / 2, by positivity, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  choose δ hδpos hδμ using hδ
  let U : Set ℝ := ⋃ n, Ioo ((q n : ℝ) - δ n) ((q n : ℝ) + δ n)
  have hUo : IsOpen U := isOpen_iUnion fun n => isOpen_Ioo
  have hUd : Dense U := by
    apply Rat.denseRange_cast.mono
    rintro _ ⟨r, rfl⟩
    obtain ⟨n, rfl⟩ := hq r
    exact mem_iUnion.2 ⟨n, by constructor <;> linarith [hδpos n]⟩
  refine ⟨Uᶜ, hUo.isClosed_compl, ?_, ?_⟩
  · apply IsNowhereDense.isMeagre
    rw [hUo.isClosed_compl.isNowhereDense_iff, interior_eq_empty_iff_dense_compl, compl_compl]
    exact hUd
  · have hU : gaussianReal 0 1 U ≤ 1/2 := by
      calc gaussianReal 0 1 U ≤ ∑' n, gaussianReal 0 1 (Ioo ((q n : ℝ) - δ n) ((q n : ℝ) + δ n)) :=
            measure_iUnion_le _
        _ ≤ ∑' n : ℕ, (1/4 : ENNReal) * (1/2) ^ n := by
            apply ENNReal.tsum_le_tsum
            intro n
            exact (measure_mono Ioo_subset_Icc_self).trans (hδμ n).le
        _ = 1/2 := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, one_div (2 : ENNReal),
              ENNReal.one_sub_inv_two, inv_inv]
            rw [div_eq_mul_inv, one_mul,
              show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
              mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
    rw [pos_iff_ne_zero]
    intro h0
    have : gaussianReal 0 1 (univ : Set ℝ) ≤ 1/2 := by
      calc gaussianReal 0 1 (univ : Set ℝ) = gaussianReal 0 1 (Uᶜ ∪ U) := by rw [compl_union_self]
        _ ≤ gaussianReal 0 1 Uᶜ + gaussianReal 0 1 U := measure_union_le _ _
        _ ≤ 1/2 := by rw [h0, zero_add]; exact hU
    rw [measure_univ] at this
    have h2 : (1/2 : ENNReal) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top |>.trans_eq' (by simp)
    exact absurd this (not_le.2 h2)

end OMA.W240b

open Set MeasureTheory ProbabilityTheory TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_381816.main := by
  refine ⟨fun X _ _ _ _ A hA => OMA.W240b.part1 X A hA, ?_, OMA.W240b.part3⟩
  let _ : MeasurableSpace OMA.W240b.S := borel _
  have _ : BorelSpace OMA.W240b.S := ⟨rfl⟩
  have hm : MetrizableSpace OMA.W240b.S :=
    TopologicalSpace.MetrizableSpace.subtype ((OMA.W240b.S : Submodule ℝ (ℕ → ℝ)) : Set (ℕ → ℝ))
  exact ⟨OMA.W240b.S, inferInstance, hm, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, OMA.W240b.S_meagre,
    fun ⟨μ, hμ, _, h⟩ => by simp at h⟩
