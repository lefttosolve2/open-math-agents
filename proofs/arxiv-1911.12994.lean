import OMAStatements.S_arxiv_1911_12994
import Mathlib

namespace OMA.S_arxiv_1911_12994_Proof

open OMA.S_arxiv_1911_12994
open scoped NNReal ENNReal Topology

private lemma le_firstZero_of_forall_ne_zero {M : Type*} (J : M × ℝ≥0 → ℝ)
    {x : M} {d : ℝ≥0} (h : ∀ t ≤ d, J (x, t) ≠ 0) :
    (d : ℝ≥0∞) ≤ firstZero J x := by
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ENNReal.coe_le_coe.mpr (le_of_not_ge fun hle => h t hle ht)

private lemma exists_pos_lower_bound_on_compact {M : Type*} [TopologicalSpace M]
    (J : M × ℝ≥0 → ℝ) (hJ : Continuous J) (hJ0 : ∀ x, J (x, 0) = 1)
    (K : Set M) (hK : IsCompact K) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ x ∈ K, (ε : ℝ≥0∞) ≤ firstZero J x := by
  let W : Set (M × ℝ≥0) := J ⁻¹' ({0}ᶜ)
  have hW : IsOpen W := isOpen_compl_singleton.preimage hJ
  have hsub : K ×ˢ ({0} : Set ℝ≥0) ⊆ W := by
    rintro ⟨x, t⟩ ⟨_, rfl⟩
    simp [W, hJ0 x]
  rcases generalized_tube_lemma hK isCompact_singleton hW hsub with
    ⟨U, V, _, hV, hKU, h0V, hUV⟩
  rcases Metric.isOpen_iff.mp hV 0 (h0V rfl) with ⟨r, hr, hball⟩
  let ε : ℝ≥0 := ⟨r / 2, by positivity⟩
  refine ⟨ε, ?_, ?_⟩
  · exact NNReal.coe_pos.mp (by change (0 : ℝ) < r / 2; linarith)
  · intro x hx
    apply le_firstZero_of_forall_ne_zero
    intro t ht
    have htV : t ∈ V := by
      apply hball
      rw [Metric.mem_ball, NNReal.dist_eq]
      have ht' : (t : ℝ) ≤ r / 2 := ht
      have ht0 : (0 : ℝ) ≤ t := t.2
      simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg ht0]
      linarith
    exact hUV ⟨hKU hx, htV⟩

private lemma lowerSemicontinuous_firstZero {M : Type*} [TopologicalSpace M]
    (J : M × ℝ≥0 → ℝ) (hJ : Continuous J) :
    LowerSemicontinuous (firstZero J) := by
  intro x y hy
  rcases exists_between hy with ⟨z, hyz, hzf⟩
  have hz_ne_top : z ≠ ⊤ := ne_top_of_lt hzf
  let d : ℝ≥0 := z.toNNReal
  have hd_eq : (d : ℝ≥0∞) = z := ENNReal.coe_toNNReal hz_ne_top
  rw [← hd_eq] at hyz hzf
  have hIic : IsCompact (Set.Iic d) := by
    have heq : Set.Iic d = Set.Icc (0 : ℝ≥0) d := by
      ext t
      simp
    rw [heq]
    exact isCompact_Icc
  let W : Set (M × ℝ≥0) := J ⁻¹' ({0}ᶜ)
  have hW : IsOpen W := isOpen_compl_singleton.preimage hJ
  have hsub : ({x} : Set M) ×ˢ Set.Iic d ⊆ W := by
    rintro ⟨x', t⟩ ⟨hx', ht⟩
    rcases Set.mem_singleton_iff.mp hx' with rfl
    intro hzero
    have hle : firstZero J x' ≤ (t : ℝ≥0∞) := sInf_le ⟨t, hzero, rfl⟩
    have hle' : firstZero J x' ≤ (d : ℝ≥0∞) := hle.trans (ENNReal.coe_le_coe.mpr ht)
    exact not_lt_of_ge hle' hzf
  rcases generalized_tube_lemma isCompact_singleton hIic hW hsub with
    ⟨U, V, hU, _, hxU, hdV, hUV⟩
  filter_upwards [hU.mem_nhds (hxU rfl)] with x' hx'
  refine lt_of_lt_of_le hyz ?_
  apply le_firstZero_of_forall_ne_zero
  intro t ht
  exact hUV ⟨hx', hdV ht⟩

end OMA.S_arxiv_1911_12994_Proof

open OMA.S_arxiv_1911_12994_Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ hJ0
  refine ⟨?_, lowerSemicontinuous_firstZero J hJ,
    exists_pos_lower_bound_on_compact J hJ hJ0⟩
  intro x
  rcases exists_pos_lower_bound_on_compact J hJ hJ0 {x} isCompact_singleton with
    ⟨ε, hε, hle⟩
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hε) (hle x rfl)
