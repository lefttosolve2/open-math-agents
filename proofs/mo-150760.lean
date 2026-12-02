import OMAStatements.S_mo_150760
import Mathlib

namespace OMA.S_mo_150760
open MeasureTheory Filter Topology

noncomputable def U : Ultrafilter ℕ := (Filter.hyperfilter ℕ)
noncomputable def L (f : ℕ → ℝ) : ℝ := limUnder (U : Filter ℕ) f
def Bd (f : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ x, |f x| ≤ C

lemma tl (f : ℕ → ℝ) (h : Bd f) : Tendsto f (U : Filter ℕ) (𝓝 (L f)) := by
  obtain ⟨C, hC⟩ := h
  have hc : IsCompact (Set.Icc (-C) C) := isCompact_Icc
  obtain ⟨a, -, ha⟩ := hc.ultrafilter_le_nhds (Ultrafilter.map f U) (by
    rw [le_principal_iff]
    refine Filter.mem_map.2 (Filter.univ_mem' fun x => ?_)
    exact abs_le.1 (hC x))
  have : Tendsto f (U : Filter ℕ) (𝓝 a) := ha
  have e : L f = a := this.limUnder_eq
  rw [e]; exact this

lemma Lbd (f : ℕ → ℝ) (h : Bd f) : |L f| ≤ h.choose := by
  have := (tl f h).abs
  exact le_of_tendsto' this (fun x => h.choose_spec x)

lemma Lpos (f : ℕ → ℝ) (h : Bd f) (hp : ∀ x, 0 ≤ f x) : 0 ≤ L f :=
  ge_of_tendsto' (tl f h) hp

lemma Ladd (f g : ℕ → ℝ) (hf : Bd f) (hg : Bd g) : L (f + g) = L f + L g := by
  have := (tl f hf).add (tl g hg)
  exact this.limUnder_eq

lemma Lsmul (c : ℝ) (f : ℕ → ℝ) (hf : Bd f) : L (c • f) = c • L f := by
  have := (tl f hf).const_smul c
  exact this.limUnder_eq

lemma Lone : L (fun _ => 1) = 1 :=
  (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) (U : Filter ℕ) _).limUnder_eq

open Classical in
noncomputable def PP (f : ℕ → ℝ) : ℕ → ℝ := fun _ => if Bd f then L f else 0

lemma bd_of {E : Type} [MeasurableSpace E] (f : E → ℝ) (h : IsBddMeas f) : ∃ C : ℝ, ∀ x, |f x| ≤ C := h.2

theorem partA (E : Type) [MeasurableSpace E] (κ : ProbabilityTheory.Kernel E E)
    [ProbabilityTheory.IsMarkovKernel κ] :
    IsMarkovOperator (fun (f : E → ℝ) (x : E) => ∫ y, f y ∂(κ x)) := by
  have hint : ∀ f : E → ℝ, IsBddMeas f → ∀ x, Integrable f (κ x) := by
    intro f hf x
    obtain ⟨C, hC⟩ := hf.2
    exact Integrable.of_bound hf.1.aestronglyMeasurable C (Filter.Eventually.of_forall fun y => by simpa using hC y)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    refine ⟨?_, ?_⟩
    · exact (hf.1.stronglyMeasurable.integral_kernel).measurable
    · obtain ⟨C, hC⟩ := hf.2
      refine ⟨C, fun x => ?_⟩
      have := norm_integral_le_of_norm_le_const (μ := κ x) (f := f) (C := C)
        (Filter.Eventually.of_forall fun y => by simpa using hC y)
      simpa using this
  · intro f g hf hg
    funext x
    exact integral_add (hint f hf x) (hint g hg x)
  · intro c f hf
    funext x
    exact integral_smul c f
  · funext x; simp
  · intro f hf hp x
    exact integral_nonneg hp

theorem partB : ∃ (E : Type) (_ : MeasurableSpace E) (P : (E → ℝ) → (E → ℝ)),
        IsMarkovOperator P ∧
        ¬ ∃ κ : ProbabilityTheory.Kernel E E,
            ProbabilityTheory.IsMarkovKernel κ ∧ GeneratedBy P κ := by
  refine ⟨ℕ, inferInstance, PP, ?_, ?_⟩
  · have hb : ∀ f : ℕ → ℝ, IsBddMeas f → Bd f := fun f h => h.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      have h := hb f hf
      refine ⟨measurable_const, h.choose + 0, fun x => ?_⟩
      simp only [PP, if_pos h]
      linarith [Lbd f h]
    · intro f g hf hg
      have h1 := hb f hf
      have h2 := hb g hg
      have h3 : Bd (f + g) := by
        obtain ⟨C, hC⟩ := h1; obtain ⟨D, hD⟩ := h2
        exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
      funext x
      simp only [PP, if_pos h1, if_pos h2, if_pos h3, Pi.add_apply]
      rw [Ladd f g h1 h2]
    · intro c f hf
      have h1 := hb f hf
      have h3 : Bd (c • f) := by
        obtain ⟨C, hC⟩ := h1
        exact ⟨|c| * C, fun x => by
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩
      funext x
      simp only [PP, if_pos h1, if_pos h3, Pi.smul_apply]
      rw [Lsmul c f h1]
    · have h : Bd (fun _ : ℕ => (1:ℝ)) := ⟨1, fun x => by simp⟩
      funext x
      simp only [PP, if_pos h]
      exact Lone
    · intro f hf hp x
      have h := hb f hf
      simp only [PP, if_pos h]
      exact Lpos f h hp
  · rintro ⟨κ, hκ, hG⟩
    have h0 : ∀ x k, κ x {k} = 0 := by
      intro x k
      have hm : IsBddMeas (Set.indicator {k} (fun _ : ℕ => (1:ℝ))) :=
        ⟨measurable_const.indicator (measurableSet_singleton k), 1, fun y => by
          by_cases h : y ∈ ({k} : Set ℕ) <;> simp [h]⟩
      have e := hG _ hm x
      have hbd : Bd (Set.indicator {k} (fun _ : ℕ => (1:ℝ))) := hm.2
      have hz : L (Set.indicator {k} (fun _ : ℕ => (1:ℝ))) = 0 := by
        have key : Tendsto (Set.indicator {k} (fun _ : ℕ => (1:ℝ))) (U : Filter ℕ) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          have : ({k}ᶜ : Set ℕ) ∈ (U : Filter ℕ) := by
            have : ({k}ᶜ : Set ℕ) ∈ (Filter.hyperfilter ℕ : Filter ℕ) := by
              have := Filter.hyperfilter_le_cofinite (α := ℕ)
              exact this (Set.finite_singleton k).compl_mem_cofinite
            exact this
          filter_upwards [this] with y hy
          have hy' : y ≠ k := hy
          simp [Set.indicator, hy']
        exact key.limUnder_eq
      try simp only [PP, if_pos hbd, hz] at e
      rw [integral_indicator_const _ (measurableSet_singleton k)] at e
      try simp at e
      have e2 : (κ x {k}).toReal = 0 := by
        first | exact e | exact e.symm | (simp at e ⊢; linarith) | skip
      exact (ENNReal.toReal_eq_zero_iff _ |>.1 e2).resolve_right (measure_ne_top _ _)
    have hu : κ 0 Set.univ = 0 := by
      have : (Set.univ : Set ℕ) = ⋃ k : ℕ, {k} := Set.ext fun k => ⟨fun _ => Set.mem_iUnion.2 ⟨k, Set.mem_singleton k⟩, fun _ => trivial⟩
      rw [this]
      exact measure_iUnion_null (fun k => h0 0 k)
    haveI := hκ
    haveI : IsProbabilityMeasure (κ 0) := ProbabilityTheory.IsMarkovKernel.isProbabilityMeasure 0
    rw [measure_univ] at hu
    exact one_ne_zero hu

end OMA.S_mo_150760

theorem OMA.solution : type_of% @OMA.S_mo_150760.main :=
  ⟨fun E _ κ _ => OMA.S_mo_150760.partA E κ, OMA.S_mo_150760.partB⟩
