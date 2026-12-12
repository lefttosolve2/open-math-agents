import OMAStatements.S_mo_486561
import Mathlib.Probability.Kernel.Composition.MeasureComp

open OMA.S_mo_486561
open MeasureTheory ProbabilityTheory Set Filter

namespace OMA.P_mo_486561

variable {W S : Type} [MeasurableSpace W] [MeasurableSpace S] [StandardBorelSpace S]

lemma dirac_of_ae (μ : Measure S) [IsProbabilityMeasure μ] (x : S)
    (h : ∀ᵐ y ∂μ, y = x) : μ = Measure.dirac x := by
  have hm : {x} ∈ ae μ := h
  have h1 := (mem_ae_iff_prob_eq_one (measurableSet_singleton x)).mp hm
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {x}) hm, Measure.restrict_singleton, h1, one_smul]

lemma common_dirac (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ᵐ p ∂μ.prod ν, p.1 = p.2) :
    ∃ x, μ = Measure.dirac x ∧ ν = Measure.dirac x := by
  have hd : ∀ᵐ x ∂μ, ν = Measure.dirac x := by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
    exact dirac_of_ae ν x (hx.mono fun _ he => he.symm)
  obtain ⟨x, hx⟩ := hd.exists
  refine ⟨x, dirac_of_ae μ x ?_, hx⟩
  filter_upwards [hd] with y hy
  exact injective_dirac (hy.symm.trans hx)

lemma uniqueLaw [Nonempty S] (μ ν : Measure (W × S))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hm : μ.fst = ν.fst)
    (h : (μ.fst ⊗ₘ Kernel.prod μ.condKernel ν.condKernel)
      {p : W × (S × S) | p.2.1 ≠ p.2.2} = 0) : μ = ν := by
  have hd : ∀ᵐ p ∂(μ.fst ⊗ₘ Kernel.prod μ.condKernel ν.condKernel), p.2.1 = p.2.2 :=
    ae_iff.mpr h
  have he : μ.condKernel =ᵐ[μ.fst] ν.condKernel := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hd] with w hw
    rw [Kernel.prod_apply] at hw
    obtain ⟨_, hμ, hν⟩ := common_dirac _ _ hw
    exact hμ.trans hν.symm
  calc
    μ = μ.fst ⊗ₘ μ.condKernel := (Measure.disintegrate μ μ.condKernel).symm
    _ = μ.fst ⊗ₘ ν.condKernel := Measure.compProd_congr he
    _ = ν.fst ⊗ₘ ν.condKernel := by rw [hm]
    _ = ν := Measure.disintegrate ν ν.condKernel

lemma strong [Nonempty S] (μ : Measure (W × S)) [IsProbabilityMeasure μ]
    (h : (μ.fst ⊗ₘ Kernel.prod μ.condKernel μ.condKernel)
      {p : W × (S × S) | p.2.1 ≠ p.2.2} = 0) :
    ∃ F : W → S, Measurable F ∧
      μ {p : W × S | p.2 ≠ F p.1} = 0 ∧
      μ = μ.fst.map (fun w => (w, F w)) ∧
      (∀ F' : W → S, Measurable F' →
        μ = μ.fst.map (fun w => (w, F' w)) → F' =ᵐ[μ.fst] F) := by
  classical
  let κ := μ.condKernel
  let D : Set (S × S) := {p | p.1 = p.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  let G : Set W := {w | Kernel.prod κ κ w D = 1}
  have hG : MeasurableSet G :=
    (Kernel.prod κ κ).measurable_coe hD (measurableSet_singleton 1)
  have hd : ∀ᵐ p ∂(μ.fst ⊗ₘ Kernel.prod κ κ), p.2.1 = p.2.2 := ae_iff.mpr h
  have hGae : ∀ᵐ w ∂μ.fst, w ∈ G := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hd] with w hw
    exact (mem_ae_iff_prob_eq_one hD).mp hw
  have hex (w : W) (hw : w ∈ G) : ∃ x, κ w = Measure.dirac x := by
    have hdiag := (mem_ae_iff_prob_eq_one hD).mpr hw
    rw [Kernel.prod_apply] at hdiag
    exact (common_dirac (κ w) (κ w) hdiag).imp fun _ hx => hx.1
  let x₀ : S := Classical.choice ‹Nonempty S›
  let F (w : W) : S := if hw : w ∈ G then (hex w hw).choose else x₀
  have hF (w : W) (hw : w ∈ G) : κ w = Measure.dirac (F w) := by
    simpa only [F, dif_pos hw] using (hex w hw).choose_spec
  have hmF : Measurable F := by
    intro s hs
    have hpre : F ⁻¹' s =
        G ∩ (fun w => κ w s) ⁻¹' {1} ∪ (if x₀ ∈ s then Gᶜ else ∅) := by
      ext w
      by_cases hw : w ∈ G
      · have he := dirac_eq_one_iff_mem (a := F w) hs
        rw [← hF w hw] at he
        by_cases hx : x₀ ∈ s <;> simp [hw, hx, he]
      · by_cases hx : x₀ ∈ s <;> simp [F, hw, hx]
    rw [hpre]
    apply (hG.inter (κ.measurable_coe hs (measurableSet_singleton 1))).union
    split_ifs
    · exact hG.compl
    · exact MeasurableSet.empty
  have hmap : μ = μ.fst.map (fun w => (w, F w)) := by
    calc
      μ = μ.fst ⊗ₘ κ := (Measure.disintegrate μ κ).symm
      _ = μ.fst ⊗ₘ Kernel.deterministic F hmF := by
        apply Measure.compProd_congr
        filter_upwards [hGae] with w hw
        simpa only [Kernel.deterministic_apply] using hF w hw
      _ = _ := Measure.compProd_deterministic hmF
  have hbad : MeasurableSet {p : W × S | p.2 ≠ F p.1} :=
    (measurableSet_eq_fun measurable_snd (hmF.comp measurable_fst)).compl
  have hz : μ {p : W × S | p.2 ≠ F p.1} = 0 := by
    rw [hmap, Measure.map_apply (show Measurable (fun w => (w, F w)) from measurable_id.prodMk hmF) hbad]
    simp
  refine ⟨F, hmF, hz, hmap, ?_⟩
  intro F' hmF' hmap'
  rw [hmap', Measure.map_apply (show Measurable (fun w => (w, F' w)) from measurable_id.prodMk hmF') hbad] at hz
  exact ae_iff.mpr hz

end OMA.P_mo_486561

open OMA.P_mo_486561

theorem OMA.solution : type_of% @OMA.S_mo_486561.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W S _ _ _ _ μ ν _ _
    exact uniqueLaw μ ν
  · intro W S _ _ _ _ μ _
    exact strong μ
  · intro W E _ _ _ _ _ _ _ μ _ h
    obtain ⟨F, hm, hz, he, _⟩ := strong μ h
    exact ⟨F, hm, hz, he⟩
