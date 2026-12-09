import OMAStatements.S_mo_308849
import Mathlib

-- Problem: Cardinality of extreme points of finitely additive probabilistic extensions
-- Statement: statements/mo-308849.lean (declaration OMA.S_mo_308849.main)
-- Credit: @mjkang-estrella

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_308849

lemma openAlgebra_isSetAlgebra : IsSetAlgebra openAlgebra :=
  isSetAlgebra_generateSetAlgebra

lemma mem_openAlgebra_of_isOpen {s : Set Cantor} (hs : IsOpen s) : s ∈ openAlgebra :=
  generateSetAlgebra.base s hs

lemma mem_openAlgebra_of_isClosed {s : Set Cantor} (hs : IsClosed s) : s ∈ openAlgebra := by
  simpa only [compl_compl] using
    openAlgebra_isSetAlgebra.compl_mem (mem_openAlgebra_of_isOpen hs.isOpen_compl)

lemma extension_mono {Q : AddContent ℝ≥0∞ openAlgebra} {P : BorelSet → ℝ}
    (hP : P ∈ extensions Q) {s t : BorelSet} (hst : (s : Set Cantor) ⊆ (t : Set Cantor)) :
    P s ≤ P t := by
  let _ : MeasurableSpace Cantor := borel Cantor
  obtain ⟨_, _, hnonneg, hadd, _⟩ := hP
  let r : BorelSet := ⟨(t : Set Cantor) \ (s : Set Cantor), t.property.diff s.property⟩
  have hst' : (⟨(s : Set Cantor) ∪ (r : Set Cantor), s.property.union r.property⟩ : BorelSet) = t :=
    Subtype.ext (union_sdiff_cancel hst)
  have hsum := hadd s r disjoint_sdiff_right
  rw [hst'] at hsum
  rw [hsum]
  exact le_add_of_nonneg_right (hnonneg r)

end OMA.S_mo_308849

open OMA.S_mo_308849

theorem OMA.solution : type_of% @OMA.S_mo_308849.main := by
  intro Q hprob hcount _
  let _ : MeasurableSpace Cantor := borel Cantor
  let _ : BorelSpace Cantor := ⟨rfl⟩
  have hgen : borel Cantor = MeasurableSpace.generateFrom openAlgebra :=
    generateFrom_generateSetAlgebra_eq.symm
  have hsub : Q.IsSigmaSubadditive :=
    isSigmaSubadditive_of_addContent_iUnion_eq_tsum openAlgebra_isSetAlgebra.isSetRing hcount
  let μ : Measure Cantor := Q.measure openAlgebra_isSetAlgebra.isSetRing.isSetSemiring hgen.le hsub
  have hμ (s : Set Cantor) (hs : s ∈ openAlgebra) : μ s = Q s :=
    Q.measure_eq openAlgebra_isSetAlgebra.isSetRing.isSetSemiring hgen hsub hs
  have hmass : μ univ = 1 := (hμ _ openAlgebra_isSetAlgebra.univ_mem).trans hprob
  let _ : IsFiniteMeasure μ := ⟨by rw [hmass]; exact ENNReal.one_lt_top⟩

  let pμ : BorelSet → ℝ := fun s ↦ μ.real (s : Set Cantor)
  have hmem : pμ ∈ extensions Q := by
    refine ⟨measureReal_empty, ?_, fun _ ↦ measureReal_nonneg, ?_, ?_⟩
    · simp [pμ, measureReal_def, hmass]
    · intro s t hst
      exact measureReal_union hst t.property
    · intro s hs
      change μ.real (s : Set Cantor) = (Q (s : Set Cantor)).toReal
      rw [measureReal_def, hμ _ hs]

  have hext : extensions Q = {pμ} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hmem)
    intro P hP
    apply mem_singleton_iff.mpr
    funext s
    have hagrees (t : BorelSet) (ht : (t : Set Cantor) ∈ openAlgebra) :
        ENNReal.ofReal (P t) = μ (t : Set Cantor) := by
      rw [hP.2.2.2.2 t ht, ← hμ _ ht, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    -- Squeeze each value of the extension between the closed and open bounds.
    have hvalue : ENNReal.ofReal (P s) = μ (s : Set Cantor) := by
      apply le_antisymm
      · rw [Set.measure_eq_iInf_isOpen (s : Set Cantor) μ]
        refine le_iInf fun U ↦ le_iInf fun hsU ↦ le_iInf fun hU ↦ ?_
        let u : BorelSet := ⟨U, hU.measurableSet⟩
        calc
          ENNReal.ofReal (P s) ≤ ENNReal.ofReal (P u) :=
            ENNReal.ofReal_le_ofReal (extension_mono hP hsU)
          _ = μ U := hagrees u (mem_openAlgebra_of_isOpen hU)
      · have hs : MeasurableSet (s : Set Cantor) := s.property
        rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ _)]
        refine iSup_le fun K ↦ iSup_le fun hKs ↦ iSup_le fun hK ↦ ?_
        let k : BorelSet := ⟨K, hK.measurableSet⟩
        calc
          μ K = ENNReal.ofReal (P k) := (hagrees k (mem_openAlgebra_of_isClosed hK)).symm
          _ ≤ ENNReal.ofReal (P s) := ENNReal.ofReal_le_ofReal (extension_mono hP hKs)
    simpa only [pμ, measureReal_def, ENNReal.toReal_ofReal (hP.2.2.1 s)] using
      congrArg ENNReal.toReal hvalue
  rw [hext, extremePoints_singleton, encard_singleton]
